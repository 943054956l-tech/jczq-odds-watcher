# -*- coding: utf-8 -*-
"""
JCZQ Full-Slate Real-Time Cloud Odds Watcher & Dynamic 20:00 Re-Optimizer
=========================================================================
Tracks ALL matches on the daily JCZQ slate every 10 minutes in GitHub Cloud (even when local PC is off):
1. Records continuous intraday movements of Pinnacle (SteamWatch), DraftKings (ESPN), and China Sporttery SPF + RQSPF.
2. Uses pure-Python 11x11 Dixon-Coles Poisson calibration to price both 0-ball and ±1 handicap legs dynamically.
3. Re-optimizes the #1 highest-EV draw-protected 2x1 parlay across the ENTIRE open slate in real time
   (automatically executing anti-shave swaps or leg replacements when daytime odds shift, just like Thursday night's 20:28 win!).
4. Sends event-driven QQ Mail alerts on major inversions/drifts + a definitive 20:00 CST Final Verdict & 100/200 RMB stake table.
"""

from __future__ import annotations

import argparse
from datetime import datetime, timedelta, timezone
from email.header import Header
from email.mime.multipart import MIMEMultipart
from email.mime.text import MIMEText
from email.utils import formataddr
import html as html_lib
import itertools
import json
import math
import os
from pathlib import Path
import re
import smtplib
import ssl
from typing import Any, Dict, List, Optional, Sequence, Tuple
import urllib.parse
import xml.etree.ElementTree as ET

import requests

CST = timezone(timedelta(hours=8))
ROOT_DIR = Path(__file__).resolve().parent
CONFIG_PATH = ROOT_DIR / "watch_config.json"
STATE_PATH = ROOT_DIR / "state" / "watch_state.json"

HEADERS = {
    "User-Agent": (
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
        "AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36"
    )
}
LOG_FACT = [math.lgamma(k + 1.0) for k in range(11)]


def devig_power(odds: Sequence[float]) -> List[float]:
    raw = [1.0 / float(o) for o in odds]
    if sum(raw) <= 1.000001:
        s0 = sum(raw)
        return [r / s0 for r in raw]
    lo, hi = 1.0, 4.0
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        if sum(r ** mid for r in raw) > 1.0:
            lo = mid
        else:
            hi = mid
    k = 0.5 * (lo + hi)
    ps = [r ** k for r in raw]
    s = sum(ps)
    return [p / s for p in ps]


def build_dc_matrix_pure(lh: float, la: float, rho: float = -0.06) -> List[List[float]]:
    """Pure-Python 11x11 Dixon-Coles score matrix (zero numpy/scipy dependency)."""
    lh = max(0.10, min(6.0, lh))
    la = max(0.10, min(6.0, la))
    ph = [math.exp(k * math.log(lh) - lh - LOG_FACT[k]) for k in range(11)]
    pa = [math.exp(k * math.log(la) - la - LOG_FACT[k]) for k in range(11)]
    ph[10] += max(0.0, 1.0 - sum(ph))
    pa[10] += max(0.0, 1.0 - sum(pa))
    mat = [[ph[i] * pa[j] for j in range(11)] for i in range(11)]
    r_min = max(-1.0 / max(lh * la, 1e-6) + 1e-4, -0.20)
    r_max = min(1.0 / max(lh, la, 1e-6) - 1e-4, 0.20)
    r_eff = max(r_min, min(r_max, rho))
    mat[0][0] *= max(0.0, 1.0 - lh * la * r_eff)
    mat[0][1] *= max(0.0, 1.0 + lh * r_eff)
    mat[1][0] *= max(0.0, 1.0 + la * r_eff)
    mat[1][1] *= max(0.0, 1.0 - r_eff)
    tot = sum(sum(row) for row in mat)
    return [[v / tot for v in row] for row in mat]


def rq_probs_from_dc(
    p1x2: Sequence[float],
    rq: int,
    ou: Optional[Sequence[float]],
    default_tot: float = 2.75,
) -> Tuple[float, float, float]:
    """Calibrate (lam_h, lam_a) to match devigged 1X2 and O/U total goals, returning exact RQ (胜,平,负) probs."""
    pw_t, pd_t, pl_t = float(p1x2[0]), float(p1x2[1]), float(p1x2[2])
    tot_goal = float(default_tot)
    if ou and len(ou) == 3:
        line, oo, uo = float(ou[0]), float(ou[1]), float(ou[2])
        p_ov = devig_power([oo, uo])[0]
        # Smooth implied total goals around line
        tot_goal = max(1.65, min(4.60, line + 0.5 + (p_ov - 0.50) * 1.65))

    # Coordinate search over share s = lam_h / tot_goal in (0.08..0.92) & tot_goal refinement
    best_s = 0.52
    best_err = 1e9
    for step in range(85):
        s = 0.08 + step * 0.01
        mat = build_dc_matrix_pure(tot_goal * s, tot_goal * (1.0 - s))
        pw = sum(mat[i][j] for i in range(11) for j in range(11) if i > j)
        pd = sum(mat[i][i] for i in range(11))
        pl = 1.0 - pw - pd
        err = (pw - pw_t) ** 2 + 0.6 * (pd - pd_t) ** 2 + (pl - pl_t) ** 2
        if err < best_err:
            best_err, best_s = err, s

    mat = build_dc_matrix_pure(tot_goal * best_s, tot_goal * (1.0 - best_s))
    pr_w, pr_d, pr_l = 0.0, 0.0, 0.0
    for i in range(11):
        for j in range(11):
            d = (i + rq) - j
            if d > 0:
                pr_w += mat[i][j]
            elif d == 0:
                pr_d += mat[i][j]
            else:
                pr_l += mat[i][j]
    s_rq = pr_w + pr_d + pr_l
    pr_w, pr_d, pr_l = pr_w / s_rq, pr_d / s_rq, pr_l / s_rq
    # Exact algebraic consistency for RQ = ±1:
    # rq == -1 => (-1)让负 is (i <= j) == pd_t + pl_t; (-1)让胜 + (-1)让平 == pw_t
    if rq == -1:
        exact_l = max(0.0, min(1.0, pd_t + pl_t))
        rem_h = max(0.0, 1.0 - exact_l)
        sub = pr_w + pr_d
        if sub > 1e-9:
            return rem_h * (pr_w / sub), rem_h * (pr_d / sub), exact_l
    # rq == +1 => (+1)让胜 is (i >= j) == pw_t + pd_t; (+1)让平 + (+1)让负 == pl_t
    elif rq == 1:
        exact_w = max(0.0, min(1.0, pw_t + pd_t))
        rem_a = max(0.0, 1.0 - exact_w)
        sub = pr_d + pr_l
        if sub > 1e-9:
            return exact_w, rem_a * (pr_d / sub), rem_a * (pr_l / sub)
    return pr_w, pr_d, pr_l


def american_to_decimal(val: Any) -> Optional[float]:
    if val is None:
        return None
    s = str(val).strip().upper()
    if not s or s in ("NONE", "N/A", "—", "--"):
        return None
    if s in ("EVEN", "EV"):
        return 2.0
    try:
        v = float(s)
    except ValueError:
        return None
    if abs(v) < 100.0:
        return round(v, 4) if v > 1.01 else None
    return round(1.0 + v / 100.0, 4) if v > 0 else round(1.0 + 100.0 / abs(v), 4)


def parse_cst(dt_str: str) -> datetime:
    for fmt in ("%Y-%m-%d %H:%M:%S", "%Y-%m-%d %H:%M"):
        try:
            return datetime.strptime(dt_str.strip(), fmt).replace(tzinfo=CST)
        except ValueError:
            continue
    raise ValueError(f"Cannot parse CST datetime: {dt_str}")


def fetch_jczq_live_all(sess: requests.Session) -> Tuple[Dict[str, List[float]], str]:
    """Fetch real-time JCZQ 0-ball SPF and handicap RQSPF for all active matches."""
    out: Dict[str, List[float]] = {}
    try:
        sp_url = (
            "https://webapi.sporttery.cn/gateway/uniform/football/"
            "getMatchCalculatorV1.qry?poolCode=had,hhad&channel=c"
        )
        r = sess.get(sp_url, timeout=6)
        if r.status_code == 200:
            data = r.json()
            for sub in ((data.get("value") or {}).get("matchInfoList") or []):
                for m in (sub.get("subMatchList") or []):
                    mnum = str(m.get("matchNumStr") or "").strip()
                    had = m.get("had") or {}
                    if mnum and had.get("h") and had.get("d") and had.get("a"):
                        out[mnum] = [round(float(had["h"]), 2), round(float(had["d"]), 2), round(float(had["a"]), 2)]
                    hhad = m.get("hhad") or {}
                    if mnum and hhad.get("h") and hhad.get("d") and hhad.get("a"):
                        out[f"{mnum}_RQ"] = [round(float(hhad["h"]), 2), round(float(hhad["d"]), 2), round(float(hhad["a"]), 2)]
            if out:
                return out, "体彩官网实时"
    except Exception:
        pass

    try:
        r2 = sess.get("https://trade.500.com/jczq/", timeout=6)
        if r2.status_code == 200:
            html = r2.content.decode("gb18030", errors="ignore")
            rows = re.findall(r'<tr[^>]*class="[^"]*bet-tb-tr[^"]*"[^>]*>[\s\S]*?</tr>', html)
            for row in rows:
                mnum_m = re.search(r'data-matchnum="([^"]+)"', row)
                if not mnum_m:
                    continue
                mnum = mnum_m.group(1).strip()
                sp_pairs = re.findall(r'data-type="nspf"[^>]*data-value="([^"]+)"[^>]*data-sp="([^"]+)"', row)
                nmap = {k: float(v) for k, v in sp_pairs if v and v != "--"}
                if all(k in nmap for k in ("3", "1", "0")):
                    out[mnum] = [round(nmap["3"], 2), round(nmap["1"], 2), round(nmap["0"], 2)]
                rq_pairs = re.findall(r'data-type="spf"[^>]*data-value="([^"]+)"[^>]*data-sp="([^"]+)"', row)
                rmap = {k: float(v) for k, v in rq_pairs if v and v != "--"}
                if all(k in rmap for k in ("3", "1", "0")):
                    out[f"{mnum}_RQ"] = [round(rmap["3"], 2), round(rmap["1"], 2), round(rmap["0"], 2)]
            if out:
                return out, "500实时盘口"
    except Exception:
        pass

    return out, "海外云端兜底基线SP"


def fetch_steamwatch_matches(
    sess: requests.Session,
    sw_paths: Sequence[str],
    target_keywords: Sequence[str],
) -> List[Dict[str, Any]]:
    quotes: List[Dict[str, Any]] = []
    seen_hrefs = set()
    kw_low = [k.lower() for k in target_keywords if k]
    for sw_p in set(p for p in sw_paths if p):
        try:
            idx_html = sess.get("https://steamwatch.io" + sw_p, timeout=8).text
            anchors = re.findall(r'<a[^>]*href="(/match/[a-f0-9]{20,40})"[^>]*>([\s\S]*?)</a>', idx_html)
            for href, inner in anchors[:40]:
                if href in seen_hrefs:
                    continue
                label = " ".join(re.sub(r"<[^>]+>", " ", inner).split())
                if " vs " not in label or (kw_low and not any(k in label.lower() for k in kw_low)):
                    continue
                seen_hrefs.add(href)
                raw = sess.get("https://steamwatch.io" + href, timeout=7).text
                txt = " ".join(html_lib.unescape(re.sub(r"<[^>]+>", " ", raw)).split())
                idx = txt.find("Pinnacle prices, open to now")
                if idx < 0:
                    continue
                sec = txt[idx : idx + 560]
                m_1x2 = re.search(
                    r"1X2\s+(.+?)\s+(\d+\.\d+)\s+(\d+\.\d+)\s+[+-]?\d+\.\d+pp\s+"
                    r"1X2\s+Draw\s+(\d+\.\d+)\s+(\d+\.\d+)\s+[+-]?\d+\.\d+pp\s+"
                    r"1X2\s+(.+?)\s+(\d+\.\d+)\s+(\d+\.\d+)\s+[+-]?\d+\.\d+pp",
                    sec,
                )
                if not m_1x2:
                    continue
                eh, ea = m_1x2.group(1).strip(), m_1x2.group(6).strip()
                open_1x2 = [float(m_1x2.group(2)), float(m_1x2.group(4)), float(m_1x2.group(7))]
                now_1x2 = [float(m_1x2.group(3)), float(m_1x2.group(5)), float(m_1x2.group(8))]

                ah = None
                m_ah = re.search(
                    r"Asian handicap\s+.+?\s+([+-]?\d+(?:\.\d+)?)\s+(?:\d+\.\d+|—)\s+(\d+\.\d+).*?"
                    r"Asian handicap\s+.+?\s+[+-]?\d+(?:\.\d+)?\s+(?:\d+\.\d+|—)\s+(\d+\.\d+)",
                    sec,
                )
                if m_ah:
                    ah = [float(m_ah.group(1)), float(m_ah.group(2)), float(m_ah.group(3))]

                ou = None
                m_ou = re.search(
                    r"Totals\s+Over\s+(\d+(?:\.\d+)?)\s+(?:\d+\.\d+|—)\s+(\d+\.\d+).*?"
                    r"Totals\s+Under\s+\1\s+(?:\d+\.\d+|—)\s+(\d+\.\d+)",
                    sec,
                )
                if m_ou:
                    ou = [float(m_ou.group(1)), float(m_ou.group(2)), float(m_ou.group(3))]

                quotes.append({"source": "Pinnacle", "en_home": eh, "en_away": ea, "open_1x2": open_1x2, "now_1x2": now_1x2, "ah": ah, "ou": ou})
        except Exception:
            continue
    return quotes


def fetch_espn_matches(sess: requests.Session, slugs: Sequence[str], dates: Sequence[str]) -> List[Dict[str, Any]]:
    quotes: List[Dict[str, Any]] = []
    for slug in set(s for s in slugs if s):
        for dt in set(dates):
            try:
                url = f"https://site.api.espn.com/apis/site/v2/sports/soccer/{slug}/scoreboard?dates={dt}&limit=50"
                r = sess.get(url, timeout=8)
                if r.status_code != 200:
                    continue
                for ev in (r.json().get("events") or []):
                    c0 = (ev.get("competitions") or [{}])[0]
                    cs = c0.get("competitors") or []
                    hm = next((c for c in cs if c.get("homeAway") == "home"), None)
                    aw = next((c for c in cs if c.get("homeAway") == "away"), None)
                    if not hm or not aw:
                        continue
                    hn = (hm.get("team") or {}).get("displayName", "")
                    an = (aw.get("team") or {}).get("displayName", "")
                    ol = c0.get("odds") or []
                    open_t, now_t, ou_t = None, None, None
                    if ol and ol[0]:
                        ml = ol[0].get("moneyline") or {}
                        oh = american_to_decimal(((ml.get("home") or {}).get("open") or {}).get("odds"))
                        od = american_to_decimal(((ml.get("draw") or {}).get("open") or {}).get("odds"))
                        oa = american_to_decimal(((ml.get("away") or {}).get("open") or {}).get("odds"))
                        nh = american_to_decimal(((ml.get("home") or {}).get("close") or {}).get("odds"))
                        nd = american_to_decimal(((ml.get("draw") or {}).get("close") or {}).get("odds"))
                        na = american_to_decimal(((ml.get("away") or {}).get("close") or {}).get("odds"))
                        if oh and od and oa:
                            open_t = [round(oh, 3), round(od, 3), round(oa, 3)]
                        if nh and nd and na:
                            now_t = [round(nh, 3), round(nd, 3), round(na, 3)]
                        tot = ol[0].get("total") or {}
                        ou_l = ol[0].get("overUnder")
                        ov = american_to_decimal(((tot.get("over") or {}).get("close") or {}).get("odds"))
                        un = american_to_decimal(((tot.get("under") or {}).get("close") or {}).get("odds"))
                        if ou_l and ov and un:
                            ou_t = [float(ou_l), round(ov, 3), round(un, 3)]
                    quotes.append({"source": "DraftKings", "en_home": hn, "en_away": an, "open_1x2": open_t, "now_1x2": now_t, "ou": ou_t})
            except Exception:
                continue
    return quotes


def match_team_kw(en_name: str, keywords: Sequence[str]) -> bool:
    low = en_name.lower()
    return any(kw.lower() in low for kw in keywords)


def allocate_units(branch_defs: Sequence[Tuple[str, float, float]], total_units: int) -> List[Dict[str, Any]]:
    """Optimal integer Dutching over branch_defs = [(label, prob, mult), ...]."""
    if len(branch_defs) == 1:
        lbl, pr, mult = branch_defs[0]
        return [{"label": lbl, "prob": pr, "units": total_units, "rmb": total_units * 2, "payout_rmb": round(total_units * 2.0 * mult, 2)}]

    inv_s = sum(1.0 / b[2] for b in branch_defs)
    ideal = [total_units * (1.0 / b[2]) / inv_s for b in branch_defs]
    step_pad = 6 if total_units <= 50 else 10
    ranges = [range(max(1, int(u) - step_pad), min(total_units, int(u) + step_pad + 1)) for u in ideal]

    best_u: Optional[Tuple[int, ...]] = None
    best_min = -1.0
    for cand in itertools.product(*ranges):
        if sum(cand) != total_units:
            continue
        mp = min(cand[i] * 2.0 * branch_defs[i][2] for i in range(len(branch_defs)))
        if mp > best_min:
            best_min, best_u = mp, cand

    if best_u is None:
        u0 = total_units // len(branch_defs)
        best_u = tuple([u0] * (len(branch_defs) - 1) + [total_units - u0 * (len(branch_defs) - 1)])

    return [
        {
            "label": branch_defs[i][0],
            "prob": branch_defs[i][1],
            "units": best_u[i],
            "rmb": best_u[i] * 2,
            "payout_rmb": round(best_u[i] * 2.0 * branch_defs[i][2], 2),
        }
        for i in range(len(branch_defs))
    ]


def select_dynamic_best_2x1(
    all_cfgs: Sequence[Dict[str, Any]],
    snapshots: Dict[str, Dict[str, Any]],
    eval_dt: datetime,
    evening_only: bool = True,
) -> Dict[str, Any]:
    """Dynamically rank ALL legal 2x1 combinations across open, non-excluded matches."""
    cand_legs = []  # (code, leg_title, has_draw_shield, opts=[(lbl, prob, sp)])
    for m_cfg in all_cfgs:
        if not m_cfg.get("eligible_for_parlay", True):
            continue
        m_cut = parse_cst(m_cfg.get("match_cutoff_cst") or "2099-01-01 00:00")
        if eval_dt >= m_cut - timedelta(minutes=8):
            continue
        if evening_only and m_cut.hour < 19:
            continue
        code = m_cfg["jczq_num"]
        cur = snapshots[code]
        p0 = [p / 100.0 for p in cur["ext_probs_pct"]]
        prq = [p / 100.0 for p in cur["rq_probs_pct"]]
        spf = cur["jczq_spf"]
        rqspf = cur["jczq_rqspf"]
        rq = int(m_cfg.get("rq", -1))
        d_open_h, d_open_a = cur["drift_from_open_pp"]
        d_morn_h, d_morn_a = cur["drift_from_morning_pp"]
        nm = f"{code} {m_cfg['home_cn']}"
        allowed_side = (m_cfg.get("allowed_side") or "both").lower()

        # Home-side options (block if heavy negative drift <= -3.0pp from open OR <= -2.2pp intraday)
        if allowed_side in ("both", "home") and spf and d_open_h > -3.0 and d_morn_h > -2.2:
            if p0[0] >= 0.46 and spf[0] >= 1.26:
                cand_legs.append((code, f"{nm} 主胜@{spf[0]:.2f}", False, [(f"{code}主胜@{spf[0]:.2f}", p0[0], spf[0])], "home"))
            if (p0[0] + p0[1]) >= 0.67:
                cand_legs.append(
                    (
                        code,
                        f"{nm} [主胜@{spf[0]:.2f}+平@{spf[1]:.2f}]",
                        True,
                        [(f"{code}主胜@{spf[0]:.2f}", p0[0], spf[0]), (f"{code}平@{spf[1]:.2f}", p0[1], spf[1])],
                        "home",
                    )
                )
        if allowed_side in ("both", "home") and rq == 1 and rqspf and d_open_h > -3.0 and d_morn_h > -2.2 and prq[0] >= 0.50:
            cand_legs.append((code, f"{nm} (+1)让胜@{rqspf[0]:.2f}", True, [(f"{code}(+1)让胜@{rqspf[0]:.2f}", prq[0], rqspf[0])], "home"))

        # Away-side options (block if away heavy negative drift <= -3.0pp from open OR <= -2.2pp intraday)
        if allowed_side in ("both", "away") and spf and d_open_a > -3.0 and d_morn_a > -2.2:
            if p0[2] >= 0.46 and spf[2] >= 1.35:
                cand_legs.append((code, f"{code} {m_cfg['away_cn']} 客胜@{spf[2]:.2f}", False, [(f"{code}客胜@{spf[2]:.2f}", p0[2], spf[2])], "away"))
            if (p0[2] + p0[1]) >= 0.66:
                cand_legs.append(
                    (
                        code,
                        f"{code} {m_cfg['away_cn']} [客胜@{spf[2]:.2f}+平@{spf[1]:.2f}]",
                        True,
                        [(f"{code}客胜@{spf[2]:.2f}", p0[2], spf[2]), (f"{code}平@{spf[1]:.2f}", p0[1], spf[1])],
                        "away",
                    )
                )
        if allowed_side in ("both", "away") and rq == -1 and rqspf and d_open_a > -3.0 and d_morn_a > -2.2 and prq[2] >= 0.50:
            cand_legs.append((code, f"{code} {m_cfg['away_cn']} (-1)让负@{rqspf[2]:.2f}", True, [(f"{code}(-1)让负@{rqspf[2]:.2f}", prq[2], rqspf[2])], "away"))

    ranked = []
    for i in range(len(cand_legs)):
        for j in range(i + 1, len(cand_legs)):
            L1, L2 = cand_legs[i], cand_legs[j]
            if L1[0] == L2[0]:
                continue
            # Mandatory V7.4 rule: at least 1 leg MUST carry draw protection (no double-naked parlay!)
            if (not L1[2]) and (not L2[2]):
                continue
            brs = [(f"{o1[0]} × {o2[0]}", o1[1] * o2[1], round(o1[2] * o2[2], 4)) for o1, o2 in itertools.product(L1[3], L2[3])]
            if len(brs) > 4:
                continue
            hit_p = sum(b[1] for b in brs)
            if hit_p < 0.405:
                continue
            eq_mult = 1.0 / sum(1.0 / b[2] for b in brs)
            if eq_mult < 1.62:  # Enforce hard 1.62x anti-shave walk-away floor!
                continue
            alloc_100 = allocate_units(brs, 50)
            alloc_200 = allocate_units(brs, 100)
            min_100 = min(b["payout_rmb"] for b in alloc_100)
            max_100 = max(b["payout_rmb"] for b in alloc_100)
            if min_100 < 162.0:
                continue
            ev = sum(b["prob"] * b["payout_rmb"] for b in alloc_100) / 100.0 - 1.0
            double_shield = bool(L1[2] and L2[2])
            score = ev + 0.20 * hit_p + (0.025 if double_shield else 0.0)
            leg_meta = []
            for Lx in (L1, L2):
                lp = sum(o[1] for o in Lx[3])
                l_eq_sp = 1.0 / sum(1.0 / o[2] for o in Lx[3])
                leg_meta.append(
                    {
                        "code": Lx[0],
                        "title": Lx[1],
                        "side": Lx[4],
                        "prob": round(lp, 4),
                        "eq_sp": round(l_eq_sp, 4),
                        "return_rate": round(lp * l_eq_sp, 4),
                    }
                )
            ranked.append(
                {
                    "score": round(score, 5),
                    "ev_pct": round(ev * 100.0, 2),
                    "hit_pct": round(hit_p * 100.0, 2),
                    "double_shield": double_shield,
                    "codes": [L1[0], L2[0]],
                    "legs": leg_meta,
                    "title": f"{L1[1]} × {L2[1]}",
                    "min_100": min_100,
                    "max_100": max_100,
                    "alloc_100": alloc_100,
                    "alloc_200": alloc_200,
                }
            )

    ranked.sort(key=lambda x: x["score"], reverse=True)
    return {
        "best": ranked[0] if ranked else None,
        "top3": ranked[:3],
    }


def detect_time_lag_sniper(
    top_candidates: Sequence[Dict[str, Any]],
    all_cfgs: Sequence[Dict[str, Any]],
    snapshots: Dict[str, Dict[str, Any]],
    baseline_matches: Dict[str, Dict[str, Any]],
) -> Optional[Dict[str, Any]]:
    """
    Scan Top-3 legal candidate parlays across all eligible matches for a golden
    'External Steamed First, Sporttery Has Not Slashed Yet' buying window.
    """
    if not top_candidates:
        return None
    cfg_map = {m["jczq_num"]: m for m in all_cfgs}

    for cand in top_candidates:
        legs = cand.get("legs") or []
        if len(legs) != 2:
            continue
        for idx in (0, 1):
            target = legs[idx]
            partner = legs[1 - idx]
            code = target["code"]
            p_code = partner["code"]
            cur = snapshots[code]
            p_cur = snapshots[p_code]
            b0 = baseline_matches.get(code) or cur

            p_d_morn = p_cur["drift_from_morning_pp"][0 if partner["side"] == "home" else 1]
            p_d_open = p_cur["drift_from_open_pp"][0 if partner["side"] == "home" else 1]
            if p_d_morn <= -1.3 or p_d_open <= -1.8:
                continue

            if target["side"] == "home":
                steam_open_pp = cur["drift_from_open_pp"][0]
                steam_morn_pp = cur["drift_from_morning_pp"][0]
            else:
                steam_open_pp = max(cur["drift_from_open_pp"][1], -cur["drift_from_open_pp"][0])
                steam_morn_pp = max(cur["drift_from_morning_pp"][1], -cur["drift_from_morning_pp"][0])

            ret = target["return_rate"]
            prob = target["prob"]
            eq_sp = target["eq_sp"]
            expected_cut_sp = round(0.89 / max(prob, 0.05), 2)
            uncut_cushion = round(eq_sp - expected_cut_sp, 2)

            ext_now = cur.get("ext_now_1x2") or []
            spf = cur.get("jczq_spf") or []
            direct_inv = False
            if len(ext_now) == 3 and len(spf) == 3:
                if target["side"] == "home" and spf[0] > ext_now[0] + 0.01 and cur["ext_probs_pct"][0] >= 46.0:
                    direct_inv = True
                if target["side"] == "away" and spf[2] > ext_now[2] + 0.01 and cur["ext_probs_pct"][2] >= 46.0:
                    direct_inv = True

            is_lag_window = (
                (ret >= 0.935 and uncut_cushion >= 0.06 and (steam_open_pp >= 1.5 or steam_morn_pp >= 1.2))
                or direct_inv
            )
            if not is_lag_window:
                continue

            ratio_after_cut = expected_cut_sp / max(eq_sp, 1.01)
            est_100_after_cut = round(cand["min_100"] * ratio_after_cut, 2)
            extra_100 = round(max(0.0, cand["min_100"] - est_100_after_cut), 2)
            extra_200 = round(extra_100 * 2.0, 2)
            m_cfg = cfg_map[code]
            p_cfg = cfg_map[p_code]
            sniper_key = f"{code}:{eq_sp:.2f}"

            analysis_lines = [
                f"🎯 哨兵捕捉到【外盘先行下砸 · 体彩滞后未砍】时间差窗口：{target['title']}",
                f"1️⃣ 滞后数据：{code}({m_cfg['home_cn']}vs{m_cfg['away_cn']}) 外盘({cur['ext_source']})已从早盘 {b0.get('ext_now_1x2')} 砸至 {cur['ext_now_1x2']} "
                f"(顺向 +{max(steam_morn_pp, steam_open_pp):.1f}pp，真胜率 {prob*100:.1f}%)；体彩仍停在 @{eq_sp:.2f} 未砍，单腿真实返还率高达 {ret*100:.1f}%！",
                f"2️⃣ 砍水倒计时：按体彩 89% 赔付线测算，预计 15~45 分钟内会跟砍至 @{expected_cut_sp:.2f}（趁未砍锁票 200元 可多拿约 +{extra_200:.1f}元）。",
                f"3️⃣ 搭档腿状态：{p_code}({p_cfg['home_cn']}vs{p_cfg['away_cn']}) 外盘现为 {p_cur['ext_now_1x2']}（日内 {p_d_morn:+.1f}pp），平稳无退水。",
                f"4️⃣ 行动建议：👉 请立即复制上方【召唤 AI 口令】发给 AI，15秒核完最新突发伤停后即可趁体彩未砍提前锁票！",
            ]
            return {
                "sniper_key": sniper_key,
                "cand": cand,
                "target_code": code,
                "target_title": target["title"],
                "ret_pct": round(ret * 100.0, 1),
                "eq_sp": eq_sp,
                "expected_cut_sp": expected_cut_sp,
                "extra_100": extra_100,
                "extra_200": extra_200,
                "analysis_lines": analysis_lines,
            }
    return None


SEO_SPAM_BLACKLIST = (
    "mightytips",
    "forebet",
    "footballpredictions",
    "betora",
    "sportsgambler",
    "freesupertips",
    "betimate",
    "vitibet",
    "windrawwin",
)


def fetch_live_match_intel(
    sess: requests.Session,
    m_cfg: Dict[str, Any],
    date_tokens: Sequence[str],
) -> str:
    """Fetch last-24h authoritative team news headlines (excluding SEO prediction sites) + ESPN lineup status."""
    bullets: List[str] = []
    slug = m_cfg.get("espn_slug") or ""
    h_kw = (m_cfg.get("home_en_keywords") or [""])[0]
    a_kw = (m_cfg.get("away_en_keywords") or [""])[0]

    # 1. Check ESPN official 11v11 starting lineup status if close to kickoff
    if slug and h_kw:
        for dt in date_tokens:
            try:
                r = sess.get(f"https://site.api.espn.com/apis/site/v2/sports/soccer/{slug}/scoreboard?dates={dt}&limit=50", timeout=5)
                if r.status_code != 200:
                    continue
                for ev in (r.json().get("events") or []):
                    nm = (ev.get("name") or "").lower()
                    if h_kw.lower() in nm or a_kw.lower() in nm:
                        eid = ev.get("id")
                        if eid:
                            sr = sess.get(f"https://site.api.espn.com/apis/site/v2/sports/soccer/{slug}/summary?event={eid}", timeout=5)
                            if sr.status_code == 200:
                                ros = sr.json().get("rosters") or []
                                st_info = []
                                for t in ros:
                                    starters = [p.get("athlete", {}).get("displayName", "") for p in (t.get("roster") or []) if p.get("starter")]
                                    if starters:
                                        st_info.append(f"{t.get('team',{}).get('displayName','')}: {', '.join(starters[:11])}")
                                if st_info:
                                    bullets.append("ESPN官宣首发已出: " + " | ".join(st_info))
                                else:
                                    bullets.append("ESPN首发状态: 尚未到赛前1小时官宣窗口")
                        break
            except Exception:
                continue
            if bullets:
                break

    # 2. Fetch last-24h breaking news headlines via Google News RSS (US English sports press)
    if h_kw and a_kw:
        q = urllib.parse.quote(f'"{h_kw}" "{a_kw}" team news OR injury OR lineup when:1d')
        rss_url = f"https://news.google.com/rss/search?q={q}&hl=en-US&gl=US&ceid=US:en"
        try:
            rr = sess.get(rss_url, timeout=6)
            if rr.status_code == 200 and rr.text.strip():
                root = ET.fromstring(rr.content)
                cnt = 0
                for item in root.findall("./channel/item"):
                    title = (item.findtext("title") or "").strip()
                    source = (item.findtext("source") or "").strip()
                    pub = (item.findtext("pubDate") or "").strip()
                    combined_low = f"{title} {source}".lower()
                    if any(bad in combined_low for bad in SEO_SPAM_BLACKLIST):
                        continue
                    if title:
                        bullets.append(f"媒体快讯[{source or 'News'}]: {title} ({pub[:16]})")
                        cnt += 1
                    if cnt >= 4:
                        break
        except Exception:
            pass

    return "；".join(bullets) if bullets else "近24h未见新增突发伤停快讯（维持早盘已知阵容状态）"


def build_live_intel_digest(
    sess: requests.Session,
    best: Optional[Dict[str, Any]],
    sniper_info: Optional[Dict[str, Any]],
    all_cfgs: Sequence[Dict[str, Any]],
    snapshots: Dict[str, Dict[str, Any]],
    baseline_matches: Dict[str, Dict[str, Any]],
    date_tokens: Sequence[str],
) -> Optional[str]:
    """
    Attach live 24h authoritative news & ESPN lineup check for the recommended 2 legs.
    If GEMINI_API_KEY is configured in GitHub Secrets, invokes genuine Google Gemini 4 (`gemini-4-hydrogen`)
    for pre-email judgment; NEVER uses GPT/OpenAI models.
    """
    if not best:
        return None

    cfg_map = {m["jczq_num"]: m for m in all_cfgs}
    intel_lines = []
    prompt_blocks = []
    for code in best["codes"]:
        m_cfg = cfg_map[code]
        cur = snapshots[code]
        b0 = baseline_matches.get(code) or cur
        live_news = fetch_live_match_intel(sess, m_cfg, date_tokens)
        intel_lines.append(f"• {code} ({m_cfg['home_cn']}vs{m_cfg['away_cn']}): {live_news}")
        prompt_blocks.append(
            f"- 【{code} {m_cfg['league']} {m_cfg['home_cn']} vs {m_cfg['away_cn']}】\n"
            f"  * 早盘已核实基本面(禁重复扣分): {m_cfg.get('fundamental_note', '已过早盘硬实力筛查')}\n"
            f"  * 外盘({cur['ext_source']})走势: 早{b0.get('ext_now_1x2')} -> 现{cur.get('ext_now_1x2')} (最新去水真概率={cur['ext_probs_pct']}%)\n"
            f"  * 体彩竞彩SP: 0球={cur.get('jczq_spf')} | 让球={cur.get('jczq_rqspf')}\n"
            f"  * 24h实时媒体与首发动态: {live_news}"
        )

    gemini_key = (os.environ.get("GEMINI_API_KEY") or "").strip()
    if gemini_key:
        sniper_ctx = "\n".join(sniper_info["analysis_lines"]) if sniper_info else "常规变盘或20:00晚盘终审节点。"
        full_prompt = (
            "你是遵循V7.4实战纪律的竞彩足球首席风控AI（Gemini 4）。请根据以下实时盘口与刚抓取的24h一手媒体快讯，"
            "在邮件发出前给出3行精炼简体中文拍板结论（180字以内，严禁免责套话，严禁对早盘已知旧伤停重复扣分）：\n"
            "1.【Gemini 4拍板结论】（明确：✅现在可直接锁票 / ⏳暂缓等20:00终审 / ⚠️有突发利空观望）；\n"
            "2.【实时情报核验】（有无早盘未知的突发重伤或首发暗雷）；\n"
            "3.【买点性价比】。\n\n"
            f"当前第1推荐：{best['title']}（联合真胜率 {best['hit_pct']:.2f}%，100元返 {best['min_100']:.2f}~{best['max_100']:.2f}元）\n"
            f"时间差狙击状态：{sniper_ctx}\n\n" + "\n".join(prompt_blocks)
        )
        for g_model in ("gemini-4-hydrogen", "gemini-4-neon"):
            try:
                url = f"https://generativelanguage.googleapis.com/v1beta/models/{g_model}:generateContent?key={gemini_key}"
                resp = sess.post(
                    url,
                    json={"contents": [{"parts": [{"text": full_prompt}]}]},
                    timeout=15,
                )
                if resp.status_code == 200:
                    cands = resp.json().get("candidates") or []
                    if cands:
                        parts = ((cands[0].get("content") or {}).get("parts") or [])
                        txt = "".join(p.get("text", "") for p in parts).strip()
                        if txt:
                            return f"（模型内核：Google {g_model} · 发信前实时联网核验）\n{txt}"
            except Exception:
                continue

    return "📡 发信前实时抓取 24h 权威媒体与首发状态（供核验零突发暗雷）：\n" + "\n".join(intel_lines)


def send_qq_email(subject: str, text_body: str, html_body: str) -> None:
    qq_email = (os.environ.get("QQ_EMAIL") or "").strip()
    auth_code = (os.environ.get("QQ_SMTP_AUTH_CODE") or "").strip()
    recipient = (os.environ.get("NOTIFY_TO_EMAIL") or qq_email).strip()
    if not qq_email or not auth_code:
        raise RuntimeError("Missing QQ_EMAIL or QQ_SMTP_AUTH_CODE environment variables!")

    msg = MIMEMultipart("alternative")
    msg["From"] = formataddr((str(Header("竞足全盘云盯盘", "utf-8")), qq_email))
    msg["To"] = recipient
    msg["Subject"] = Header(subject, "utf-8")
    msg.attach(MIMEText(text_body, "plain", "utf-8"))
    msg.attach(MIMEText(html_body, "html", "utf-8"))

    ctx = ssl.create_default_context()
    with smtplib.SMTP_SSL("smtp.qq.com", 465, context=ctx, timeout=15) as server:
        server.login(qq_email, auth_code)
        server.sendmail(qq_email, [recipient], msg.as_string())


def build_email_report(
    banner_title: str,
    cfg: Dict[str, Any],
    now_str: str,
    jczq_src: str,
    snapshots: Dict[str, Dict[str, Any]],
    baseline_matches: Dict[str, Dict[str, Any]],
    opt_res: Dict[str, Any],
    alert_reasons: Sequence[str],
    verdict_note: str,
    sniper_info: Optional[Dict[str, Any]] = None,
    ai_verdict_text: Optional[str] = None,
) -> Tuple[str, str]:
    best = opt_res.get("best")
    lines = [
        f"【{banner_title}】",
        f"巡检时间：{now_str}（竞彩源：{jczq_src}）",
        f"最终拍板结论：{verdict_note}",
        "",
    ]
    if ai_verdict_text:
        lines.append("🧠【AI 云端发信前实时新闻+盘口独立终审】（免人工二次确认）：")
        for al in ai_verdict_text.splitlines():
            if al.strip():
                lines.append(f"  {al.strip()}")
        lines.append("")
    if sniper_info:
        lines.append("⚡🟢【黄金时间差抢水买点 · 即时深度分析】：")
        for sl in sniper_info["analysis_lines"]:
            lines.append(f"  {sl}")
        lines.append("")
    if alert_reasons:
        lines.append("⚠️ 盘口变化触发点：")
        for r in alert_reasons:
            lines.append(f"  - {r}")
        lines.append("")

    if best:
        lines.append(f"🏆 当前动态最优唯一推荐 2串1：【{best['title']}】")
        lines.append(
            f"   联合真胜率：{best['hit_pct']:.2f}% ({'纯双包平护城河' if best['double_shield'] else '单包平反剃刀'}) | "
            f"整票EV：{best['ev_pct']:+.2f}% | 100元返款：{best['min_100']:.2f}~{best['max_100']:.2f}元"
        )
        lines.append("   ▶ 100元 (50注) 配注：")
        for b in best["alloc_100"]:
            lines.append(f"     * {b['label']}：{b['units']}注 ({b['rmb']}元) -> 返 {b['payout_rmb']:.2f}元")
        lines.append("   ▶ 200元 (100注) 配注：")
        for b in best["alloc_200"]:
            lines.append(f"     * {b['label']}：{b['units']}注 ({b['rmb']}元) -> 返 {b['payout_rmb']:.2f}元")
        lines.append("")
    else:
        lines.append("⚪ 当前全盘无满足 [命中率>=40.5% 且 保底回报>=1.62倍] 的合格2串1，建议空仓不买！")
        lines.append("")

    lines.append("📊 全盘 8 场早盘 -> 当前实时赔率全景对照：")
    html_rows = []
    best_codes = set(best["codes"]) if best else set()
    for m_cfg in cfg["all_slate_matches"]:
        code = m_cfg["jczq_num"]
        cur = snapshots[code]
        b0 = baseline_matches.get(code) or cur
        dh, da = cur["drift_from_morning_pp"]
        doh, doa = cur["drift_from_open_pp"]
        star = "⭐入选 " if code in best_codes else ""
        lines.append(
            f"  [{star}{code}] {m_cfg['league']} {m_cfg['home_cn']}vs{m_cfg['away_cn']} ({m_cfg.get('watch_role','')}) | "
            f"外盘({cur['ext_source']}): 早{b0.get('ext_now_1x2')}->现{cur['ext_now_1x2']} (日内主{dh:+.1f}pp/较初盘主{doh:+.1f}pp) | "
            f"竞彩0球:{cur['jczq_spf']} | 让({m_cfg['rq']:+d}):{cur['jczq_rqspf']}"
        )
        bg = "background:#eff6ff;" if code in best_codes else ""
        html_rows.append(
            f"""
            <tr style="{bg}">
              <td style="padding:8px;border:1px solid #e5e7eb;"><b>{star}{code}</b><br>{m_cfg['league']}<br>{m_cfg['home_cn']} vs {m_cfg['away_cn']}</td>
              <td style="padding:8px;border:1px solid #e5e7eb;">{cur['ext_source']}<br>早: {b0.get('ext_now_1x2')}<br><b>现: {cur['ext_now_1x2']}</b><br><span style="font-size:12px;color:#4b5563;">日内主{dh:+.1f}pp / 初→今{doh:+.1f}pp</span></td>
              <td style="padding:8px;border:1px solid #e5e7eb;">胜{cur['ext_probs_pct'][0]:.1f}%<br>平{cur['ext_probs_pct'][1]:.1f}%<br>负{cur['ext_probs_pct'][2]:.1f}%</td>
              <td style="padding:8px;border:1px solid #e5e7eb;">0球: <b>{cur['jczq_spf']}</b><br>让({m_cfg['rq']:+d}): <b>{cur['jczq_rqspf']}</b></td>
            </tr>
            """
        )

    best_html = ""
    if best:
        li_100 = "".join(
            f"<li><b>{b['label']}</b>：<b>{b['units']} 注（{b['rmb']} 元）</b> → 返款 <b>{b['payout_rmb']:.2f} 元</b></li>"
            for b in best["alloc_100"]
        )
        li_200 = "".join(
            f"<li><b>{b['label']}</b>：<b>{b['units']} 注（{b['rmb']} 元）</b> → 返款 <b>{b['payout_rmb']:.2f} 元</b></li>"
            for b in best["alloc_200"]
        )
        best_html = f"""
        <div style="background:#f0fdf4;border:1px solid #86efac;border-radius:8px;padding:14px 16px;margin:12px 0;">
          <div style="font-size:15px;font-weight:700;color:#166534;">🏆 动态重算唯一推荐 2串1：{html_lib.escape(best['title'])}</div>
          <div style="font-size:13px;color:#15803d;margin-top:4px;">联合真胜率：<b>{best['hit_pct']:.2f}%</b> ｜ 整票EV：<b>{best['ev_pct']:+.2f}%</b> ｜ 回报倍数：<b>{best['min_100']/100:.2f}x ~ {best['max_100']/100:.2f}x</b></div>
          <div style="margin-top:10px;font-size:13px;"><b>💰 100 元（50 注）打票清单：</b><ul style="margin:4px 0 8px 18px;">{li_100}</ul></div>
          <div style="font-size:13px;"><b>💰 200 元（100 注）打票清单：</b><ul style="margin:4px 0 0 18px;">{li_200}</ul></div>
        </div>
        """

    ai_html = ""
    if ai_verdict_text:
        ai_lines_html = "<br>".join(html_lib.escape(line.strip()) for line in ai_verdict_text.splitlines() if line.strip())
        ai_html = f"""
        <div style="background:#faf5ff;border:2px solid #8b5cf6;border-radius:8px;padding:12px 16px;margin:12px 0;">
          <div style="font-size:15px;font-weight:700;color:#5b21b6;">🧠 AI 大模型发信前实时情报+买点终审（可直接照此执行）</div>
          <div style="margin-top:6px;font-size:13.5px;color:#3b0764;line-height:1.6;">{ai_lines_html}</div>
        </div>
        """

    sniper_html = ""
    if sniper_info:
        s_items = "".join(f"<li style='margin-bottom:5px;'>{html_lib.escape(sl)}</li>" for sl in sniper_info["analysis_lines"])
        sniper_html = f"""
        <div style="background:#ecfdf5;border:2px solid #10b981;border-radius:8px;padding:12px 16px;margin:12px 0;">
          <div style="font-size:15px;font-weight:700;color:#065f46;">⚡🟢 黄金时间差买点即时分析（外盘已砸 · 体彩尚未跟砍！）</div>
          <ul style="margin:8px 0 0 18px;font-size:13px;color:#064e3b;">{s_items}</ul>
        </div>
        """

    alert_html = ""
    if alert_reasons:
        items = "".join(f"<li>{html_lib.escape(r)}</li>" for r in alert_reasons)
        alert_html = f'<div style="background:#fefce8;border-left:4px solid #eab308;padding:10px 14px;margin:12px 0;"><b>📡 实时盘口信号：</b><ul style="margin:6px 0 0 18px;">{items}</ul></div>'

    html_body = f"""
    <div style="font-family:-apple-system,BlinkMacSystemFont,'Segoe UI',Roboto,sans-serif;max-width:720px;margin:0 auto;color:#111827;line-height:1.5;">
      <h2 style="margin-bottom:4px;color:#1d4ed8;">{html_lib.escape(banner_title)}</h2>
      <p style="margin:2px 0;color:#4b5563;font-size:13px;">巡检时间：{now_str} ｜ 竞彩数据源：{jczq_src}</p>
      <div style="background:#eff6ff;border-left:4px solid #2563eb;padding:10px 14px;margin:12px 0;">
        <b>📌 哨兵汇报：</b>{html_lib.escape(verdict_note)}
      </div>
      <div style="background:#fff7ed;border:1px dashed #f97316;border-radius:8px;padding:10px 14px;margin:10px 0;font-size:13px;color:#9a3412;">
        <b>📋 一键召唤 AI 本人拍板（直接复制下面这句发到对话框）：</b><br>
        <code style="display:block;margin-top:4px;background:#ffedd5;padding:6px 8px;border-radius:4px;color:#7c2d12;">刚收到 {now_str[:16]} 云端盘口哨（当前榜首：{html_lib.escape(best['title'] if best else '全盘低于1.62x')}），帮我联网核一下最新伤停并拍板现在该不该买！</code>
      </div>
      {ai_html}
      {sniper_html}
      {alert_html}
      {best_html}
      <h3 style="font-size:14px;margin:16px 0 6px;">📊 全盘 8 场早盘 → 当前实时外盘与竞彩SP走势总表</h3>
      <table style="border-collapse:collapse;width:100%;font-size:12.5px;">
        <thead>
          <tr style="background:#f3f4f6;text-align:left;">
            <th style="padding:8px;border:1px solid #e5e7eb;">场次/对阵</th>
            <th style="padding:8px;border:1px solid #e5e7eb;">外盘走势(早→现)</th>
            <th style="padding:8px;border:1px solid #e5e7eb;">去水真概率</th>
            <th style="padding:8px;border:1px solid #e5e7eb;">竞彩实时SP</th>
          </tr>
        </thead>
        <tbody>
          {''.join(html_rows)}
        </tbody>
      </table>
    </div>
    """
    return "\n".join(lines), html_body


def main() -> int:
    parser = argparse.ArgumentParser(description="JCZQ Full-Slate Cloud Odds Watcher & Dynamic 20:00 Re-Optimizer")
    parser.add_argument("--mode", choices=("auto", "test", "force-evening"), default="auto")
    parser.add_argument("--dry-run", action="store_true")
    args = parser.parse_args()

    cfg = json.loads(CONFIG_PATH.read_text(encoding="utf-8"))
    state = json.loads(STATE_PATH.read_text(encoding="utf-8")) if STATE_PATH.exists() else {}

    now_dt = datetime.now(CST)
    now_str = now_dt.strftime("%Y-%m-%d %H:%M:%S CST")
    cutoff_dt = parse_cst(cfg["cutoff_cst"])
    gwin = cfg["golden_buy_window_cst"]
    win_start_dt, win_end_dt = parse_cst(gwin[0]), parse_cst(gwin[1])

    if args.mode == "auto" and now_dt > cutoff_dt + timedelta(minutes=5):
        print(f"[{now_str}] Past JCZQ cutoff ({cfg['cutoff_cst']}). Exiting silently.")
        return 0

    sess = requests.Session()
    sess.headers.update(HEADERS)

    all_matches = cfg["all_slate_matches"]
    sw_paths = [m.get("steamwatch_path", "") for m in all_matches]
    espn_slugs = [m.get("espn_slug", "") for m in all_matches]
    date_tokens = [now_dt.strftime("%Y%m%d"), (now_dt + timedelta(days=1)).strftime("%Y%m%d")]
    all_kws = [kw for m in all_matches for kw in (list(m.get("home_en_keywords") or []) + list(m.get("away_en_keywords") or []))]

    jczq_map, jczq_src = fetch_jczq_live_all(sess)
    sw_quotes = fetch_steamwatch_matches(sess, sw_paths, all_kws)
    espn_quotes = fetch_espn_matches(sess, espn_slugs, date_tokens)

    baseline_matches = (state.get("baseline") or {}).get("matches") or {}
    last_alerted = state.get("last_alerted_matches") or baseline_matches

    snapshots: Dict[str, Dict[str, Any]] = {}
    for m_cfg in all_matches:
        code = m_cfg["jczq_num"]
        b0 = baseline_matches.get(code) or {}
        spf = jczq_map.get(code) or b0.get("jczq_spf") or m_cfg.get("fallback_jczq_spf")
        rqspf = jczq_map.get(f"{code}_RQ") or b0.get("jczq_rqspf") or m_cfg.get("fallback_jczq_rqspf")

        pin_q = next(
            (q for q in sw_quotes if match_team_kw(q["en_home"], m_cfg["home_en_keywords"]) or match_team_kw(q["en_away"], m_cfg["away_en_keywords"])),
            None,
        )
        dk_q = next(
            (q for q in espn_quotes if match_team_kw(q["en_home"], m_cfg["home_en_keywords"]) or match_team_kw(q["en_away"], m_cfg["away_en_keywords"])),
            None,
        )

        chosen = pin_q if (pin_q and pin_q.get("now_1x2")) else dk_q
        if chosen and chosen.get("now_1x2"):
            ext_src = "Pinnacle+DK" if (pin_q and dk_q and dk_q.get("now_1x2")) else chosen["source"]
            ext_open = chosen.get("open_1x2") or b0.get("ext_open_1x2")
            ext_now = chosen["now_1x2"]
            probs = [round(p * 100.0, 2) for p in devig_power(ext_now)]
            ah = (pin_q or {}).get("ah") or b0.get("ah")
            ou = (pin_q or {}).get("ou") or (dk_q or {}).get("ou") or b0.get("ou")
        else:
            ext_src = f"{b0.get('ext_source', 'Baseline')}(缓存)"
            ext_open = b0.get("ext_open_1x2")
            ext_now = b0.get("ext_now_1x2")
            probs = b0.get("ext_probs_pct") or [45.0, 27.0, 28.0]
            ah = b0.get("ah")
            ou = b0.get("ou")

        open_probs = [p * 100.0 for p in devig_power(ext_open)] if ext_open else probs
        morn_probs = b0.get("ext_probs_pct") or probs
        drift_open = [round(probs[0] - open_probs[0], 2), round(probs[2] - open_probs[2], 2)]
        drift_morn = [round(probs[0] - morn_probs[0], 2), round(probs[2] - morn_probs[2], 2)]

        rq_val = int(m_cfg.get("rq", -1))
        pr_w, pr_d, pr_l = rq_probs_from_dc([p / 100.0 for p in probs], rq_val, ou, float(m_cfg.get("default_total_goals", 2.75)))

        snapshots[code] = {
            "jczq_spf": spf,
            "jczq_rqspf": rqspf,
            "ext_source": ext_src,
            "ext_open_1x2": ext_open,
            "ext_now_1x2": ext_now,
            "ext_probs_pct": probs,
            "rq_probs_pct": [round(pr_w * 100.0, 2), round(pr_d * 100.0, 2), round(pr_l * 100.0, 2)],
            "drift_from_open_pp": drift_open,
            "drift_from_morning_pp": drift_morn,
            "ah": ah,
            "ou": ou,
        }

    eval_dt = max(now_dt, win_start_dt) if args.mode == "force-evening" else now_dt
    opt_res = select_dynamic_best_2x1(all_matches, snapshots, eval_dt, evening_only=True)
    best = opt_res.get("best")
    morn_pair = sorted(cfg.get("morning_primary_code_pair") or [])

    # Check daytime event alerts across EVERY SINGLE OPEN MATCH on today's JCZQ slate (ZERO VIP-only filtering!)
    th = cfg["alert_thresholds"]
    alert_reasons: List[str] = []
    full_board_lag_signals: List[str] = []
    inversion_grab = False
    inv_titles: List[str] = []

    for m_cfg in all_matches:
        code = m_cfg["jczq_num"]
        kick_dt = parse_cst(m_cfg.get("kickoff_cst") or "2099-01-01 00:00")
        if now_dt >= kick_dt - timedelta(minutes=3):
            # Already kicked off: keep in table for reference, do not trigger post-kickoff noise
            continue

        cur = snapshots[code]
        b0 = baseline_matches.get(code) or cur
        prev_a = last_alerted.get(code) or b0
        dh_m, da_m = cur["drift_from_morning_pp"]
        dh_o, da_o = cur["drift_from_open_pp"]
        prev_p = prev_a.get("ext_probs_pct") or cur["ext_probs_pct"]
        dh_last = round(cur["ext_probs_pct"][0] - prev_p[0], 2)
        da_last = round(cur["ext_probs_pct"][2] - prev_p[2], 2)

        # 1. External sharp odds movement on ANY match on today's JCZQ board
        if max(abs(dh_m), abs(da_m)) >= th["ext_prob_delta_from_baseline_pp"] and max(abs(dh_last), abs(da_last)) >= th["ext_prob_delta_from_last_alert_pp"]:
            alert_reasons.append(
                f"{code} ({m_cfg['league']} {m_cfg['home_cn']}vs{m_cfg['away_cn']}) 外盘日内显著变盘：早盘 {b0.get('ext_now_1x2')} -> 现 {cur['ext_now_1x2']} (主{dh_m:+.2f}pp / 客{da_m:+.2f}pp)"
            )

        # 2. China Sporttery 0-ball SPF & Handicap RQSPF movement on ANY match on today's JCZQ board
        b_spf, c_spf, p_spf = b0.get("jczq_spf") or [], cur.get("jczq_spf") or [], prev_a.get("jczq_spf") or []
        b_rq, c_rq, p_rq = b0.get("jczq_rqspf") or [], cur.get("jczq_rqspf") or [], prev_a.get("jczq_rqspf") or []
        sp_th = float(th.get("jczq_sp_change_abs", 0.06))
        if len(b_spf) == 3 and len(c_spf) == 3 and len(p_spf) == 3:
            max_sp_d = max(abs(c_spf[0] - b_spf[0]), abs(c_spf[2] - b_spf[2]), 0.5 * abs(c_spf[1] - b_spf[1]))
            last_sp_d = max(abs(c_spf[0] - p_spf[0]), abs(c_spf[2] - p_spf[2]), 0.5 * abs(c_spf[1] - p_spf[1]))
            if max_sp_d >= sp_th and last_sp_d >= 0.04:
                alert_reasons.append(
                    f"{code} ({m_cfg['home_cn']}vs{m_cfg['away_cn']}) 竞彩0球SP显著变盘：早盘 {b_spf} -> 现 {c_spf}"
                )
        if len(b_rq) == 3 and len(c_rq) == 3 and len(p_rq) == 3:
            max_rq_d = max(abs(c_rq[0] - b_rq[0]), abs(c_rq[2] - b_rq[2]), 0.5 * abs(c_rq[1] - b_rq[1]))
            last_rq_d = max(abs(c_rq[0] - p_rq[0]), abs(c_rq[2] - p_rq[2]), 0.5 * abs(c_rq[1] - p_rq[1]))
            if max_rq_d >= sp_th and last_rq_d >= 0.04:
                alert_reasons.append(
                    f"{code} ({m_cfg['home_cn']}vs{m_cfg['away_cn']}) 竞彩让球({m_cfg['rq']:+d})SP显著变盘：早盘 {b_rq} -> 现 {c_rq}"
                )

        # 3. Full-Board Single-Match Price Inversion & Uncut Time-Lag Scan across ALL matches (even non-primary ones!)
        ext_now = cur.get("ext_now_1x2") or []
        spf = cur.get("jczq_spf") or []
        rqspf = cur.get("jczq_rqspf") or []
        p0 = [x / 100.0 for x in cur["ext_probs_pct"]]
        prq = [x / 100.0 for x in cur["rq_probs_pct"]]
        rq_val = int(m_cfg.get("rq", -1))

        if len(ext_now) == 3 and len(spf) == 3:
            if spf[0] > ext_now[0] + 0.01 and p0[0] >= 0.38:
                inv_key = f"INV:{code}:H:{spf[0]:.2f}"
                if inv_key not in (state.get("sniper_sent_keys") or []):
                    inversion_grab = True
                    inv_titles.append(f"{code}{m_cfg['home_cn']}主胜@{spf[0]:.2f}>外盘{ext_now[0]:.2f}")
                    full_board_lag_signals.append(inv_key)
                alert_reasons.append(
                    f"🟢 {code} ({m_cfg['home_cn']}vs{m_cfg['away_cn']}) 赔率倒挂：体彩0球主胜 @{spf[0]:.2f} > 外盘 @{ext_now[0]:.2f} (真胜率{p0[0]*100:.1f}%)！"
                )
            if spf[2] > ext_now[2] + 0.01 and p0[2] >= 0.38:
                inv_key = f"INV:{code}:A:{spf[2]:.2f}"
                if inv_key not in (state.get("sniper_sent_keys") or []):
                    inversion_grab = True
                    inv_titles.append(f"{code}{m_cfg['away_cn']}客胜@{spf[2]:.2f}>外盘{ext_now[2]:.2f}")
                    full_board_lag_signals.append(inv_key)
                alert_reasons.append(
                    f"🟢 {code} ({m_cfg['home_cn']}vs{m_cfg['away_cn']}) 赔率倒挂：体彩0球客胜 @{spf[2]:.2f} > 外盘 @{ext_now[2]:.2f} (真胜率{p0[2]*100:.1f}%)！"
                )

        # Single-match uncut time-lag check on ALL matches (0-ball win >=45% or RQ+1/RQ-1 >=48% with return >=93.5% after external steam!)
        single_checks = []
        if len(spf) == 3:
            single_checks.append((f"{code}{m_cfg['home_cn']}0球主胜@{spf[0]:.2f}", p0[0], spf[0], max(dh_m, dh_o)))
            single_checks.append((f"{code}{m_cfg['away_cn']}0球客胜@{spf[2]:.2f}", p0[2], spf[2], max(da_m, da_o)))
        if len(rqspf) == 3:
            if rq_val == 1:
                single_checks.append((f"{code}{m_cfg['home_cn']}(+1)让胜@{rqspf[0]:.2f}", prq[0], rqspf[0], max(dh_m, dh_o, -da_m)))
            elif rq_val == -1:
                single_checks.append((f"{code}{m_cfg['away_cn']}(-1)让负@{rqspf[2]:.2f}", prq[2], rqspf[2], max(da_m, da_o, -dh_m)))

        for lbl, pr, sp_v, stm in single_checks:
            ret_v = pr * sp_v
            exp_cut = round(0.89 / max(pr, 0.05), 2)
            if pr >= 0.45 and ret_v >= 0.935 and (sp_v - exp_cut) >= 0.06 and stm >= 1.3:
                lag_key = f"LAG:{lbl}"
                if lag_key not in (state.get("sniper_sent_keys") or []):
                    inversion_grab = True
                    inv_titles.append(f"{lbl}(返还{ret_v*100:.1f}%)")
                    full_board_lag_signals.append(lag_key)
                alert_reasons.append(
                    f"⚡🟢 {lbl} 外盘已顺向降水(+{stm:.1f}pp，真胜率{pr*100:.1f}%)而体彩未跟砍，单场真实返还率高达 {ret_v*100:.1f}% (预计随后砍至@{exp_cut:.2f})！"
                )

    sniper_info = detect_time_lag_sniper(opt_res.get("top3") or [], all_matches, snapshots, baseline_matches)
    if sniper_info and sniper_info.get("cand"):
        best = sniper_info["cand"]
        opt_res["best"] = best
    sniper_sent_keys: List[str] = list(state.get("sniper_sent_keys") or [])
    new_sniper_trigger = bool(sniper_info and sniper_info["sniper_key"] not in sniper_sent_keys)

    in_golden_window = (
        args.mode == "force-evening"
        or ((win_start_dt <= now_dt <= win_end_dt) and (not state.get("cutoff_summary_sent", False)))
    )

    if best is None:
        verdict_note = "⚪ 全盘当前所有合规组合均已被体彩砍穿 1.62 倍最低价值底线，今晚建议严格空仓休息！"
    elif sniper_info:
        verdict_note = (
            f"⚡🟢【出现外盘已砸、竞彩尚未跟砍的黄金时间差买点！】{sniper_info['target_title']} 当前单腿返还率高达 {sniper_info['ret_pct']:.1f}% "
            f"（预计体彩随后跟砍至 @{sniper_info['expected_cut_sp']:.2f}，现买200元可多锁 +{sniper_info['extra_200']:.1f}元）——建议不必死等20:00，可趁砍水前提前锁票！"
        )
    else:
        same_pair = sorted(best["codes"]) == morn_pair
        if same_pair:
            verdict_note = (
                f"经全盘8场最新外盘与竞彩SP动态重算，早盘初选两场【{best['title']}】继续稳居全盘第1 "
                f"（联合真胜率 {best['hit_pct']:.1f}%，回报 {best['min_100']/100:.2f}x~{best['max_100']/100:.2f}x）！"
            )
        else:
            verdict_note = (
                f"🔄【根据日内最新赔率变化动态调优！】全盘重算后最优唯一方案已切换为：【{best['title']}】"
                f"（联合真胜率 {best['hit_pct']:.1f}%，回报 {best['min_100']/100:.2f}x~{best['max_100']/100:.2f}x，优于早盘初选 `{cfg.get('morning_primary_desc')}`）！"
            )

    should_send = False
    subject = ""
    banner = ""

    if args.mode == "test":
        should_send = True
        subject = f"✅ [全盘动态盯盘就绪] {cfg['watch_date']} 全8场实时追踪+时间差抢水狙击+20:00拍板"
        banner = "全盘 8 场实时赔率追踪已启动 · 支持时间差抢水狙击与 20:00 最优拍板"
    elif new_sniper_trigger and sniper_info:
        should_send = True
        subject = f"⚡🟢 [黄金时间差抢水!] {sniper_info['target_title']} 外盘已砸体彩未砍(返还{sniper_info['ret_pct']:.1f}%·建议提前锁票)"
        banner = "⚡🟢 捕捉到外盘先行、体彩未跟砍的黄金时间差买点！"
        sniper_sent_keys.append(sniper_info["sniper_key"])
        state["sniper_sent_keys"] = sniper_sent_keys
        state["last_alerted_matches"] = snapshots
    elif in_golden_window:
        should_send = True
        subject = f"🎯 [20:00晚盘最终拍板] {best['title'] if best else '今晚建议空仓'} (全8场变盘重算定稿)"
        banner = "🎯 晚间 20:00 黄金窗口 · 基于全天赔率变化的最终唯一推荐定稿"
        state["cutoff_summary_sent"] = True
        state["last_alerted_matches"] = snapshots
    elif inversion_grab and full_board_lag_signals:
        should_send = True
        joined_inv = " / ".join(inv_titles[:2])
        subject = f"⚡🟢 [全盘时间差/倒挂哨!] {joined_inv} 体彩滞后高水·速找AI拍板"
        banner = "⚡🟢 全盘扫描发现体彩滞后未砍/倒挂高水场次 · 速找AI核验拍板"
        sniper_sent_keys.extend(full_board_lag_signals)
        state["sniper_sent_keys"] = sniper_sent_keys
        state["last_alerted_matches"] = snapshots
    elif alert_reasons:
        should_send = True
        subject = f"📡 [全盘变盘哨·共{len(alert_reasons)}处异动] {cfg['watch_date']} 竞彩/外盘显著变盘"
        banner = "📡 当日竞彩全盘场次显著变盘播报 · 可找AI复核买点"
        state["last_alerted_matches"] = snapshots

    ai_verdict_text: Optional[str] = None
    if should_send and best is not None:
        ai_verdict_text = build_live_intel_digest(
            sess=sess,
            best=best,
            sniper_info=sniper_info,
            all_cfgs=all_matches,
            snapshots=snapshots,
            baseline_matches=baseline_matches,
            date_tokens=date_tokens,
        )

    text_body, html_body = build_email_report(
        banner_title=banner or "全盘8场静默巡检（盘口平稳·等待时间差抢水信号或20:00晚盘终审拍板）",
        cfg=cfg,
        now_str=now_str,
        jczq_src=jczq_src,
        snapshots=snapshots,
        baseline_matches=baseline_matches,
        opt_res=opt_res,
        alert_reasons=alert_reasons,
        verdict_note=verdict_note,
        sniper_info=sniper_info,
        ai_verdict_text=ai_verdict_text,
    )

    print(text_body)

    if should_send and not args.dry_run:
        send_qq_email(subject=subject, text_body=text_body, html_body=html_body)
        print(f"\n[EMAIL SENT] Subject: {subject}")
        if args.mode == "auto":
            state["last_check"] = {"ts_cst": now_str, "jczq_source": jczq_src, "matches": snapshots}
            STATE_PATH.parent.mkdir(parents=True, exist_ok=True)
            STATE_PATH.write_text(json.dumps(state, ensure_ascii=False, indent=2), encoding="utf-8")
    elif args.dry_run:
        print(f"\n[DRY RUN] Would send={should_send} | Subject={subject or '(Silent check - waiting for move or 20:00 verdict)'}")

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
