# -*- coding: utf-8 -*-
"""
JCZQ Cloud Odds Watcher & QQ Mail Alert Engine
==============================================
Designed for 24/7 zero-cost cloud execution via GitHub Actions (works even when user's PC is powered off).
Dependencies: Python 3.10+ stdlib + `requests` ONLY.

Data Sources:
1. SteamWatch (https://steamwatch.io) -> Real-time Pinnacle Open -> Now 1X2, Asian Handicap, Over/Under
2. ESPN Public API (https://site.api.espn.com) -> Real-time DraftKings 1X2, Over/Under & official lineup check
3. China Sporttery Official API (webapi.sporttery.cn) + 500.com -> Real-time JCZQ official SP (with overseas fallback)

Email Delivery:
- QQ Mail SSL SMTP (`smtp.qq.com:465`), reading `QQ_EMAIL` and `QQ_SMTP_AUTH_CODE` from GitHub Secrets / env vars.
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
import os
from pathlib import Path
import re
import smtplib
import ssl
from typing import Any, Dict, List, Optional, Sequence, Tuple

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
OUTCOME_NAMES = ("主胜", "平", "客胜")
RQ_OUTCOME_NAMES = ("让胜", "让平", "让负")


def devig_power(odds: Sequence[float]) -> List[float]:
    """Exact 1-parameter power devigging (Shin/Power bisection)."""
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
    if v > 0:
        return round(1.0 + v / 100.0, 4)
    return round(1.0 + 100.0 / abs(v), 4)


def parse_cst(dt_str: str) -> datetime:
    for fmt in ("%Y-%m-%d %H:%M:%S", "%Y-%m-%d %H:%M"):
        try:
            return datetime.strptime(dt_str.strip(), fmt).replace(tzinfo=CST)
        except ValueError:
            continue
    raise ValueError(f"Cannot parse CST datetime: {dt_str}")


def fetch_jczq_live_spf(sess: requests.Session) -> Tuple[Dict[str, List[float]], str]:
    """Fetch real-time JCZQ 0-ball SPF odds via official Sporttery JSON first, then 500.com HTML."""
    out: Dict[str, List[float]] = {}
    # Source 1: Official China Sporttery Gateway JSON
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
                    h, d, a = had.get("h"), had.get("d"), had.get("a")
                    if mnum and h and d and a:
                        out[mnum] = [round(float(h), 2), round(float(d), 2), round(float(a), 2)]
                    hhad = m.get("hhad") or {}
                    rh, rd, ra = hhad.get("h"), hhad.get("d"), hhad.get("a")
                    if mnum and rh and rd and ra:
                        out[f"{mnum}_RQ"] = [round(float(rh), 2), round(float(rd), 2), round(float(ra), 2)]
            if out:
                return out, "体彩官网实时"
    except Exception:
        pass

    # Source 2: 500.com live HTML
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
                sp_pairs = re.findall(
                    r'data-type="nspf"[^>]*data-value="([^"]+)"[^>]*data-sp="([^"]+)"',
                    row,
                )
                nmap = {k: float(v) for k, v in sp_pairs if v and v != "--"}
                if all(k in nmap for k in ("3", "1", "0")):
                    out[mnum] = [round(nmap["3"], 2), round(nmap["1"], 2), round(nmap["0"], 2)]
                rq_pairs = re.findall(
                    r'data-type="spf"[^>]*data-value="([^"]+)"[^>]*data-sp="([^"]+)"',
                    row,
                )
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
    """Fetch real-time Pinnacle Open->Now 1X2, Asian Handicap, and Totals O/U from SteamWatch."""
    quotes: List[Dict[str, Any]] = []
    seen_hrefs = set()
    kw_low = [k.lower() for k in target_keywords if k]
    for sw_p in set(p for p in sw_paths if p):
        try:
            idx_html = sess.get("https://steamwatch.io" + sw_p, timeout=8).text
            anchors = re.findall(
                r'<a[^>]*href="(/match/[a-f0-9]{20,40})"[^>]*>([\s\S]*?)</a>',
                idx_html,
            )
            for href, inner in anchors[:40]:
                if href in seen_hrefs:
                    continue
                label = " ".join(re.sub(r"<[^>]+>", " ", inner).split())
                if " vs " not in label:
                    continue
                if kw_low and not any(k in label.lower() for k in kw_low):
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

                quotes.append(
                    {
                        "source": "Pinnacle",
                        "en_home": eh,
                        "en_away": ea,
                        "open_1x2": open_1x2,
                        "now_1x2": now_1x2,
                        "ah": ah,
                        "ou": ou,
                    }
                )
        except Exception:
            continue
    return quotes


def fetch_espn_matches(sess: requests.Session, slugs: Sequence[str], dates: Sequence[str]) -> List[Dict[str, Any]]:
    """Fetch DraftKings odds & official lineup status from ESPN."""
    quotes: List[Dict[str, Any]] = []
    for slug in set(s for s in slugs if s):
        for dt in set(dates):
            try:
                url = f"https://site.api.espn.com/apis/site/v2/sports/soccer/{slug}/scoreboard?dates={dt}"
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
                    open_t, now_t = None, None
                    if ol and ol[0]:
                        ml = ol[0].get("moneyline") or {}
                        oh = american_to_decimal(((ml.get("home") or {}).get("open") or {}).get("odds"))
                        od = american_to_decimal(((ml.get("draw") or {}).get("open") or {}).get("odds"))
                        oa = american_to_decimal(((ml.get("away") or {}).get("open") or {}).get("odds"))
                        nh = american_to_decimal(((ml.get("home") or {}).get("close") or {}).get("odds"))
                        nd = american_to_decimal(((ml.get("draw") or {}).get("close") or {}).get("odds"))
                        na = american_to_decimal(((ml.get("away") or {}).get("close") or {}).get("odds"))
                        if oh and od and oa:
                            open_t = [round(oh, 2), round(od, 2), round(oa, 2)]
                        if nh and nd and na:
                            now_t = [round(nh, 2), round(nd, 2), round(na, 2)]
                    quotes.append(
                        {
                            "source": "DraftKings",
                            "en_home": hn,
                            "en_away": an,
                            "open_1x2": open_t,
                            "now_1x2": now_t,
                            "espn_event_id": str(ev.get("id") or ""),
                        }
                    )
            except Exception:
                continue
    return quotes


def match_team_kw(en_name: str, keywords: Sequence[str]) -> bool:
    low = en_name.lower()
    return any(kw.lower() in low for kw in keywords)


def compute_optimal_dutching(
    legs_data: Sequence[Tuple[Dict[str, Any], Dict[str, Any]]],
    total_units: int = 50,
) -> Dict[str, Any]:
    """Compute exact integer unit allocation maximizing worst-case branch payout for 2x1 parlay."""
    branch_defs: List[Tuple[str, float]] = []
    choices_per_leg: List[List[Tuple[str, float]]] = []
    for leg_cfg, snap in legs_data:
        spf = snap["jczq_spf"]
        names = RQ_OUTCOME_NAMES if leg_cfg.get("pool") == "RQSPF" else OUTCOME_NAMES
        leg_choices = []
        for idx in leg_cfg["pick_indices"]:
            leg_choices.append((f"{leg_cfg['jczq_num']}{names[idx]}@{spf[idx]:.2f}", float(spf[idx])))
        choices_per_leg.append(leg_choices)

    for combo in itertools.product(*choices_per_leg):
        lbl = " × ".join(c[0] for c in combo)
        mult = 1.0
        for c in combo:
            mult *= c[1]
        branch_defs.append((lbl, round(mult, 4)))

    if len(branch_defs) == 1:
        b_lbl, b_mult = branch_defs[0]
        payout = round(total_units * 2.0 * b_mult, 2)
        return {
            "branches": [{"label": b_lbl, "units": total_units, "rmb": total_units * 2, "payout_rmb": payout}],
            "min_payout": payout,
            "max_payout": payout,
        }

    # Exact integer search for 2..4 branches
    inv_sum = sum(1.0 / m for _, m in branch_defs)
    ideal = [total_units * (1.0 / m) / inv_sum for _, m in branch_defs]
    ranges = [range(max(1, int(u) - 4), min(total_units, int(u) + 5)) for u in ideal]

    best_alloc: Optional[Tuple[int, ...]] = None
    best_min_pay = -1.0
    for cand in itertools.product(*ranges):
        if sum(cand) != total_units:
            continue
        min_p = min(u * 2.0 * branch_defs[i][1] for i, u in enumerate(cand))
        if min_p > best_min_pay:
            best_min_pay = min_p
            best_alloc = cand

    if best_alloc is None:
        u0 = total_units // len(branch_defs)
        best_alloc = tuple([u0] * (len(branch_defs) - 1) + [total_units - u0 * (len(branch_defs) - 1)])

    out_branches = []
    for i, (lbl, mult) in enumerate(branch_defs):
        u = best_alloc[i]
        out_branches.append(
            {
                "label": lbl,
                "units": u,
                "rmb": u * 2,
                "payout_rmb": round(u * 2.0 * mult, 2),
            }
        )
    pays = [b["payout_rmb"] for b in out_branches]
    return {"branches": out_branches, "min_payout": min(pays), "max_payout": max(pays)}


def send_qq_email(subject: str, text_body: str, html_body: str) -> None:
    qq_email = (os.environ.get("QQ_EMAIL") or "").strip()
    auth_code = (os.environ.get("QQ_SMTP_AUTH_CODE") or "").strip()
    recipient = (os.environ.get("NOTIFY_TO_EMAIL") or qq_email).strip()
    if not qq_email or not auth_code:
        raise RuntimeError(
            "Missing QQ_EMAIL or QQ_SMTP_AUTH_CODE environment variables! "
            "Please add them in GitHub Repository -> Settings -> Secrets and variables -> Actions."
        )

    msg = MIMEMultipart("alternative")
    msg["From"] = formataddr((str(Header("竞足外盘云盯盘", "utf-8")), qq_email))
    msg["To"] = recipient
    msg["Subject"] = Header(subject, "utf-8")
    msg.attach(MIMEText(text_body, "plain", "utf-8"))
    msg.attach(MIMEText(html_body, "html", "utf-8"))

    ctx = ssl.create_default_context()
    with smtplib.SMTP_SSL("smtp.qq.com", 465, context=ctx, timeout=15) as server:
        server.login(qq_email, auth_code)
        server.sendmail(qq_email, [recipient], msg.as_string())


def build_email_content(
    banner_title: str,
    cfg: Dict[str, Any],
    now_str: str,
    jczq_src: str,
    snapshots: Dict[str, Dict[str, Any]],
    baseline_matches: Dict[str, Dict[str, Any]],
    dutching: Dict[str, Any],
    alert_reasons: Sequence[str],
    verdict_note: str,
) -> Tuple[str, str]:
    lines = [
        f"【{banner_title}】",
        f"巡检时间：{now_str}（竞彩源：{jczq_src}）",
        f"监控方案：{cfg['title']}",
        f"综合结论：{verdict_note}",
        "",
    ]
    if alert_reasons:
        lines.append("⚠️ 触发原因：")
        for r in alert_reasons:
            lines.append(f"  - {r}")
        lines.append("")

    html_rows = []
    all_cfgs = list(cfg["primary_legs"]) + list(cfg.get("backup_matches") or [])
    for m_cfg in all_cfgs:
        code = m_cfg["jczq_num"]
        cur = snapshots.get(code)
        if not cur:
            continue
        b0 = baseline_matches.get(code) or cur
        d_pick = round(cur["pick_prob_pct"] - b0.get("pick_prob_pct", cur["pick_prob_pct"]), 2)
        sign_str = f"{d_pick:+.2f}pp"
        lines.append(f"■ {code} {m_cfg['home_cn']} vs {m_cfg['away_cn']} | 推荐：{m_cfg['pick_label']}")
        lines.append(f"  - 外盘({cur['ext_source']}): 初盘 {cur['ext_open_1x2']} -> 即时 {cur['ext_now_1x2']}")
        lines.append(
            f"  - 推荐项去水真胜率: {cur['pick_prob_pct']:.2f}% (较12:07基线 {sign_str}) | "
            f"三项真概率: 胜{cur['ext_probs_pct'][0]:.1f}%/平{cur['ext_probs_pct'][1]:.1f}%/负{cur['ext_probs_pct'][2]:.1f}%"
        )
        lines.append(f"  - 亚盘AH: {cur['ah']} | 大小球OU: {cur['ou']}")
        lines.append(f"  - 竞彩0球SP: {cur['jczq_spf']} (基线: {b0.get('jczq_spf')})")
        lines.append("")

        color = "#16a34a" if d_pick >= 0 else ("#dc2626" if d_pick <= -1.5 else "#d97706")
        html_rows.append(
            f"""
            <tr>
              <td style="padding:10px;border:1px solid #e5e7eb;"><b>{code}</b><br>{m_cfg['home_cn']} vs {m_cfg['away_cn']}</td>
              <td style="padding:10px;border:1px solid #e5e7eb;"><b>{m_cfg['pick_label']}</b></td>
              <td style="padding:10px;border:1px solid #e5e7eb;">{cur['ext_source']}<br>初: {cur['ext_open_1x2']}<br><b>现: {cur['ext_now_1x2']}</b><br>AH: {cur['ah']}</td>
              <td style="padding:10px;border:1px solid #e5e7eb;color:{color};"><b>{cur['pick_prob_pct']:.2f}%</b><br>({sign_str})</td>
              <td style="padding:10px;border:1px solid #e5e7eb;"><b>{cur['jczq_spf']}</b><br><span style="color:#6b7280;font-size:12px;">基线: {b0.get('jczq_spf')}</span></td>
            </tr>
            """
        )

    lines.append(f"💰 最新 {cfg['stake_rmb']}元 ({cfg['total_units']}注) 均利配注表（预计返款 {dutching['min_payout']:.2f}~{dutching['max_payout']:.2f}元）：")
    dutch_html_items = []
    for b in dutching["branches"]:
        lines.append(f"  - {b['label']}：{b['units']}注 ({b['rmb']}元) -> 中奖返 {b['payout_rmb']:.2f}元")
        dutch_html_items.append(
            f"<li><b>{b['label']}</b>：打 <b>{b['units']} 注（{b['rmb']} 元）</b> → 返款 <b>{b['payout_rmb']:.2f} 元</b></li>"
        )

    alert_html = ""
    if alert_reasons:
        items = "".join(f"<li>{html_lib.escape(r)}</li>" for r in alert_reasons)
        alert_html = f'<div style="background:#fef2f2;border-left:4px solid #ef4444;padding:10px 14px;margin:12px 0;"><b>⚠️ 异动触发原因：</b><ul style="margin:6px 0 0 18px;">{items}</ul></div>'

    html_body = f"""
    <div style="font-family:-apple-system,BlinkMacSystemFont,'Segoe UI',Roboto,sans-serif;max-width:680px;margin:0 auto;color:#111827;line-height:1.5;">
      <h2 style="margin-bottom:4px;color:#1d4ed8;">{html_lib.escape(banner_title)}</h2>
      <p style="margin:2px 0;color:#4b5563;font-size:13px;">巡检时间：{now_str} ｜ 竞彩数据源：{jczq_src}</p>
      <div style="background:#eff6ff;border-left:4px solid #2563eb;padding:10px 14px;margin:12px 0;">
        <b>📌 综合判断：</b>{html_lib.escape(verdict_note)}
      </div>
      {alert_html}
      <table style="border-collapse:collapse;width:100%;font-size:13px;margin:12px 0;">
        <thead>
          <tr style="background:#f3f4f6;text-align:left;">
            <th style="padding:8px;border:1px solid #e5e7eb;">场次/对阵</th>
            <th style="padding:8px;border:1px solid #e5e7eb;">首推方向</th>
            <th style="padding:8px;border:1px solid #e5e7eb;">尖端外盘(初→现)</th>
            <th style="padding:8px;border:1px solid #e5e7eb;">推荐真胜率</th>
            <th style="padding:8px;border:1px solid #e5e7eb;">竞彩实时SP</th>
          </tr>
        </thead>
        <tbody>
          {''.join(html_rows)}
        </tbody>
      </table>
      <div style="background:#f9fafb;border:1px solid #e5e7eb;border-radius:6px;padding:12px 16px;">
        <b>💰 最新 {cfg['stake_rmb']} 元（{cfg['total_units']} 注）最优配注（返款 {dutching['min_payout']:.2f}~{dutching['max_payout']:.2f} 元）：</b>
        <ul style="margin:8px 0 0 18px;">
          {''.join(dutch_html_items)}
        </ul>
      </div>
      <p style="color:#9ca3af;font-size:12px;margin-top:14px;">由 GitHub Actions 云端自动巡检发送（本地电脑关机不影响后台持续盯盘，今晚 22:00 竞彩截单后自动静默）。</p>
    </div>
    """
    return "\n".join(lines), html_body


def main() -> int:
    parser = argparse.ArgumentParser(description="JCZQ Cloud External Odds Watcher")
    parser.add_argument("--mode", choices=("auto", "test"), default="auto")
    parser.add_argument("--dry-run", action="store_true", help="Fetch and print without sending email")
    args = parser.parse_args()

    cfg = json.loads(CONFIG_PATH.read_text(encoding="utf-8"))
    state = json.loads(STATE_PATH.read_text(encoding="utf-8")) if STATE_PATH.exists() else {}

    now_dt = datetime.now(CST)
    now_str = now_dt.strftime("%Y-%m-%d %H:%M:%S CST")
    cutoff_dt = parse_cst(cfg["cutoff_cst"])
    gwin = cfg.get("golden_buy_window_cst") or cfg.get("pre_cutoff_window_cst")
    win_start_dt = parse_cst(gwin[0])
    win_end_dt = parse_cst(gwin[1])

    if args.mode == "auto" and now_dt > cutoff_dt + timedelta(minutes=5):
        print(f"[{now_str}] Past JCZQ cutoff ({cfg['cutoff_cst']}). Exiting silently.")
        return 0

    sess = requests.Session()
    sess.headers.update(HEADERS)

    all_matches = list(cfg["primary_legs"]) + list(cfg.get("backup_matches") or [])
    sw_paths = [m.get("steamwatch_path", "") for m in all_matches]
    espn_slugs = [m.get("espn_slug", "") for m in all_matches]
    date_tokens = [
        now_dt.strftime("%Y%m%d"),
        (now_dt + timedelta(days=1)).strftime("%Y%m%d"),
    ]

    all_kws = [
        kw
        for m in all_matches
        for kw in (list(m.get("home_en_keywords") or []) + list(m.get("away_en_keywords") or []))
    ]
    jczq_map, jczq_src = fetch_jczq_live_spf(sess)
    sw_quotes = fetch_steamwatch_matches(sess, sw_paths, all_kws)
    espn_quotes = fetch_espn_matches(sess, espn_slugs, date_tokens)

    baseline_matches = (state.get("baseline") or {}).get("matches") or {}
    last_alerted = state.get("last_alerted_matches") or baseline_matches

    snapshots: Dict[str, Dict[str, Any]] = {}
    for m_cfg in all_matches:
        code = m_cfg["jczq_num"]
        b0 = baseline_matches.get(code) or {}
        map_key = f"{code}_RQ" if m_cfg.get("pool") == "RQSPF" else code
        spf = jczq_map.get(map_key) or b0.get("jczq_spf") or m_cfg["fallback_jczq_spf"]

        pin_q = next(
            (
                q
                for q in sw_quotes
                if match_team_kw(q["en_home"], m_cfg["home_en_keywords"])
                or match_team_kw(q["en_away"], m_cfg["away_en_keywords"])
            ),
            None,
        )
        dk_q = next(
            (
                q
                for q in espn_quotes
                if match_team_kw(q["en_home"], m_cfg["home_en_keywords"])
                or match_team_kw(q["en_away"], m_cfg["away_en_keywords"])
            ),
            None,
        )

        chosen = pin_q if (pin_q and pin_q.get("now_1x2")) else dk_q
        if chosen and chosen.get("now_1x2"):
            ext_src = "Pinnacle+DK" if (pin_q and dk_q and dk_q.get("now_1x2")) else chosen["source"]
            ext_open = chosen.get("open_1x2") or b0.get("ext_open_1x2")
            ext_now = chosen["now_1x2"]
            probs = [round(p * 100.0, 2) for p in devig_power(ext_now)]
            ah = (pin_q or {}).get("ah") or b0.get("ah")
            ou = (pin_q or {}).get("ou") or b0.get("ou")
        else:
            ext_src = f"{b0.get('ext_source', 'Baseline')}(缓存)"
            ext_open = b0.get("ext_open_1x2")
            ext_now = b0.get("ext_now_1x2")
            probs = b0.get("ext_probs_pct") or [50.0, 25.0, 25.0]
            ah = b0.get("ah")
            ou = b0.get("ou")

        prob_idxs = m_cfg.get("ext_prob_indices") or m_cfg["pick_indices"]
        pick_prob = round(sum(probs[idx] for idx in prob_idxs), 2)
        snapshots[code] = {
            "jczq_spf": spf,
            "ext_source": ext_src,
            "ext_open_1x2": ext_open,
            "ext_now_1x2": ext_now,
            "ext_probs_pct": probs,
            "pick_prob_pct": pick_prob,
            "ah": ah,
            "ou": ou,
        }

    primary_pairs = [(m_cfg, snapshots[m_cfg["jczq_num"]]) for m_cfg in cfg["primary_legs"]]
    dutching = compute_optimal_dutching(primary_pairs, total_units=int(cfg["total_units"]))
    joint_prob = round(
        (primary_pairs[0][1]["pick_prob_pct"] / 100.0) * (primary_pairs[1][1]["pick_prob_pct"] / 100.0) * 100.0,
        2,
    )

    # Evaluate explicit action events: GRAB HIGH ODDS (🟢) / ABORT WARNING (🔴) / GOLDEN WINDOW (🟡)
    th = cfg["alert_thresholds"]
    alert_reasons: List[str] = []
    grab_reasons: List[str] = []
    abort_reasons: List[str] = []

    for m_cfg in cfg["primary_legs"]:
        code = m_cfg["jczq_num"]
        cur = snapshots[code]
        b0 = baseline_matches.get(code) or cur
        prev_a = last_alerted.get(code) or b0
        ext_now = cur.get("ext_now_1x2") or []
        ah = cur.get("ah")
        spf = cur["jczq_spf"]

        # 1. Explicit Abort / Red-Line Check (🔴)
        ab_rule = m_cfg.get("abort_rule") or {}
        if len(ext_now) == 3:
            if ab_rule.get("ext_home_min") and ext_now[0] >= float(ab_rule["ext_home_min"]):
                abort_reasons.append(
                    f"{code} ({m_cfg['home_cn']}) 外盘主胜反向暴涨至 {ext_now[0]:.2f} (触及刹车红线 >={ab_rule['ext_home_min']})"
                )
            if ab_rule.get("ext_home_max") and ext_now[0] <= float(ab_rule["ext_home_max"]):
                abort_reasons.append(
                    f"{code} ({m_cfg['home_cn']}) 外盘主胜反向回落至 {ext_now[0]:.2f} (触及受让刹车红线 <={ab_rule['ext_home_max']})"
                )
            if ab_rule.get("ext_away_max") and ext_now[2] <= float(ab_rule["ext_away_max"]):
                abort_reasons.append(
                    f"{code} ({m_cfg['away_cn']}) 外盘客胜下砸至 {ext_now[2]:.2f} (触及刹车红线 <={ab_rule['ext_away_max']})"
                )
        if ah and ab_rule.get("ah_line_weaker_than") is not None and ah[0] > float(ab_rule["ah_line_weaker_than"]):
            abort_reasons.append(
                f"{code} ({m_cfg['home_cn']}) Pinnacle 亚盘退盘至 {ah} (弱于底线 {ab_rule['ah_line_weaker_than']})"
            )

        # 2. Explicit Grab-High-Odds Check (🟢: External steamed past target while Sporttery hasn't cut yet!)
        gr_rule = m_cfg.get("grab_rule") or {}
        jc_uncut = True
        check_sp_idx = int(gr_rule.get("jczq_check_idx", 0))
        if gr_rule.get("jczq_min_still_uncut") and spf[check_sp_idx] < float(gr_rule["jczq_min_still_uncut"]):
            jc_uncut = False

        if jc_uncut:
            if len(ext_now) == 3 and gr_rule.get("ext_home_max") and ext_now[0] <= float(gr_rule["ext_home_max"]):
                grab_reasons.append(
                    f"🟢 {code} ({m_cfg['home_cn']}) 外盘主胜已率先砸破触发线至 {ext_now[0]:.2f} (<={gr_rule['ext_home_max']})，"
                    f"而体彩仍停在 {spf[check_sp_idx]:.2f} 尚未跟进砍水！"
                )
            if len(ext_now) == 3 and gr_rule.get("ext_home_min_for_away") and ext_now[0] >= float(gr_rule["ext_home_min_for_away"]):
                grab_reasons.append(
                    f"🟢 {code} ({m_cfg['away_cn']}不败) 外盘主队继续退水涨至 {ext_now[0]:.2f} (>={gr_rule['ext_home_min_for_away']})，"
                    f"而体彩受让仍停在 {spf[check_sp_idx]:.2f} 高水未砍！"
                )
            if ah and gr_rule.get("ah_line_max") is not None and ah[0] <= float(gr_rule["ah_line_max"]):
                grab_reasons.append(
                    f"🟢 {code} ({m_cfg['home_cn']}) Pinnacle 亚盘已升盘至 {ah}，体彩仍停在 {spf[0]:.2f} 未砍水！"
                )
            same_ah = gr_rule.get("ah_same_line_odds_max")
            if ah and same_ah and ah[0] <= float(same_ah[0]) and ah[1] <= float(same_ah[1]):
                grab_reasons.append(
                    f"🟢 {code} ({m_cfg['home_cn']}) Pinnacle 亚盘 {ah[0]} 水位已压低至超低水 {ah[1]:.2f} (<={same_ah[1]})，即将升盘/体彩即将砍水！"
                )

        # 3. General Probability / Handicap / SP Drift Check
        d_base = round(cur["pick_prob_pct"] - b0["pick_prob_pct"], 2)
        d_last = round(cur["pick_prob_pct"] - prev_a["pick_prob_pct"], 2)

        if abs(d_base) >= th["ext_prob_delta_from_baseline_pp"] and abs(d_last) >= th["ext_prob_delta_from_last_alert_pp"]:
            if d_base < 0:
                abort_reasons.append(
                    f"{code} ({m_cfg['home_cn']}) 外盘推荐真胜率较基线回落 {d_base:+.2f}pp (现 {cur['ext_now_1x2']} -> {cur['pick_prob_pct']:.2f}%)"
                )
            else:
                alert_reasons.append(
                    f"{code} ({m_cfg['home_cn']}) 外盘推荐真胜率较基线升温 {d_base:+.2f}pp (现 {cur['ext_now_1x2']} -> {cur['pick_prob_pct']:.2f}%)"
                )

        if cur.get("ah") and b0.get("ah") and cur["ah"][0] != b0["ah"][0] and cur["ah"][0] != (prev_a.get("ah") or [None])[0]:
            alert_reasons.append(
                f"{code} ({m_cfg['home_cn']}) Pinnacle 亚盘盘口线变动：基线 {b0['ah']} -> 最新 {cur['ah']}"
            )

        for idx in m_cfg["pick_indices"]:
            sp_diff = round(cur["jczq_spf"][idx] - b0["jczq_spf"][idx], 2)
            sp_last_diff = round(cur["jczq_spf"][idx] - prev_a["jczq_spf"][idx], 2)
            if abs(sp_diff) >= th["jczq_sp_change_abs"] and abs(sp_last_diff) >= 0.03:
                alert_reasons.append(
                    f"{code} 竞彩【{OUTCOME_NAMES[idx]}】SP 调整：{b0['jczq_spf'][idx]:.2f} -> {cur['jczq_spf'][idx]:.2f} ({sp_diff:+.2f})"
                )

    adverse_warning = bool(abort_reasons)
    grab_ready = bool(grab_reasons) and (not adverse_warning) and (not state.get("grab_signal_sent", False))
    in_golden_window = (
        (win_start_dt <= now_dt <= win_end_dt)
        and (not state.get("cutoff_summary_sent", False))
        and (not state.get("grab_signal_sent", False))
    )
    new_abort_to_send = adverse_warning and (abort_reasons != state.get("last_abort_reasons"))

    combined_reasons = abort_reasons + grab_reasons + alert_reasons

    if adverse_warning:
        verdict_note = (
            f"🔴【暂停别买！】检测到首推场次触及外盘反向退水/退盘红线（当前联合真胜率 {joint_prob:.1f}%），"
            f"请勿盲目出票，建议今晚放弃空仓或换腿备选008阿贾克斯！"
        )
    elif grab_reasons:
        verdict_note = (
            f"🟢【现在直接出手买！抢高水窗口】外盘已率先下砸破线而体彩尚未跟进砍水（联合真胜率 {joint_prob:.1f}%），"
            f"现在正是吃赔率时间差的最佳买点，直接按下方配注出票！"
        )
    elif in_golden_window:
        verdict_note = (
            f"🟡【现在可以买了！晚间黄金窗口】欧洲白天排雷完毕，两腿外盘支撑稳固（联合真胜率 {joint_prob:.1f}%），"
            f"无需死等21:50最后一刻，现在即可按下方配注从容出票！"
        )
    else:
        verdict_note = (
            f"首推两腿外盘支撑稳固（联合真胜率 {joint_prob:.1f}%），目前尚未触发提前抢水线，"
            f"继续替你紧盯；一旦触发抢高水或到今晚 20:00 黄金买点会第一时间发信通知你出手！"
        )

    should_send = False
    subject = ""
    banner = ""

    if args.mode == "test":
        should_send = True
        subject = f"✅ [云端盯盘已就绪] {cfg['watch_date']} 抢高水事件盯盘中（可放心关机）"
        banner = "云端抢高水事件盯盘已接管 · 触发买点立即通知"
    elif new_abort_to_send:
        should_send = True
        subject = f"🔴 [暂停别买·退盘警报] {cfg['watch_date']} 首推2串1外盘反向异动！"
        banner = "🔴 外盘反向退水/退盘刹车警报 · 请暂停出票"
        state["last_abort_reasons"] = abort_reasons
        state["last_alerted_matches"] = snapshots
    elif grab_ready:
        should_send = True
        subject = f"🟢 [现在出手买·抢高水!] {cfg['watch_date']} 外盘率先下砸体彩未砍，立即锁票"
        banner = "🟢 抢高水买点触发 · 外盘已破线而体彩尚未砍水"
        state["grab_signal_sent"] = True
        state["last_alerted_matches"] = snapshots
    elif in_golden_window:
        should_send = True
        subject = f"🟡 [现在可以买了·黄金窗口] {cfg['title']} 排雷完毕按此配注出票"
        banner = "🟡 晚间 20:00 黄金出手窗口 · 盘口稳固可从容打票"
        state["cutoff_summary_sent"] = True
        state["last_alerted_matches"] = snapshots
    elif alert_reasons:
        should_send = True
        subject = f"📈 [盘口异动播报] {cfg['watch_date']} 首推2串1赔率显著变化提醒"
        banner = "📈 首推场次实时赔率异动报告"
        state["last_alerted_matches"] = snapshots

    text_body, html_body = build_email_content(
        banner_title=banner or "日常静默巡检（盘口平稳未触发邮件）",
        cfg=cfg,
        now_str=now_str,
        jczq_src=jczq_src,
        snapshots=snapshots,
        baseline_matches=baseline_matches,
        dutching=dutching,
        alert_reasons=combined_reasons,
        verdict_note=verdict_note,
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
        print(f"\n[DRY RUN] Would send={should_send} | Subject={subject or '(No email needed - calm market)'}")
    else:
        print("\n[CALM MARKET] No threshold breached; skipping email to avoid inbox spam.")

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
