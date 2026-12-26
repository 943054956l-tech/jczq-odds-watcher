"""只核验已经发出且方向明确的足球信号。仅记录单场赛果，不将提醒当成实际购买。"""
from datetime import datetime, timedelta
import re

import requests

from watch_health import CST


# 疑似加时、点球、取消、改期或身份不一致，全部留待核实。
PICKS = {"HOME": ("jczq_spf", 0), "DRAW": ("jczq_spf", 1), "AWAY": ("jczq_spf", 2),
         "HOME_OR_DRAW": ("jczq_rqspf", 0), "AWAY_OR_DRAW": ("jczq_rqspf", 2)}


def parse_stamp(raw):
    dt = datetime.fromisoformat(raw.removesuffix(" CST").replace("Z", "+00:00"))
    return dt.astimezone(CST) if dt.tzinfo else dt.replace(tzinfo=CST)


def remember_signals(state, investigations, snapshots, now_str):
    for inv in investigations:
        try:
            pick = inv.get("result_pick")
            if inv.get("alert_tier") != "GOLDEN_BUY" or pick not in PICKS:
                continue
            code = inv["code"]
            s = snapshots[code]
            field, i = PICKS[pick]
            if field == "jczq_rqspf" and s.get("rq") != (1 if i == 0 else -1):
                continue
            kick = parse_stamp(s["kickoff_cst"])
            if kick <= parse_stamp(now_str):
                continue
            event = {k: str(s.get("espn_" + k) or "") for k in ("slug", "event_id", "home_id", "away_id")}
            row = dict(sent=now_str, code=code, kickoff=kick.isoformat(), pick=pick, sp=s[field][i],
                       result="pending", **event)
            book = state.setdefault("signal_reviews", [])
            if not any(all(item.get(k) == row[k] for k in ("sent", "code", "kickoff", "pick")) for item in book):
                book.append(row)
        except (ValueError, TypeError, IndexError, AttributeError, KeyError):
            print("::warning::本条提醒缺少可核实的赛前数据，未自动计分")


def final_score(row, data):
    head = data["header"]
    if str(head["id"]) != row["event_id"] or len(head["competitions"]) != 1:
        return None
    game = head["competitions"][0]
    if str(game["id"]) != row["event_id"] or parse_stamp(game["date"]) != parse_stamp(row["kickoff"]):
        return None
    typ = game["status"]["type"]
    if typ.get("completed") is not True or typ.get("name") != "STATUS_FULL_TIME":
        return None
    sides = game["competitors"]
    if len(sides) != 2 or row["home_id"] == row["away_id"]:
        return None
    goals = []
    for side in ("home", "away"):
        c = next((x for x in sides if x.get("homeAway") == side), None)
        if not c or str(c["team"]["id"]) != row[side+"_id"] or not re.fullmatch(r"[0-9]{1,2}", str(c["score"])):
            return None
        goals.append(int(c["score"]))
    return tuple(goals)


def review_pending(state, now, get=requests.get):
    """每轮最多核两个不同场次，避免赛果请求挤占正常扫描。"""
    checked, dirty = {}, False
    for row in state.get("signal_reviews", ()):
        if row.get("result") != "pending" or row.get("pick") not in PICKS:
            continue
        try:
            kick, sent = parse_stamp(row["kickoff"]), parse_stamp(row["sent"])
            if not sent < kick or sent.date() >= now.date() or not timedelta(hours=2) <= now-kick < timedelta(days=8):
                continue
            event, slug = row["event_id"], row["slug"]
            if not all(re.fullmatch(r"[1-9]\d*", k) for k in (event, row["home_id"], row["away_id"])):
                continue
            if not re.fullmatch(r"[A-Za-z0-9_.-]+", slug):
                continue
            if row.get("last_check") and now-parse_stamp(row["last_check"]) < timedelta(hours=1):
                continue
            key = (event, slug)
            if key not in checked and len(checked) >= 2:
                continue
            row["last_check"] = now.isoformat(timespec="seconds")
            dirty = True
            if key not in checked:
                checked[key] = {}
                url = f"https://site.api.espn.com/apis/site/v2/sports/soccer/{slug}/summary"
                response = get(url, params={"event": event}, timeout=(2, 4), allow_redirects=False)
                if response.status_code == 200:
                    checked[key] = response.json()
            score = final_score(row, checked[key])
            if score is None:
                continue
            h, a = score
            won = {"HOME": h > a, "DRAW": h == a, "AWAY": h < a,
                   "HOME_OR_DRAW": h >= a, "AWAY_OR_DRAW": h <= a}[row["pick"]]
            row.update(score=f"{h}-{a}", result="hit" if won else "miss", source="ESPN FT")
        except (requests.RequestException, KeyError, TypeError, ValueError, AttributeError, IndexError):
            continue
    return dirty
