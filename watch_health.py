"""北京时间分时巡检。日志只含计数和运行 ID，保留当天实测记录。"""
from datetime import datetime, timedelta, timezone
from pathlib import Path
import json
import os

CST = timezone(timedelta(hours=8))
STATE_DIR = Path(__file__).resolve().parent / "state"
HEALTH = STATE_DIR / "scan_health.json"


def in_hours(now):
    now = now.astimezone(CST)
    return 12 <= now.hour < (23 if now.weekday() >= 5 else 22)


def slot(now):
    return now.replace(minute=now.minute // 10 * 10, second=0, microsecond=0)


def write_json(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    tmp.replace(path)


def history(now):
    day = now.date().isoformat()
    if HEALTH.is_file():
        report = json.loads(HEALTH.read_text(encoding="utf-8"))
        if report.get("date_cst") == day:
            return report
    return {"date_cst": day, "scans": []}


def covered(now):
    mark = slot(now).strftime("%H:%M")
    return any(x["slot"] == mark and x["status"] in {"ok", "degraded", "empty"}
               for x in history(now)["scans"])


def record_scan(*, time_cst, status, source="", on_sale=None, domestic_live=0, external_live=0,
                pinnacle=0, draftkings=0, eu500=0, alerts=0, mail="silent", cached=0):
    now = datetime.fromisoformat(time_cst.removesuffix(" CST")).replace(tzinfo=CST)
    report = history(now)
    stamp = slot(now)
    rows = report["scans"]
    expected = (datetime.fromisoformat(report["date_cst"] + "T" + rows[-1]["slot"]).replace(tzinfo=CST)
                + timedelta(minutes=10) if rows else now.replace(hour=12, minute=0, second=0, microsecond=0))
    if not rows and not HEALTH.exists():
        # 首次部署之前没有分时日志，不能把未知时段写成漏扫。
        expected = stamp
        report["tracking_from"] = stamp.strftime("%H:%M")
    missing = []
    while expected < stamp:
        if in_hours(expected):
            missing.append(expected.strftime("%H:%M"))
        expected += timedelta(minutes=10)
    row = {"time_cst": now.strftime("%H:%M:%S"), "slot": stamp.strftime("%H:%M"),
           "delay_seconds": int((now - stamp).total_seconds()), "status": status,
           "source": source, "on_sale": on_sale, "domestic_live": domestic_live,
           "external_live": external_live, "pinnacle": pinnacle, "draftkings": draftkings,
           "eu500": eu500, "cached": cached, "alerts": alerts, "mail": mail,
           "run": os.getenv("GITHUB_RUN_ID", "local"), "event": os.getenv("GITHUB_EVENT_NAME", "local"),
           "attempt": os.getenv("GITHUB_RUN_ATTEMPT", "1")}
    if missing:
        row["missed"] = missing
        print(f"::warning title=JCZQ slots::发现 {len(missing)} 个没有巡检记录的时段")
    if status not in ("ok", "empty"):
        print(f"::warning title=JCZQ data::{status}, domestic={domestic_live}, external={external_live}")
    rows.append(row)
    report["last"] = row
    write_json(HEALTH, report)
    print("[JCZQ] " + json.dumps(row, ensure_ascii=False, separators=(",", ":")))
    return row
