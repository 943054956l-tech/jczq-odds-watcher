"""动作入口。正式任务读取最新主分支后再决定是否需要扫描。"""
from datetime import datetime
import json

import cloud_odds_watcher as detector
import watch_health as health
from review_signals import review_pending


def run():
    now = datetime.now(health.CST)
    if not health.in_hours(now):
        print("[JCZQ] 非巡检时段，不抓取、不发信。")
        return 0
    if health.covered(now):
        print("[JCZQ] 此十分钟时段已完成，跳过重复唤醒。")
        return 0
    try:
        result = detector.main()
    except Exception:
        health.record_scan(time_cst=now.strftime("%Y-%m-%d %H:%M:%S CST"),
                           status="failed", mail="unconfirmed")
        raise
    try:
        path = detector.STATE_PATH
        if path.is_file():
            state = json.loads(path.read_text(encoding="utf-8-sig"))
            if review_pending(state, now):
                health.write_json(path, state)
    except Exception as exc:
        print(f"::warning::赛果核对未完成 {type(exc).__name__}")
    if health.history(now).get("last", {}).get("status") == "source_error":
        return 1
    return result


if __name__ == "__main__":
    raise SystemExit(run())
