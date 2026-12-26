"""Read-only check. No production secrets, no excerpts of mail or match data."""
from contextlib import redirect_stdout
from datetime import datetime
import io
import json
import sys
from unittest.mock import patch

import cloud_odds_watcher as watcher
import watch_health


def probe():
    if not watch_health.in_hours(datetime.now(watch_health.CST)):
        print("::notice title=JCZQ scan::Outside monitoring hours, offline checks only")
        return
    out = io.StringIO()
    with redirect_stdout(out), patch.object(sys, "argv", ["watch", "--mode", "auto", "--dry-run"]), \
            patch.object(watcher, "send_qq_email", side_effect=AssertionError("mail disabled")) as smtp:
        status = watcher.main()
        smtp.assert_not_called()
    report = json.loads(out.getvalue().strip().splitlines()[-1])
    label = "notice" if report["status"] in ("ok", "empty") else "warning"
    keys = ("time_cst", "status", "on_sale", "domestic_live", "external_live", "pinnacle",
            "draftkings", "eu500", "cached")
    print(f"::{label} title=JCZQ scan::" + ", ".join(f"{k}={report[k]}" for k in keys) + ", send=disabled")
    if status or report["status"] == "source_error":
        raise RuntimeError("Live fixture source unavailable")


if __name__ == "__main__":
    probe()
