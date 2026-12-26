# -*- coding: utf-8 -*-
"""
Smart anti-drop dispatcher for GitHub Actions JCZQ Cloud Watcher.
Use the production slot log, not the creation time of unrelated/test workflows.
"""

from datetime import datetime
import subprocess
import requests

from watch_health import CST, in_hours, slot

REPO = "943054956l-tech/jczq-odds-watcher"
WORKFLOW_ID = "odds_watcher.yml"


def main() -> int:
    now_cst = datetime.now(CST)
    if not in_hours(now_cst):
        return 0

    p = subprocess.run(
        ["git", "credential", "fill"],
        input="protocol=https\nhost=github.com\n\n",
        text=True,
        capture_output=True,
        timeout=8,
    )
    creds = dict(line.split("=", 1) for line in p.stdout.splitlines() if "=" in line)
    tok = creds.get("password", "").strip()
    if not tok:
        return 1

    hdr = {"Authorization": f"Bearer {tok}", "Accept": "application/vnd.github+json"}
    r = requests.get(f"https://api.github.com/repos/{REPO}/contents/state/scan_health.json?ref=main",
                     headers={**hdr, "Accept": "application/vnd.github.raw+json"}, timeout=10)
    if r.status_code == 200:
        report = r.json()
        if report.get("date_cst") == now_cst.date().isoformat() and any(
            x["slot"] == slot(now_cst).strftime("%H:%M") and x["status"] in ("ok", "degraded", "empty")
            for x in report["scans"]
        ):
            return 0

    response = requests.post(
        f"https://api.github.com/repos/{REPO}/actions/workflows/{WORKFLOW_ID}/dispatches",
        headers=hdr,
        json={"ref": "main", "inputs": {"mode": "auto"}},
        timeout=10,
    )
    response.raise_for_status()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
