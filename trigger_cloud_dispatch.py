# -*- coding: utf-8 -*-
"""
Smart anti-drop dispatcher for GitHub Actions JCZQ Cloud Watcher.
Checks via GitHub API if `odds_watcher.yml` ran within the last 9 minutes;
if GitHub's internal `on: schedule` dropped a tick, immediately fires `workflow_dispatch` (HTTP 204).
"""

from datetime import datetime, timedelta, timezone
import subprocess
import requests

CST = timezone(timedelta(hours=8))
REPO = "943054956l-tech/jczq-odds-watcher"
WORKFLOW_ID = "457467784"


def main() -> int:
    now_cst = datetime.now(CST)
    if not (10 <= now_cst.hour <= 22):
        return 0
    if now_cst.hour == 22 and now_cst.minute > 5:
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
    r = requests.get(f"https://api.github.com/repos/{REPO}/actions/runs?per_page=3", headers=hdr, timeout=10)
    if r.status_code == 200:
        runs = r.json().get("workflow_runs") or []
        if runs:
            latest = runs[0]
            if latest.get("status") in ("queued", "in_progress"):
                return 0
            created = latest.get("created_at")
            if created:
                dt_utc = datetime.strptime(created, "%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=timezone.utc)
                age_sec = (datetime.now(timezone.utc) - dt_utc).total_seconds()
                if age_sec < 540:  # Already ran < 9 minutes ago
                    return 0

    requests.post(
        f"https://api.github.com/repos/{REPO}/actions/workflows/{WORKFLOW_ID}/dispatches",
        headers=hdr,
        json={"ref": "main", "inputs": {"mode": "auto"}},
        timeout=10,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
