"""Offline regression tests for production scheduling and football result records."""
import io
import json
import tempfile
import unittest
from contextlib import redirect_stdout
from datetime import datetime, timedelta, timezone
from pathlib import Path
from unittest.mock import Mock, patch

import review_signals as review
import run_watch
import watch_health as health


class ScanTests(unittest.TestCase):
    def setUp(self):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.enterContext(redirect_stdout(io.StringIO()))
        self.enterContext(patch.object(health, "HEALTH", root / "scan_health.json"))
        self.state = root / "watch_state.json"
        self.enterContext(patch.object(run_watch.detector, "STATE_PATH", self.state))
        self.monitor = self.enterContext(patch.object(run_watch.detector, "main", return_value=0))
        self.review = self.enterContext(patch.object(run_watch, "review_pending", return_value=False))
        self.clock = self.enterContext(patch.object(run_watch, "datetime"))
        self.now = datetime(2026, 12, 25, 12, 0, 35, tzinfo=health.CST)
        self.clock.now.return_value = self.now

    def record(self, status, minutes=0):
        stamp = self.now + timedelta(minutes=minutes)
        return health.record_scan(time_cst=stamp.strftime("%Y-%m-%d %H:%M:%S CST"), status=status)

    def test_beijing_windows(self):
        for day, close in [(25, 22), (26, 23), (27, 23), (28, 22)]:
            for h, m, active in [(11, 59, False), (12, 0, True), (close-1, 59, True), (close, 0, False)]:
                dt = self.now.replace(day=day, hour=h, minute=m)
                self.assertEqual(health.in_hours(dt.astimezone(timezone.utc)), active, dt)
        self.clock.now.return_value = self.now.replace(hour=22)
        self.assertEqual(run_watch.run(), 0)
        self.monitor.assert_not_called()
        self.review.assert_not_called()
        self.assertFalse(health.HEALTH.exists())

    def test_completed_slots_skip_duplicates_and_reset_next_day(self):
        for i, status in enumerate(("ok", "degraded", "empty")):
            row = self.record(status, minutes=10*i)
            self.assertEqual(row["delay_seconds"], 35)
            self.clock.now.return_value = self.now + timedelta(minutes=10*i + 9)
            self.assertEqual(run_watch.run(), 0)
        self.monitor.assert_not_called()
        self.assertFalse(health.covered(self.now + timedelta(minutes=30)))
        self.assertFalse(health.covered(self.now + timedelta(days=1)))

    def test_missed_slots_after_tracking_starts(self):
        first = self.record("ok", 80)
        self.assertFalse(first.get("missed"))
        self.assertEqual(self.record("ok", 110)["missed"], ["13:30", "13:40"])
        tomorrow = self.record("ok", 24 * 60 + 20)
        self.assertEqual(tomorrow["missed"], ["12:00", "12:10"])
        self.assertEqual(health.history(self.now + timedelta(days=1))["scans"], [tomorrow])

    def test_failure_source_error_then_success_same_slot(self):
        self.monitor.side_effect = RuntimeError("simulated")
        with self.assertRaises(RuntimeError):
            run_watch.run()
        self.assertEqual(health.history(self.now)["last"]["status"], "failed")
        self.assertFalse(health.covered(self.now))

        def scan(status):
            self.record(status)
            return 0

        self.monitor.side_effect = lambda: scan("source_error")
        self.assertNotEqual(run_watch.run(), 0)
        self.assertFalse(health.covered(self.now))
        self.monitor.side_effect = lambda: scan("ok")
        self.assertEqual(run_watch.run(), 0)
        self.assertTrue(health.covered(self.now))

    def test_review_reads_post_scan_state_and_failure_is_isolated(self):
        def scan():
            health.write_json(self.state, {"new": 1})
            self.record("ok")
            return 0

        self.monitor.side_effect = scan
        self.review.side_effect = ValueError("bad score")
        self.assertEqual(run_watch.run(), 0)
        self.review.assert_called_once_with({"new": 1}, self.now)
        self.assertEqual(json.loads(self.state.read_text(encoding="utf-8")), {"new": 1})
        self.assertTrue(health.covered(self.now))


class ReviewTests(unittest.TestCase):
    def setUp(self):
        self.sent = "2026-12-25 16:05:00 CST"
        self.next_day = review.parse_stamp("2026-12-26 12:00:00 CST")
        self.snap = dict(kickoff_cst="2026-12-25 20:00:00 CST", espn_slug="eng.1",
                         espn_event_id=777, espn_home_id=22, espn_away_id=33,
                         jczq_spf=[1.9, 3.1, 3.9], jczq_rqspf=[1.2, 4.1, 5.1], rq=1)
        self.state = {}
        self.game = {
            "id": "777", "date": "2026-12-25T12:00Z",
            "status": {"type": {"completed": True, "name": "STATUS_FULL_TIME"}},
            "competitors": [
                {"homeAway": "away", "team": {"id": 33}, "score": "1"},
                {"homeAway": "home", "team": {"id": 22}, "score": "2"},
            ],
        }
        self.response = {"header": {"id": 777, "competitions": [self.game]}}
        self.get = Mock()
        self.get.return_value.status_code = 200
        self.get.return_value.json.return_value = self.response

    def remember(self, pick, tier="GOLDEN_BUY", sent=None):
        inv = {"code": "001", "alert_tier": tier, "result_pick": pick}
        review.remember_signals(self.state, [inv], {"001": self.snap}, sent or self.sent)

    def test_eligible_only_and_no_repeat(self):
        self.remember("HOME", "UNVERIFIED")
        self.remember("HOME", sent=self.snap["kickoff_cst"])
        self.remember("AWAY_OR_DRAW")  # WRONG sign for a +1 home handicap
        self.remember("UNKNOWN")
        self.remember("HOME_OR_DRAW")
        self.remember("HOME_OR_DRAW")
        rows = self.state["signal_reviews"]
        self.assertEqual(len(rows), 1)
        self.assertEqual((rows[0]["sp"], rows[0]["result"]), (1.2, "pending"))

    def test_next_day_verified_and_settled_once(self):
        self.remember("HOME")
        self.remember("DRAW")
        self.assertFalse(review.review_pending(self.state, review.parse_stamp("2026-12-25 23:00:00 CST"), self.get))
        self.get.assert_not_called()
        self.assertTrue(review.review_pending(self.state, self.next_day, self.get))
        rows = self.state["signal_reviews"]
        self.assertEqual([(x["score"], x["result"]) for x in rows], [("2-1", "hit"), ("2-1", "miss")])
        self.assertFalse(review.review_pending(self.state, self.next_day + timedelta(hours=1), self.get))
        self.get.assert_called_once()

    def test_only_confirmed_normal_time_for_same_fixture(self):
        self.remember("AWAY")
        row = self.state["signal_reviews"][0]
        for field, value in [("event_id", "123"), ("home_id", "33"), ("away_id", "44"),
                             ("kickoff", "2026-12-25T20:15:00+08:00")]:
            self.assertIsNone(review.final_score({**row, field: value}, self.response))
        for typ in ["STATUS_IN_PROGRESS", "STATUS_FINAL_AET", "STATUS_FINAL_PEN", "STATUS_CANCELED"]:
            self.game["status"]["type"]["name"] = typ
            self.assertIsNone(review.final_score(row, self.response))
        self.game["status"]["type"] = {"completed": False, "name": "STATUS_FULL_TIME"}
        self.assertIsNone(review.final_score(row, self.response))

    def test_network_failure_pending_and_limited_retries(self):
        self.remember("DRAW")
        self.get.return_value.status_code = 503
        self.assertTrue(review.review_pending(self.state, self.next_day, self.get))
        self.assertEqual(self.state["signal_reviews"][0]["result"], "pending")
        self.assertFalse(review.review_pending(self.state, self.next_day + timedelta(minutes=59), self.get))
        self.get.assert_called_once()
        self.get.return_value.status_code = 200
        self.game["competitors"][0]["score"] = "2"
        self.assertTrue(review.review_pending(self.state, self.next_day + timedelta(hours=1), self.get))
        self.assertEqual(self.state["signal_reviews"][0]["result"], "hit")


if __name__ == "__main__":
    unittest.main()
