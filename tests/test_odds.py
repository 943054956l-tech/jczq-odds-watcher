"""Regression coverage for legacy state, switching price feeds and delivery."""
import io
import json
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from datetime import datetime, timedelta
from pathlib import Path
from unittest.mock import Mock, patch

import cloud_odds_watcher as w
import watch_health as health


P = [2., 3.4, 3.8]
D = [2.45, 3.2, 2.6]
STAMP = "2026-12-26 16:00:00 CST"


def frame(base, prev, p=None, d=None, eu=None):
    return w._market_frame(base, prev, p, d, eu, 120, STAMP)


def response(data, age=0):
    result = Mock(status_code=200, headers={"Age": str(age)})
    result.json.return_value = data
    return result


class Prices(unittest.TestCase):
    def test_legacy_quotes_same_price_no_alert(self):
        old = dict(is_live_ext=True, ext_source="Pinnacle+DK", pin_now_1x2=P, dk_now_1x2=D,
                   ext_open_1x2=[2.1, 3.5, 3.8], ext_now_1x2=P, odds_timeline={"t6h": D})
        cur, last, base, books = frame(old, old, None, {"now_1x2": D})
        self.assertEqual(cur["ext_open_1x2"], D)
        self.assertEqual(last["ext_now_1x2"], D)
        self.assertIsNone(w.detect_external_adjustment(cur, last, base, {}))
        cur, last, base, books = frame({**old, "books": books}, old, {"now_1x2": P})
        self.assertEqual(cur["ext_open_1x2"], old["ext_open_1x2"])
        self.assertNotIn("t6h", cur["odds_timeline"])
        self.assertIsNone(w.detect_external_adjustment(cur, last, base, {}))

    def test_feed_gap_real_move_then_no_duplicate(self):
        first, _, _, books = frame({}, {}, {"now_1x2": P}, {"now_1x2": D})
        b = dict(first, books=books)
        switched, prev, orig, books = frame(b, first, eu=[1.7, 4., 4.7])
        self.assertIsNone(w.detect_external_adjustment(switched, prev, orig, {}))
        q = {"now_1x2": [1.7, 3.4, 3.8]}
        current, prev, orig, books = frame(dict(b, books=books), switched, q)
        self.assertIn("1X2", w.detect_external_adjustment(current, prev, orig, {}))
        w._remember_market(books, current)
        self.assertEqual(books[w.PIN]["first"], P)
        self.assertEqual(books[w.DK]["reference"], D)
        cur, prev, orig, _ = frame(dict(b, books=books), current, q)
        self.assertIsNone(w.detect_external_adjustment(cur, prev, orig, {}))

    def test_ah_and_ou_do_not_cross_feeds(self):
        p = dict(now_1x2=P, ah=[-0.25, 2, 2], ou=[2.25, 2, 2])
        d = dict(now_1x2=D, ah=[-1, 2, 2], ou=[3., 2, 2])
        first, _, _, books = frame({}, {}, p, d)
        cur, prev, orig, books = frame(dict(first, books=books), first, {"now_1x2": P}, d)
        self.assertIsNone(w.detect_external_adjustment(cur, prev, orig, {}))
        for field, value, label in (("ah", -1.25, "亚盘"), ("ou", 2.5, "大小球")):
            c, r, b, _ = frame(dict(first, books=books), first, {"now_1x2": P}, {**d, field: [value, 2, 2]})
            self.assertIn(label, w.detect_external_adjustment(c, r, b, {}))

    def test_milestones_need_real_observations(self):
        tl = w._update_odds_timeline({}, P, D, w._pct(D), 16, STAMP)
        self.assertEqual(tl["t15m_cst"], STAMP)
        self.assertFalse({"t6h", "t2h", "t60m"}.intersection(tl))
        self.assertEqual(w._update_odds_timeline(tl, P, P, w._pct(P), 10)["t15m"], D)

    def test_bad_quote_does_not_hide_valid_second_book(self):
        for bad in ([float("nan"), 3, 4], [1., 4, 6], [2, 3], None):
            c, *_ = frame({}, {}, {"now_1x2": bad}, {"now_1x2": D})
            self.assertEqual(c["book"], w.DK)

    def test_espn_uses_explicit_provider_keeps_fixture(self):
        sess = Mock()
        prices = {k: {"close": {"odds": "+200"}} for k in ("home", "away", "draw")}
        other = {"provider": {"name": "Other"}, "moneyline": prices}
        comp = {"competitors": [{"homeAway": s} for s in ("home", "away")], "odds": [other]}
        sess.get.return_value = response({"events": [{"id": "1", "competitions": [comp]}]})
        row = w._fetch_one_espn_board(sess, "eng.1", "20261225")[0]
        self.assertEqual(row["espn_event_id"], "1")
        self.assertIsNone(row["now_1x2"])
        comp["odds"].append({**other, "provider": {"name": "DraftKings"}})
        self.assertEqual(w._fetch_one_espn_board(sess, "eng.1", "20261225")[0]["now_1x2"], [3.] * 3)

    def test_official_empty_does_not_revive_stale_fixtures(self):
        for value in ({"matchInfoList": []}, {"vtoolsConfig": {"offLineSaleStatus": "0"}},
                      {"matchInfoList": [{"subMatchList": [{"isHide": "1", "matchNumStr": "001"}]}]}):
            sess = Mock()
            sess.get.return_value = response({"value": value})
            rows, source = w.discover_live_jczq_board(sess, {"all_slate_matches": [{"jczq_num": "001"}]})
            self.assertEqual(rows, [])
            self.assertIn("体彩官网", source)
            sess.get.assert_called_once()

    def test_unknown_handicap_and_closed_pool(self):
        sess = Mock()
        price = dict(h=2, d=3, a=4)
        m = {"matchNumStr": "001", "had": price, "hhad": price}
        sess.get.return_value = response({"value": {"matchInfoList": [{"subMatchList": [m]}]}})
        def row():
            return w.discover_live_jczq_board(sess, {})[0][0]
        self.assertEqual(row()["jczq_spf"], [2, 3, 4])
        self.assertIsNone(row()["rq"])
        self.assertIsNone(row()["jczq_rqspf"])
        m["hhad"] = dict(price, goalLine="+1")
        m["poolList"] = [{"poolCode": "HAD", "poolStatus": "Closed"}]
        self.assertIsNone(row()["jczq_spf"])
        self.assertEqual(row()["jczq_rqspf"], [2, 3, 4])

    def test_stale_http_cache_gives_fixture_only(self):
        sess = Mock()
        sess.get.return_value = response({"value": {"matchInfoList": []}}, age=601)
        state = {"baseline": {"matches": {"001": {"jczq_spf": P, "jczq_rqspf": D, "rq": 1}}}}
        rows, _ = w.discover_live_jczq_board(sess, {}, state)
        self.assertTrue(rows[0]["cached_fixture"])
        self.assertIsNone(rows[0]["jczq_spf"])
        self.assertIsNone(rows[0]["jczq_rqspf"])

    def test_xi_without_previous_eleven_retry(self):
        sess = Mock()
        players = [{"starter": True, "athlete": {"displayName": str(i)}} for i in range(11)]
        sess.get.return_value = response({"rosters": [{"team": {"id": t}, "roster": players} for t in ("1", "2")]})
        cur = dict(espn_slug="eng.1", espn_event_id="123", espn_home_id="1", espn_away_id="2")
        with patch.object(w, "_fetch_team_recent_4_stats", return_value={"last_starters": ["1"]}):
            self.assertEqual(w._probe_official_xi_rotation(sess, {}, cur), (False, None))


class MainTests(unittest.TestCase):
    def setUp(self):
        tmp = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.enterContext(patch.object(w, "STATE_PATH", tmp / "state.json"))
        self.enterContext(patch.object(w, "CONFIG_PATH", tmp / "config.json"))
        self.enterContext(patch.object(health, "HEALTH", tmp / "health.json"))
        self.enterContext(redirect_stdout(io.StringIO()))
        self.enterContext(patch.object(sys, "argv", ["watch"]))
        self.enterContext(patch("requests.Session.request", side_effect=AssertionError("network")))
        self.match = dict(jczq_num="001", league="Test", home_cn="主", away_cn="客", rq=1,
                          kickoff_cst=(datetime.now(w.CST)+timedelta(days=1)).strftime("%Y-%m-%d %H:%M"),
                          jczq_spf=D, jczq_rqspf=P)
        self.enterContext(patch.object(w, "discover_live_jczq_board", return_value=([self.match], "live")))
        self.pin = self.enterContext(patch.object(w, "fetch_steamwatch_league_quotes", return_value=[{"now_1x2": P}]))
        self.enterContext(patch.object(w, "fetch_espn_quotes", return_value=[]))
        self.enterContext(patch.object(w, "fetch_500_eu_fallback_quotes", return_value={}))
        self.enterContext(patch.object(w, "match_quote_to_fixture", return_value=True))
        self.mail = self.enterContext(patch.object(w, "send_qq_email"))

    def test_cst_suffix_cooldown_and_reused_number(self):
        w.main()
        state = json.loads(w.STATE_PATH.read_text(encoding="utf-8"))
        ts = state["baseline"]["ts_cst"]
        self.assertEqual(w.parse_cst(ts).tzinfo, w.CST)
        state["last_alert_meta"] = {"001": {"ts_cst": ts}}
        health.write_json(w.STATE_PATH, state)
        self.pin.return_value = [{"now_1x2": [1.89, 3.4, 3.8]}]
        with patch.object(w, "investigate_external_move_reason") as investigate:
            w.main()
            self.match["home_cn"] = "新主队"
            w.main()
            investigate.assert_not_called()
        latest = json.loads(w.STATE_PATH.read_text(encoding="utf-8"))
        self.assertEqual(latest["last_alert_meta"], {})
        self.assertEqual(latest["baseline"]["matches"]["001"]["home_cn"], "新主队")
        self.mail.assert_not_called()

    def test_read_only_preview_no_prices(self):
        self.pin.return_value = []
        self.match.update(cached_fixture=True, rq=None)
        sys.argv.extend(["--mode", "test", "--dry-run"])
        self.assertEqual(w.main(), 0)
        self.mail.assert_not_called()
        self.assertFalse(health.HEALTH.exists())
        self.assertFalse(w.STATE_PATH.exists())

    def test_failure_does_not_consume_alert_then_one_retry(self):
        w.main()
        original = w.STATE_PATH.read_bytes()
        self.pin.return_value = [{"now_1x2": D}]
        inv = dict(code="001", alert_tier="GOLDEN_BUY", result_pick="HOME")
        with patch.object(w, "investigate_external_move_reason", return_value=inv), \
                patch.object(w, "build_adjustment_email", return_value=("text", "html")):
            self.mail.side_effect = RuntimeError("rejected")
            with self.assertRaises(RuntimeError):
                w.main()
            self.assertEqual(w.STATE_PATH.read_bytes(), original)
            self.mail.side_effect = None
            w.main()
            w.main()
        self.assertEqual(self.mail.call_count, 2)
        self.assertEqual(len(json.loads(w.STATE_PATH.read_bytes())["signal_reviews"]), 1)


if __name__ == "__main__":
    unittest.main()
