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


class StrictBuyPointTests(unittest.TestCase):
    def _eval(self, **overrides):
        base_kw = dict(
            m_cfg={"jczq_num": "周二005", "league": "英冠", "home_cn": "伯恩利", "away_cn": "林肯城", "rq": -1},
            p_now=[41.9, 28.7, 29.4],
            dh_step=-1.5, dd_step=0.1, da_step=1.4,
            dh_open=-2.5, dd_open=4.2, da_open=-1.7,
            spf=[2.03, 3.20, 3.00],
            open_spf=[2.03, 3.20, 3.00],
            rqspf=[4.15, 3.76, 1.58],
            ext_now=[2.33, 3.37, 3.29],
            h4={"clean_ga_avg": 1.6, "avg_shots_against": 15.0, "low_poss_bubble": False, "last_red_cards": []},
            a4={"clean_ga_avg": 1.65, "avg_shots_against": 13.0, "low_poss_bubble": False, "last_red_cards": []},
            home_record="2-11-10",
            away_record="5-7-11",
            fair_1x2=[44.0, 26.0, 30.0],
        )
        base_kw.update(overrides)
        return w._evaluate_strict_buy_point(**base_kw)

    def test_tue005_leaky_bottom_underdog_dead_cat_bounce_is_vetoed(self):
        res = self._eval()
        self.assertEqual(res["alert_tier"], "DOG_VETO_WARN")
        self.assertIsNone(res["result_pick"])
        self.assertIn("否决(-1)让负买点", res["extra_tier_desc"])

    def test_tue006_heavy_favorite_drop_vetoes_both_sides(self):
        res = self._eval(
            m_cfg={"jczq_num": "周二006", "league": "英冠", "home_cn": "米堡", "away_cn": "博尔顿", "rq": -1},
            p_now=[68.4, 17.7, 13.9],
            dh_step=-1.8, dd_step=0.4, da_step=1.4,
            dh_open=-2.8, dd_open=1.4, da_open=1.4,
            spf=[1.24, 5.10, 7.30], open_spf=[1.24, 5.10, 7.30],
            rqspf=[1.80, 3.71, 3.18], ext_now=[1.44, 5.29, 6.67],
            home_record="13-6-4", away_record="10-3-10",
        )
        self.assertEqual(res["alert_tier"], "FAV_DROP_NO_BET")
        self.assertIsNone(res["result_pick"])
        self.assertIn("正反皆不买", res["extra_tier_desc"])

    def test_tue009_injury_ravaged_underdog_below_60pct_is_vetoed(self):
        res = self._eval(
            m_cfg={"jczq_num": "周二009", "league": "英冠", "home_cn": "德比郡", "away_cn": "谢菲联", "rq": 1},
            p_now=[29.7, 28.8, 41.5],
            dh_step=1.3, dd_step=0.3, da_step=-1.6,
            dh_open=1.5, dd_open=0.8, da_open=-2.3,
            spf=[3.06, 3.06, 2.06], open_spf=[3.06, 3.06, 2.06],
            rqspf=[1.57, 3.70, 4.30], ext_now=[3.30, 3.38, 2.26],
            h_inj_cnt=6, home_record="5-6-12", away_record="11-5-7",
        )
        self.assertEqual(res["alert_tier"], "DOG_VETO_WARN")
        self.assertIsNone(res["result_pick"])

    def test_tue011_genuine_unshaved_favorite_steam_passes_golden_buy(self):
        res = self._eval(
            m_cfg={"jczq_num": "周二011", "league": "英冠", "home_cn": "米尔沃尔", "away_cn": "朴次茅斯", "rq": -1},
            p_now=[55.3, 25.8, 18.9],
            dh_step=2.4, dd_step=-0.5, da_step=-1.9,
            dh_open=5.6, dd_open=-1.3, da_open=-4.3,
            spf=[1.93, 3.04, 3.42], open_spf=[1.93, 3.04, 3.42],
            rqspf=[3.98, 3.55, 1.65], ext_now=[1.87, 3.62, 4.52],
            h4={"clean_ga_avg": 0.9, "avg_shots_against": 11.5, "low_poss_bubble": False, "last_red_cards": []},
            home_record="9-6-8", away_record="7-6-10",
        )
        self.assertEqual(res["alert_tier"], "GOLDEN_BUY")
        self.assertEqual(res["result_pick"], "HOME")

    def test_shaved_favorite_is_downgraded_to_warning_only(self):
        res = self._eval(
            m_cfg={"jczq_num": "周二014", "league": "英超", "home_cn": "埃弗顿", "away_cn": "曼城", "rq": 1},
            p_now=[15.0, 20.3, 64.7],
            dh_step=-1.0, dd_step=-0.5, da_step=1.5,
            dh_open=-2.0, dd_open=-0.5, da_open=2.5,
            spf=[4.85, 4.02, 1.37], open_spf=[4.50, 3.92, 1.51],
            rqspf=[2.18, 3.45, 2.56], ext_now=[5.30, 4.39, 1.63],
            a4={"clean_ga_avg": 1.0, "avg_shots_against": 9.6, "low_poss_bubble": False, "last_red_cards": []},
            home_record="5-6-6", away_record="11-3-3",
        )
        self.assertEqual(res["alert_tier"], "WARNING_ONLY")
        self.assertIsNone(res["result_pick"])

    def test_email_banner_never_labels_vetoed_batch_as_buy_point(self):
        m005 = {"jczq_num": "周二005", "league": "英冠", "home_cn": "伯恩利", "away_cn": "林肯城", "rq": -1}
        m006 = {"jczq_num": "周二006", "league": "英冠", "home_cn": "米堡", "away_cn": "博尔顿", "rq": -1}
        snaps = {
            "周二005": {"ext_source": "Pinnacle", "is_live_ext": True, "ext_probs_pct": [42.0, 28.6, 29.4], "jczq_spf": [2.03, 3.2, 3.0], "jczq_rqspf": [4.15, 3.76, 1.58]},
            "周二006": {"ext_source": "Pinnacle", "is_live_ext": True, "ext_probs_pct": [68.4, 17.7, 13.9], "jczq_spf": [1.24, 5.1, 7.3], "jczq_rqspf": [1.8, 3.71, 3.18]},
        }
        invs = [
            {"code": "周二005", "match_title": "周二005", "alert_tier": "DOG_VETO_WARN", "extra_tier_desc": "弱旅禁买", "move_dir_summary": "", "odds_path_line": "", "nature_verdict": "", "recent_form_line": "", "dual_book_line": "", "lineup_line": "", "news_items": [], "lag_note": ""},
            {"code": "周二006", "match_title": "周二006", "alert_tier": "FAV_DROP_NO_BET", "extra_tier_desc": "正反皆不买", "move_dir_summary": "", "odds_path_line": "", "nature_verdict": "", "recent_form_line": "", "dual_book_line": "", "lineup_line": "", "news_items": [], "lag_note": ""},
        ]
        txt, html = w.build_adjustment_email(STAMP, "体彩官网", [m005, m006], snaps, snaps, invs, {})
        self.assertIn("均未通过买点审核", txt)
        self.assertIn("不建议购买", html)
        self.assertNotIn("帮我拍板这场能不能买", html)

    def test_fav_continuation_drop_with_uncut_sporttery_sp_triggers_lag_sniper(self):
        # Case A: Medium Home Favorite (like Sat010 Nottingham Forest: Pin 1.93 -> 1.90 -> 1.86, AH -0.5 water 1.94->1.88, JCZQ frozen @1.80)
        p_open = [1.93, 3.45, 3.93]
        p_mid = [1.88, 3.52, 4.35]
        p_now = [1.85, 3.56, 4.55]
        first, _, _, books = frame({}, {}, {"open_1x2": p_open, "now_1x2": p_mid, "ah": [-0.5, 1.94, 1.90]}, None)
        b_state = dict(first, books=books)
        cur, prev, orig, books = frame(b_state, first, {"open_1x2": p_open, "now_1x2": p_now, "ah": [-0.5, 1.88, 1.98]}, None)
        cur.update(jczq_open_spf=[1.80, 3.20, 3.70], jczq_last_spf=[1.80, 3.20, 3.70], jczq_spf=[1.80, 3.20, 3.70])

        # Single step is <1.5pp so old generic detector misses it, but Fav-Continuation Lag Sniper catches it!
        self.assertIsNone(w.detect_external_adjustment(cur, prev, orig, {}))
        sig = w.detect_favorite_continuation_lag(cur, prev, orig, {}, last_meta={})
        self.assertIsNotNone(sig)
        self.assertEqual(sig["side_idx"], 0)
        self.assertGreaterEqual(sig["sp_cushion"], 0.08)
        self.assertIn("竞彩未改赔@1.80", sig["trigger_label"])

        # Confirm _evaluate_strict_buy_point marks it GOLDEN_BUY + is_lag_sniper=True
        res = self._eval(
            m_cfg={"jczq_num": "周六010", "league": "英超", "home_cn": "诺丁汉", "away_cn": "富勒姆", "rq": -1},
            p_now=cur["ext_probs_pct"],
            dh_step=sig["d_step_pp"], dd_step=-0.3, da_step=-sig["d_step_pp"] + 0.3,
            dh_open=sig["d_open_pp"], dd_open=-0.4, da_open=-sig["d_open_pp"] + 0.4,
            spf=[1.80, 3.20, 3.70], open_spf=[1.80, 3.20, 3.70],
            rqspf=[3.35, 3.35, 1.90], ext_now=p_now,
            h4={"clean_ga_avg": 1.1, "avg_shots_against": 12.5, "low_poss_bubble": False, "last_red_cards": []},
            home_record="7-5-6", away_record="4-7-7",
            lag_sniper_info=sig,
        )
        self.assertEqual(res["alert_tier"], "GOLDEN_BUY")
        self.assertTrue(res["is_lag_sniper"])
        self.assertEqual(res["result_pick"], "HOME")
        self.assertIn("顺势时间差窗口", res["lag_window_banner"])

        # Deduplication: once alerted at cur["ext_probs_pct"][0], same price does NOT re-trigger!
        dedup_meta = {"lag_sniper_prob_0": cur["ext_probs_pct"][0]}
        self.assertIsNone(w.detect_favorite_continuation_lag(cur, prev, orig, {}, last_meta=dedup_meta))

        # Once Sporttery slashes SP from 1.80 -> 1.71, lag window closes immediately!
        cur_cut = dict(cur, jczq_spf=[1.71, 3.30, 3.97], jczq_last_spf=[1.80, 3.20, 3.70])
        self.assertIsNone(w.detect_favorite_continuation_lag(cur_cut, prev, orig, {}, last_meta={}))

    def test_strong_sub_148_home_favorite_uncut_lag_unlocked_and_rebound_blocked(self):
        # Case B: Strong <1.48 Home Favorite (like Sat007 Brentford: Pin 1.60 -> 1.54, JCZQ uncut @1.46 before cutting to 1.41)
        p_open = [1.60, 4.32, 4.86]
        p_mid = [1.57, 4.40, 5.60]
        p_now = [1.53, 4.48, 6.25]
        first, _, _, books = frame({}, {}, {"open_1x2": p_open, "now_1x2": p_mid, "ah": [-1.0, 1.99, 1.85]}, None)
        cur, prev, orig, books = frame(dict(first, books=books), first, {"open_1x2": p_open, "now_1x2": p_now, "ah": [-1.0, 1.88, 2.02]}, None)
        cur.update(jczq_open_spf=[1.46, 4.00, 4.90], jczq_last_spf=[1.46, 4.00, 4.90], jczq_spf=[1.46, 4.00, 4.90])

        sig = w.detect_favorite_continuation_lag(cur, prev, orig, {}, last_meta={})
        self.assertIsNotNone(sig)
        res = self._eval(
            m_cfg={"jczq_num": "周六007", "league": "英超", "home_cn": "布伦特", "away_cn": "水晶宫", "rq": -1},
            p_now=cur["ext_probs_pct"],
            dh_step=sig["d_step_pp"], dd_step=-0.2, da_step=-sig["d_step_pp"] + 0.2,
            dh_open=sig["d_open_pp"], dd_open=-0.3, da_open=-sig["d_open_pp"] + 0.3,
            spf=[1.46, 4.00, 4.90], open_spf=[1.46, 4.00, 4.90],
            rqspf=[2.35, 3.50, 2.40], ext_now=p_now,
            h4={"clean_ga_avg": 0.9, "avg_shots_against": 13.0, "low_poss_bubble": False, "last_red_cards": []},
            home_record="9-5-4", away_record="3-5-10",
            lag_sniper_info=sig,
        )
        self.assertEqual(res["alert_tier"], "GOLDEN_BUY")
        self.assertTrue(res["is_lag_sniper"])
        self.assertEqual(res["result_pick"], "HOME")

        # Rebound / whipsaw check: if odds bounce back up (1.53 -> 1.58), MUST NOT trigger lag sniper!
        cur_bounce, prev_b, orig_b, _ = frame(dict(first, books=books), cur, {"open_1x2": p_open, "now_1x2": [1.58, 4.40, 5.50]}, None)
        cur_bounce.update(jczq_open_spf=[1.46, 4.00, 4.90], jczq_last_spf=[1.46, 4.00, 4.90], jczq_spf=[1.46, 4.00, 4.90])
        self.assertIsNone(w.detect_favorite_continuation_lag(cur_bounce, prev_b, orig_b, {}, last_meta={}))


if __name__ == "__main__":
    unittest.main()
