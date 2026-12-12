"""只用人造传输记录检验跑批外壳，不读取行情、不启动执行器。"""
from contextlib import redirect_stdout
from copy import deepcopy
from io import StringIO
import json
import os
from pathlib import Path
import runpy
from tempfile import TemporaryDirectory
import unittest

api = runpy.run_path(str(Path(__file__).with_name("batch.py")))


class Transport(unittest.TestCase):
    def test_freeze_cannot_be_an_arbitrary_later_ancestor(self):
        with self.assertRaisesRegex(ValueError, "独立冻结"):
            api["source_check"]("f" * 40)

    def test_integer_prices(self):
        self.assertEqual(api["price"]("-0.0251"), -251)
        for word in ("2.00001", "1.00000000000000000000000000001", "NaN", "bad"):
            with self.subTest(word=word), self.assertRaisesRegex(ValueError, "不能精确编码"):
                api["price"](word)

    def test_inclusion_policy_and_first_attaining_index(self):
        bars = {"a": [2, 8], "b": [1, 9], "c": [1, 9], "d": [3, 10]}
        out = {"merged": [[0, 2, 0, 1, 2, 9], [3, 3, 3, 3, 3, 10]],
               "fractals": [], "pens": [], "base": [], "inclusion": False}
        api["verify_base"](out, bars, "up")
        with self.assertRaisesRegex(ValueError, "合并 K"):
            api["verify_base"](out, bars, "down")
        out["merged"][0][3] = 2
        with self.assertRaisesRegex(ValueError, "合并 K"):
            api["verify_base"](out, bars, "up")
        out["merged"] = [[0, 2, 0, 2, 1, 3]]
        with self.assertRaisesRegex(ValueError, "合并 K"):
            api["verify_base"](out, {"a": [1, 1], "b": [2, 2], "c": [3, 3]}, "up")

    def test_price_and_confirmation_come_from_the_reported_bars(self):
        bars = {"01": [30, 40], "02": [10, 20], "03": [20, 35]}
        out = {"merged": [[i, i, i, i, *b] for i, b in enumerate(bars.values())],
               "fractals": [[0, 0, 2, 1, 10, 40]], "pens": [], "base": [], "inclusion": False}
        api["verify_base"](out, bars, "up")
        for fake in ([], [[0, 0, 2, 1, 10, 35]], [[0, 0, 2, 1, 9, 40]]):
            with self.subTest(fake=fake), self.assertRaisesRegex(ValueError, "分型"):
                api["verify_base"]({**out, "fractals": fake}, bars, "up")
        for key, value in (("pens", [[1, 0, 1, 2, 10, 40]]), ("base", [[1, 0, 2, 12, 30, 10, 40]])):
            with self.subTest(key=key), self.assertRaises(ValueError):
                api["verify_base"]({**out, key: value}, bars, "up")

    def test_edge_is_exact_not_nearest_price(self):
        row = {"reader": "bottom_edge", "level": 3840}
        dates = {"a": [], "b": [], "c": []}
        for delta in (0, 4790):
            out = {"fractals": [[0, 0, 2, 1, 11, 38400000 + delta]]}
            item = api["contrast"](row, "c", dates, {}, out)["edges"][0]
            self.assertEqual((item["equal"], item["delta"]), (delta == 0, delta))

    def test_pivot_and_weekly_pen_keep_their_confirmation_dates(self):
        # 在极值日还没有右翼；以后读到该分型也不自动成为认证买点。
        read = api["contrast"]
        row = {"reader": "tower", "pivot_date": "b"}
        self.assertEqual(read(row, "b", dict.fromkeys("ab"), {}, {"fractals": []})["status"],
                         "right_wing_unavailable")
        later = read(row, "d", dict.fromkeys("abcd"), {}, {"fractals": [[0, 0, 2, 1, 3, 7]]})
        self.assertEqual(later, {"status": "no_signal_certificate", "bottom_right": ["c"]})
        # 横跨锚周而起点更早的上笔不算。起笔正在锚周的上笔保留终点和右翼两日。
        out = {"fractals": [], "pens": [[1, 2, 6, 7, 3, 9], [0, 6, 10, 11, 2, 9], [1, 10, 14, 15, 2, 8]]}
        for anchor in ("e", "k"):
            row = {"reader": "up_pens", "anchor": anchor, "count": 1}
            result = read(row, "p", dict.fromkeys("abcdefghijklmnop"), {}, out)
            self.assertEqual(result["up"], [["k", "o", "p"]])
            self.assertTrue(result["equal"])

    def test_month_condition_is_unknown_until_period_end(self):
        row = {"reader": "month_condition", "level": 2284, "upper": 2952,
               "last_closed": "07", "condition_end": "09"}
        values = {"07": [22400000, 29520000], "08": [22000000, 29520001]}

        def at(t):
            return api["contrast"](row, t, {k: v for k, v in values.items() if k <= t}, {}, {"fractals": []})

        self.assertIsNone(at("07")["sep_broke"])
        self.assertFalse(at("07")["high_above_upper"])
        self.assertTrue(at("08")["high_above_upper"])
        for delta in (0, -1):
            values.update({"09": [22840000 + delta, 26000000], "10": [19000000, 25000000]})
            self.assertIs(at("10")["sep_broke"], delta < 0)

    def test_pen_right_wing_and_segment_hull(self):
        prices = [2, 1, 3, 6, 7, 8, 7, 6, 5, 4, 5, 7, 8, 9, 8]
        bars = {i: [p, p] for i, p in enumerate(prices)}
        out = {"inclusion": False, "merged": [[i, i, i, i, p, p] for i, p in enumerate(prices)],
               "fractals": [[0, 0, 2, 1, 1, 3], [1, 4, 6, 5, 8, 7],
                            [0, 8, 10, 9, 4, 5], [1, 12, 14, 13, 9, 8]],
               "pens": [[1, 1, 5, 6, 1, 8], [0, 5, 9, 10, 4, 8], [1, 9, 13, 14, 4, 9]],
               "base": [[1, 1, 13, 1, 9, 1, 9]]}
        api["verify_base"](out, bars, "up")
        for field, col in (("pens", 3), ("base", 6)):
            fake = deepcopy(out)
            fake[field][0][col] += 1
            with self.subTest(field=field), self.assertRaises(ValueError):
                api["verify_base"](fake, bars, "up")

    def test_segment_order_and_direction(self):
        # 人造笔列只验段记录的必要条件，不要求划段器选取指定切点。
        def verify(peaks, spans):
            prices = [4 * peaks[0] + 1]
            for a, b in zip(peaks, peaks[1:]):
                prices.extend(4 * a + (b - a) * j for j in range(4))
            prices.extend([4 * peaks[-1], 4 * peaks[-1] + (1 if len(peaks) % 2 else -1)])
            bars = {i: [p, p] for i, p in enumerate(prices)}
            merged = [[i, i, i, i, p, p] for i, p in enumerate(prices)]
            fractals = []
            for j, a in enumerate(peaks):
                t = 4 * j + 1
                edge = (min if j % 2 else max)(prices[t - 1], prices[t + 1])
                fractals.append([j % 2, t - 1, t + 1, t, 4 * a, edge])
            pens = [[1 - j % 2, 4*j + 1, 4*j + 5, 4*j + 6, 4*min(a, b), 4*max(a, b)]
                    for j, (a, b) in enumerate(zip(peaks, peaks[1:]))]
            base = [[up, 4*i + 1, 4*j + 1, 4*peaks[i], 4*peaks[j],
                     4*min(peaks[i:j+1]), 4*max(peaks[i:j+1])] for up, i, j in spans]
            api["verify_base"](dict(merged=merged, fractals=fractals, pens=pens, base=base,
                                    inclusion=False), bars, "up")

        zigzag = (1, 8, 4, 9, 3, 6, 2)
        verify(zigzag, [(1, 0, 3), (0, 3, 6)])
        verify((4, 8, 1, 4, 3, 5), [(1, 0, 5)])  # 首三笔只在 4 相交。
        for points, spans, error in (
            (zigzag, [(0, 0, 3)], "方向"),
            (zigzag, [(1, 0, 3), (1, 3, 6)], "方向"),
            (zigzag, [(1, 0, 3), (0, 0, 3)], "复用"),
            ((4, 8, 1, 3, 2, 5), [(1, 0, 5)], "首三笔"),
            ((4, 8, 1, 4), [(1, 0, 3)], "推进"),
        ):
            with self.subTest(error=error, spans=spans), self.assertRaisesRegex(ValueError, error):
                verify(points, spans)

    def test_pen_rule_checks_raw_and_merged_positions_separately(self):
        def verify(prices, stop, fractals, rule):
            bars = {i: [p, p] for i, p in enumerate(prices)}
            out = dict(merged=api["merged_rows"](list(bars.values()), "up"), fractals=fractals,
                       pens=[[1, 1, stop, stop + 1, 1, 4]], base=[], inclusion=False)
            api["verify_base"](out, bars, "up")
            api["verify_pairs"](out, rule)

        # 中间两根同价点棒合并。中心相隔 3 根，原始极值相隔 4 根，仅新笔允许。
        merged = [2, 1, 2, 2, 3, 4, 3], 5, [[0, 0, 3, 1, 1, 2], [1, 4, 6, 5, 4, 3]]
        verify(*merged, "newPenRule")
        with self.assertRaisesRegex(ValueError, "合并跨度"):
            verify(*merged, "oldPenRule")
        with self.assertRaisesRegex(ValueError, "原始间隔"):
            verify([2, 1, 2, 3, 4, 3], 4, [[0, 0, 2, 1, 1, 2], [1, 3, 5, 4, 4, 3]], "newPenRule")
        # 两端都是真分型，中心间却有 8，不能报告 1→4 的一笔。
        for rule in ("oldPenRule", "newPenRule"):
            with self.subTest(rule=rule), self.assertRaisesRegex(ValueError, "越出笔"):
                verify([2, 1, 8, 2, 3, 4, 3], 5, [[0, 0, 2, 1, 1, 8], [1, 1, 3, 2, 8, 1],
                                                 [0, 2, 4, 3, 2, 8], [1, 4, 6, 5, 4, 3]], rule)

    def test_partial_week_is_not_final_week(self):
        def bar(t, lo, hi):
            return {"时间": t, "低": str(lo), "高": str(hi)}

        grid = {"rows": [{"case": "fake", "variants": ["raw"], "support": "daily",
                          "prefixes": ["04", "05"], "partial": ["02", "03", "04"]}]}
        windows = {
            ("fake", "raw"): [bar("01", 0, 5), bar("05", 1, 20)],
            ("fake", "daily"): [bar("02", 2, 3), bar("03", 1, 3), bar("04", 2, 4), bar("05", 2, 20)]
        }
        early, full = api["prefixes"](grid, windows)
        self.assertEqual(early[3]["04"], [10000, 40000])
        self.assertNotIn("05", early[4])
        self.assertEqual(full[3]["05"], [10000, 200000])
        self.assertNotIn("04", full[3])

    def test_deduplication_is_not_first_seed_wins(self):
        # 只检三条人造命中行的会计关系；没有对这些段执行扫描器。
        record = {
            "segments": [[0, i, i + 1, 1, 0, 0, 1] for i in range(6)],
            "flags": [False, True, False, False], "violations": 0,
            "runs": [3, 4, 3, 0, 0, 0], "cores": [[i, 0, 1] for i in range(3)],
            "hits": [[0, 3, 4, 1, 2], [1, 5, 4, 1, 0], [2, 5, 4, 1, 1]],
            "events": [[4, 1, 0]], "seed": [1, 1, 1], "event": [1, 0, 0]
        }
        tally = api["verify_tally"](record)
        self.assertEqual((tally["seed"]["H"], tally["event"]["H"], tally["no_hit"]), (3, 1, 3))
        with self.assertRaisesRegex(ValueError, "优先级"):
            api["verify_tally"]({**record, "events": [[4, 1, 2]], "event": [0, 0, 1]})
        with self.assertRaisesRegex(ValueError, "唯一性"):
            api["verify_tally"]({**record, "hits": record["hits"] * 2})

    def test_zero_is_not_absent(self):
        self.assertIsNone(api["split_counts"]([0, 0, 0])["shares"])
        with self.assertRaisesRegex(ValueError, "实有层缺失"):
            api["verify_layers"]({"layers": [], "cuts": []}, {"reader": "tower"}, [], "rC")

    def test_tower_boundaries_and_prices(self):
        # 三个相交段，底层一核、上层一段，两个已建层均无可用回试。
        xs = [[1, 0, 1, 1, 8, 1, 8], [0, 1, 2, 8, 4, 4, 8], [1, 2, 3, 4, 9, 4, 9]]
        common = {"flags": [True] * 4, "violations": 0, "hits": [], "events": [],
                  "seed": [0, 0, 0], "event": [0, 0, 0]}
        low = dict(common, raw=[0, 1, 2, 3], marks=[0, 3], segments=xs,
                   cores=[[0, 4, 8]], runs=[3, 0, 0])
        high = dict(common, raw=[0, 3], marks=[0], segments=[[1, 0, 3, 1, 9, 1, 9]],
                    cores=[], runs=[0])
        row = {"id": "fake", "reader": "tower"}
        out = {"cuts": [[0, 3]], "layers": [low, high], "base": xs}
        # 尚无脱核段，rS 有刀而 rC 没有。两臂都没有事件，也要能定位到每段的原始闭跨度。
        dates = ["周一", "周三", "周四", "周五"]
        a, b = api["verify_layers"](out, row, dates, "rS")
        self.assertEqual(a["source_dates"], [["周一", "周三"], ["周三", "周四"], ["周四", "周五"]])
        self.assertEqual(b["source_dates"], [["周一", "周五"]])
        self.assertEqual(a["event_ids"], b["event_ids"])
        self.assertEqual(b["event_ids"], [])
        for d, field, value in ((1, "raw", [0, 2]), (0, "cores", [[0, 3, 8]]),
                                (1, "segments", [[1, 0, 3, 1, 9, 1, 10]])):
            changed = deepcopy(out)
            changed["layers"][d][field] = value
            with self.subTest(field=field), self.assertRaises(ValueError):
                api["verify_layers"](changed, row, range(4), "rS")
        truncated = {"base": xs, "layers": [{**low, "marks": [0]}], "cuts": []}
        c, = api["verify_layers"](truncated, row, dates, "rC")
        self.assertEqual(c["source_dates"], a["source_dates"])
        with self.assertRaisesRegex(ValueError, "rS"):
            api["verify_layers"](truncated, row, range(4), "rS")
        with self.assertRaisesRegex(ValueError, "rC"):
            api["verify_layers"](out, row, range(4), "rC")

    def test_carry_verifies_early_expansion_with_z_legs_only(self):
        # 两侧全包络在 4 相触。但需等后枢的同向段回到 3，才算外缘相交。
        # 末段只翻起向，不动任何区间、核、最大窗口或旧 T 档读数。
        for direction, marks, wrong in ((0, [0, 8], [0, 3]), (1, [0, 3], [0, 8])):
            bars = [(1, 0, 3), (0, 0, 4), (1, 1, 2), (1, 3, 6),
                    (0, 4, 7), (1, 4, 6), (0, 4, 7), (direction, 3, 5)]
            row = dict(segments=[[d, i, i+1, a, b, a, b] for i, (d, a, b) in enumerate(bars)],
                       runs=[3, 0, 0, 5, 4, 3, 0, 0],
                       cores=[[0, 1, 2], [3, 4, 6], [4, 4, 6], [5, 4, 5]],
                       hits=[[0, 3, 3, 1, 0]], marks=marks)
            api["verify_windows"](row)
            api["verify_carry"](row)
            for bad in (wrong, [0, 7], [0]):
                with self.subTest(marks=marks, bad=bad), self.assertRaisesRegex(ValueError, "rC"):
                    api["verify_carry"]({**row, "marks": bad})

    def test_carry_checks_every_seed_inside_the_block(self):
        # 两个最大窗口长 4 和 9。第二个窗口到最后一段才碰到前枢外缘。
        # 第 3 号起点若还能延伸十段，就不能把两枢合成一块。
        for high, marks, wrong in ((3, [0, 13], [0, 4, 13]), (5, [0, 4, 13], [0, 13])):
            bars = [(1, 0, 4), (0, 0, 2), (1, 1, 3), (0, 1, high)] + [(0, 5, 7)] * 8 + [(0, 4, 5)]
            middle = [[3, 5, 5]] if high == 5 else []
            row = dict(segments=[[d, i, i+1, a, b, a, b] for i, (d, a, b) in enumerate(bars)],
                       runs=[4, 3, 0, 10 if middle else 0, 9, 8, 7, 6, 5, 4, 3, 0, 0],
                       cores=[[0, 1, 2], [1, 1, 2]] + middle + [[i, 5, 7] for i in range(4, 10)] + [[10, 5, 5]],
                       hits=[[0, 4, 3, 1, 0], [1, 4, 3, 1, 1]], marks=marks)
            api["verify_windows"](row)
            api["verify_carry"](row)
            with self.assertRaisesRegex(ValueError, "rC"):
                api["verify_carry"]({**row, "marks": wrong})

    def test_tally_cannot_drop_a_first_hit_or_turn_touch_into_gap(self):
        xs = [[1, 0, 1, 2, 8, 2, 8], [0, 1, 2, 8, 4, 4, 8],
              [1, 2, 3, 4, 12, 4, 12], [0, 3, 4, 12, 9, 9, 12]]
        row = {"segments": xs, "cores": [[0, 4, 8]], "runs": [3, 0, 0, 0],
               "hits": [[0, 3, 2, 1, 1]]}
        api["verify_windows"](row)
        with self.assertRaisesRegex(ValueError, "首命中"):
            api["verify_windows"]({**row, "hits": []})
        xs[-1] = [0, 3, 4, 12, 8, 8, 12]
        with self.assertRaisesRegex(ValueError, "延伸"):
            api["verify_windows"](row)
        api["verify_windows"]({**row, "cores": [[0, 4, 8], [1, 8, 8]], "runs": [4, 3, 0, 0], "hits": []})

    def test_preserve_neighboring_entries(self):
        old = '- id: "B-41"\n  audit_status: "判例记录"\n\n- id: "B-42"\n'
        patch = "  regression_readings:\n    fm60b: {}\n"
        new = api["insert_readings"](old, patch)
        self.assertEqual(new.replace(patch, ""), old)
        with self.assertRaisesRegex(ValueError, "禁止覆盖"):
            api["insert_readings"](new, patch)


class SyntheticBatch(unittest.TestCase):
    """在空目录构造 55 个人造前缀，输出均无笔；组别与价格不取自正式网格。"""

    def setUp(self):
        root = TemporaryDirectory()
        self.addCleanup(root.cleanup)
        self.addCleanup(os.chdir, Path.cwd())
        os.chdir(root.name)
        self.work = Path("work")
        self.ledger = Path("formal_math/formalization.yaml")
        self.ledger.parent.mkdir()
        self.old = '- id: "B-41"\n  audit_status: "保留"\n\n- id: "B-42"\n'
        self.ledger.write_text(self.old, encoding="utf-8")
        params = {"init": ["up", "down"], "pen": ["oldPenRule", "newPenRule"], "rules": ["rC", "rS"]}
        dates = [f"t{i:02d}" for i in range(28)]
        data = [{"时间": t, "低": str(i), "高": str(i+1)} for i, t in enumerate(dates)]
        rows, windows = [], {}
        for name, cuts in (("D01", dates[:1]), ("D02", dates[1:2]),
                           ("D03", dates[:25]), ("D08", dates)):
            rows.append({"id": name, "case": "fake" + name, "variants": ["raw"], "prefixes": cuts,
                         "category": "market_only",
                         "reader": "tower" if name == "D08" else "no_indicator", "level": 1})
            windows["fake" + name, "raw"] = data
        self.args = (self.work, "audit", "freeze", {"version": "fake", "parameters": params, "rows": rows},
                     windows)
        with redirect_stdout(StringIO()):
            api["prepare"](*self.args)
        self.requests = self.work / "requests.jsonl"
        self.responses = self.work / "observations.jsonl"
        self.lines = []
        layer = {"marks": [0], "raw": [0], "segments": [], "cores": [], "runs": [], "flags": [True] * 4,
                 "hits": [], "events": [], "event": [0] * 3, "seed": [0] * 3, "violations": 0}
        for line in self.requests.read_text(encoding="utf-8").splitlines():
            req = json.loads(line)
            out = {"revision": "audit", "request": req, "inclusion": False if len(req) > 2 else None,
                   "merged": [[i, i, i, i, *b] for i, b in enumerate(req[1:])],
                   "fractals": [], "pens": [], "base": [], "cuts": [],
                   "layers": [layer] if req[0][4] else []}
            self.lines.append(api["jsonline"](out))

    def collect(self, lines):
        self.responses.write_text("".join(line + "\n" for line in lines), encoding="utf-8")
        with redirect_stdout(StringIO()):
            api["collect"](*self.args)

    def test_full_batch_inserts_only_under_b41(self):
        self.collect(self.lines)
        self.assertEqual(self.ledger.read_text(encoding="utf-8"), self.old)
        ledger = (self.work / "formalization.yaml").read_text(encoding="utf-8")
        self.assertIn('freeze: "git:commit:freeze"', ledger)
        self.assertIn('execution_head: "git:commit:audit"', ledger)
        self.assertIn('D01、D02', ledger)
        rows = [json.loads(s[10:]) for s in ledger.splitlines() if s.startswith("        - ")]
        self.assertEqual(len(rows), 220)
        self.assertEqual(sum("rC" in r and "rS" in r for r in rows), 112)
        self.assertIsNone(rows[-1]["rS"][0]["event"]["shares"])
        self.assertEqual(rows[-1]["rC"][0]["source_dates"], [])
        self.assertEqual(rows[-1]["rS"][0]["source_dates"], [])
        self.assertEqual(rows[-1]["absent_from"], {"rC": 1, "rS": 1})
        self.assertNotIn("absent_from", rows[0])

    def test_agreeing_arms_can_both_use_the_wrong_pen_rule(self):
        # 两臂均回显正确请求。只有新笔可以跨这对极值，给旧笔也填一笔不能蒙混过关。
        grid, windows = self.args[-2:]
        series = [{"时间": f"t{i}", "低": str(p), "高": str(p)}
                  for i, p in enumerate([2, 1, 2, 2, 3, 4, 3])]
        for i, row in enumerate(grid["rows"][:2]):
            windows[row["case"], "raw"] = series
            row["prefixes"] = [series[5 + i]["时间"]]
        reqs = [req for req, *_ in api["requests"](grid, windows)]
        self.requests.write_text("".join(api["jsonline"](r) + "\n" for r in reqs), encoding="utf-8")
        both = self.lines.copy()
        one = [[1, 1, 5, 6, 10000, 40000]]
        for i, req in enumerate(reqs[:16]):
            out = json.loads(self.lines[i])
            out.update(request=req, merged=api["merged_rows"](req[1:], "up"),
                       fractals=[[0, 0, 3, 1, 10000, 20000]], inclusion=False)
            if i >= 8:
                out["fractals"].append([1, 4, 6, 5, 40000, 30000])
                out["pens"] = one if req[0][2] else []
            self.lines[i] = api["jsonline"](out)
            both[i] = api["jsonline"]({**out, "pens": one if i >= 8 else []})
        self.collect(self.lines)
        with self.assertRaisesRegex(ValueError, "oldPenRule.*合并跨度"):
            self.collect(both)

    def test_shared_window_different_cut(self):
        grid, windows = self.args[-2:]
        windows["fakeD02", "raw"] = windows["fakeD02", "raw"][1:]
        with self.assertRaisesRegex(ValueError, "共同输入"):
            next(api["requests"](grid, windows))

    def test_reject_partial_repeated_swapped_and_unbound(self):
        def changed(key, value):
            row = json.loads(self.lines[0])
            row[key] = value
            return [api["jsonline"](row), *self.lines[1:]]

        request = json.loads(self.lines[0])["request"]
        request[0][0] = True  # Python 的 True == 1，但不是整数回执。
        for name, lines in (("空流", []), ("缺格", self.lines[:-1]),
                            ("重复", [self.lines[0], *self.lines]), ("额外", self.lines + self.lines[-1:]),
                            ("错误头", changed("revision", "older")), ("错表", self.lines[::-1]),
                            ("错误类型", changed("request", request)), ("无塔混入层", changed("layers", [{}])),
                            ("缺列", changed("pens", [[1, 2]])), ("缺计数", changed("merged", []))):
            with self.subTest(name=name), self.assertRaises(ValueError):
                self.collect(lines)
            self.assertFalse((self.work / "formalization.yaml").exists())
        self.requests.write_text("", encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "请求"):
            self.collect(self.lines)

    def test_wrong_manifest_and_driver(self):
        path = self.work / "input.json"
        original = path.read_text(encoding="utf-8")
        path.write_text(original.replace("audit", "older"), encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "批次版本"):
            self.collect(self.lines)
        path.write_text(original, encoding="utf-8")
        (self.work / "Driver.lean").write_text("stale", encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "驱动"):
            self.collect(self.lines)


if __name__ == "__main__":
    unittest.main()
