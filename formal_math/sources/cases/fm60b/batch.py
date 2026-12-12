"""FM-60b 双规则批次。只准备输入、验收封存结果；不启动 Lean，不改台账。"""
import argparse
from collections import Counter
from decimal import Decimal, InvalidOperation
import itertools
import json
from pathlib import Path
import runpy
import subprocess

HERE = Path(__file__).resolve().parent
SOURCES = Path("formal_math/sources/cases/fm60b")
KERNEL = "formal_math/ChanTest/Fm60bKernelCases.lean"
EXEC = "formal_math/Chan/Exec/Machine.lean"
READER = "formal_math/ChanTest/Fm60bData.lean"
TALLY = "formal_math/Chan/Audit/Separation/Fm60bLegacyTally.lean"
FROZEN = ["README.md", "check.py", "data-grid.json", "expect-contract"]
FREEZE = "git:commit:518e20d975bc1bc741a6126a19b077d4a57700e3".removeprefix("git:commit:")
SCALE = 10000


def ensure(test, msg):
    if not test:
        raise ValueError(msg)


def git(*args):
    return subprocess.check_output(["git", *args]).decode().strip()


def jsonline(obj):
    return json.dumps(obj, ensure_ascii=False, separators=(",", ":"), allow_nan=False)


def source_check(freeze):
    """起跑点必须是已提交的独立声明。数据只消费它之后入库的内核、执行体和读数器。"""
    ensure(freeze == FREEZE, "期望版本须为 #2803 的独立冻结提交")
    head = git("rev-parse", "HEAD")
    git("merge-base", "--is-ancestor", freeze, head)
    ensure(not git("ls-tree", freeze, "--", KERNEL, TALLY, READER), "冻结提交已带判例或读数器")
    for file in (KERNEL, TALLY, EXEC, READER):
        git("cat-file", "-e", f"{head}:{file}")
    files = [str(SOURCES / name) for name in FROZEN]
    for file in files:
        git("cat-file", "-e", f"{freeze}:{file}")
    git("diff", "--quiet", freeze, head, "--", *files)
    git("diff", "--quiet", head, "--", *files, "formal_math/Chan", "formal_math/ChanTest",
        "formal_math/formalization.yaml")
    check = runpy.run_path(str(SOURCES / "check.py"))
    check["verify_archive"]()
    grid, windows = check["verify_grid"]()
    # 逐个 ID 落在本次对应定理的顶层合取项中；证明由 ChanTest 的内核检查承担。
    frozen = SOURCES / "expect-contract"
    parser = runpy.run_path(str(frozen / "leanparse.py"))
    kernel = git("show", f"{head}:{KERNEL}")
    groups = {}
    for e in check["records"]((frozen / "expect.jsonl").read_text(encoding="utf-8")):
        for r in e.get("readings", []):
            name = r["theorem"].split(".")[-1]
            prop = r.get("lean_prop") or (r["lean_expr"] + " = " + r["expected_lean"])
            groups.setdefault(name, []).append(parser["norm"](prop))
    ensure(len(groups) == 29, "内核定理数改变")
    for name, expected in groups.items():
        stmt = parser["theorem_statement"](kernel, name)
        ensure(Counter(expected) == Counter(parser["conjuncts"](stmt)), f"具名陈述不符：{name}")
    return head, grid, windows


def price(word):
    # 先保留完整十进制值；直接乘 Decimal 会按上下文精度先行舍入。
    try:
        value = Decimal(word)
    except InvalidOperation as exc:
        raise ValueError("价格不能精确编码") from exc
    ensure(value.is_finite(), "价格不能精确编码")
    n, d = value.as_integer_ratio()
    scaled, remainder = divmod(n * SCALE, d)
    ensure(remainder == 0, "价格不能精确编码")
    return scaled


def bars_for(records):
    key = next(iter(records[0]))
    data = {}
    for r in records:
        if r.get("状态") != "停牌":
            lo, hi = price(r["低"]), price(r["高"])
            ensure(lo <= hi, "K 线区间倒置")
            data[r[key]] = [lo, hi]
    return data


def prefixes(grid, windows):
    for row in grid["rows"]:
        cid = row["case"]
        support = bars_for(windows[cid, "daily"]) if row.get("support") == "daily" else {}
        for variant in row["variants"]:
            history = bars_for(windows[cid, variant])
            for cut in row["prefixes"]:
                bars = {t: b for t, b in history.items() if t <= cut}
                if row.get("partial") and cut == row["partial"][-1]:
                    week = [support[t] for t in row["partial"]]
                    bars[cut] = [min(b[0] for b in week), max(b[1] for b in week)]
                ensure(bars and list(bars)[-1] == cut, f"{cid} 末根不符")
                yield row, variant, cut, bars, {t: b for t, b in support.items() if t <= cut}


def requests(grid, windows):
    params = grid["parameters"]
    first, second = grid["rows"][:2]
    ensure((first["id"], second["id"]) == ("D01", "D02")
           and first["variants"] == second["variants"]
           and all(windows[first["case"], v] == windows[second["case"], v] for v in first["variants"]),
           "D01、D02 的共同输入已变")
    serial = 0
    for row, variant, cut, bars, support in prefixes(grid, windows):
        for initial, pen, arm in itertools.product(params["init"], params["pen"], params["rules"]):
            serial += 1
            header = [serial, int(initial == "up"), int(pen == "newPenRule"),
                      int(arm == "rS"), int(row["reader"] == "tower")]
            yield [header, *bars.values()], row, variant, cut, bars, support, initial, pen, arm
    ensure(serial == 440, "批次格数变化")


def prepare(work, head, freeze, grid, windows):
    work.mkdir(parents=True, exist_ok=False)
    adapter = (HERE / "Driver.lean.txt").read_text(encoding="utf-8")
    ensure(adapter.count("@REVISION@") == 1, "驱动版本标志有误")
    (work / "Driver.lean").write_text(adapter.replace("@REVISION@", head), encoding="utf-8")
    binding = {"head": head, "freeze": freeze, "version": grid["version"]}
    (work / "input.json").write_text(jsonline(binding) + "\n", encoding="utf-8")
    with (work / "requests.jsonl").open("x", encoding="utf-8") as f:
        for req, *_ in requests(grid, windows):
            print(jsonline(req), file=f)
    print(f"{work}：已准备 440 格，待用相同提交的模块执行。")


def integers(row):
    return isinstance(row, list) and all(type(n) is int for n in row)


def integer_table(rows, width=None):
    return isinstance(rows, list) and all(integers(row) and (width is None or len(row) == width)
                                          for row in rows)


def included(a, b, c, d):
    return (a <= c and d <= b) or (c <= a and b <= d)


def merged_rows(values, initial):
    """按实际方向逐根核对包含，价格相等时旧极值下标不能移到后一根。"""
    result = []
    up = initial == "up"
    for i, (a, b) in enumerate(values):
        if result:
            start, _, low_at, high_at, lo, hi = result[-1]
            if included(lo, hi, a, b):
                pick = max if up else min
                if pick(a, lo) != lo:
                    lo, low_at = a, i
                if pick(b, hi) != hi:
                    hi, high_at = b, i
                result[-1] = [start, i, low_at, high_at, lo, hi]
                continue
            up = hi < b
        result.append([i, i, i, i, a, b])
    return result


def check_fractals(merged, fractals):
    """边沿取三根包络的另一端；极值日期取中心根的真实来源。"""
    expected = []
    for a, b, c in zip(merged, merged[1:], merged[2:]):
        if b[4] > max(a[4], c[4]) and b[5] > max(a[5], c[5]):
            expected.append([1, a[0], c[1], b[3], b[5], min(a[4], c[4])])
        elif b[4] < min(a[4], c[4]) and b[5] < min(a[5], c[5]):
            expected.append([0, a[0], c[1], b[2], b[4], max(a[5], c[5])])
    ensure(expected == fractals, "分型、极值、右翼或边沿与合并 K 不符")


def verify_base(output, bars, initial):
    ensure(all(integer_table(output[k], 6) for k in ("merged", "fractals", "pens"))
           and integer_table(output["base"], 7), "底层整数表列数或类型错误")
    m = len(bars)
    values = list(bars.values())
    ensure(output["merged"] == merged_rows(values, initial), "合并 K 的方向、价位或来源坐标不符")
    check_fractals(output["merged"], output["fractals"])
    pivots = {t: (kind, p, right) for kind, _, right, t, p, _ in output["fractals"]}
    pens = output["pens"]
    ensure(all(x[2] == y[1] for x, y in zip(pens, pens[1:])), "相邻笔未共用极值位置")
    for up, start, stop, right, lo, hi in pens:
        ensure(up in (0, 1) and 0 <= start < stop < right < m and lo <= hi
               and start in pivots and stop in pivots, "笔端点或右翼越界")
        ensure(pivots[start][:2] == (1 - up, lo if up else hi)
               and pivots[stop] == (up, hi if up else lo, right), "笔价或确认位置与分型不符")
    starts = {p[1]: i for i, p in enumerate(pens)}
    stops = {p[2]: i for i, p in enumerate(pens)}
    cursor = 0
    expected_up = None
    for up, start, stop, entry, exit_, lo, hi in output["base"]:
        ensure(up in (0, 1) and start in starts and stop in stops, "基底段来源越界")
        # walkMain 可跳过不成段的原切片，不能强求连续，更不能复用已消费的笔。
        ensure(starts[start] >= cursor, "基底段逆序或复用笔")
        cursor = stops[stop] + 1
        block = pens[starts[start]:cursor]
        ensure(len(block) >= 3 and len(block) % 2 == 1
               and (entry, exit_) == (pivots[start][1], pivots[stop][1])
               and (lo, hi) == (min(p[4] for p in block), max(p[5] for p in block)),
               "基底段端价或包络与笔表不符")
        ensure(max(p[4] for p in block[:3]) <= min(p[5] for p in block[:3]), "基底首三笔无公共交")
        ensure(entry < exit_ if block[0][0] else exit_ < entry, "基底段未按原首笔推进")
        # parseSegments 以首个有效段定向，此后按输出次序交替。
        ensure(up == (block[0][0] if expected_up is None else expected_up), "基底段方向不符")
        expected_up = 1 - up
    expected = included(*values[-2], *values[-1]) if m >= 2 else None
    ensure(output["inclusion"] is expected, "末两根包含关系不符")


def verify_pairs(output, rule):
    """在 verify_base 已对齐端点与分型后，按请求核 ValidPenPair，不另选端点。"""
    merged = output["merged"]
    center = {t: i for i, bar in enumerate(merged) for t in bar[2:4]}
    span, interior = {"oldPenRule": (4, 0), "newPenRule": (3, 3)}[rule]
    for up, start, stop, _, lo, hi in output["pens"]:
        a, b = center[start], center[stop]
        ensure(b - a >= span, "合并跨度不足")
        ensure(stop - start - 1 >= interior, "原始间隔不足")
        bottom, top = (merged[a], merged[b]) if up else (merged[b], merged[a])
        ensure(bottom[4] < top[4] and bottom[5] < top[5], "顶底中心未严格推进")
        ensure(all(lo <= bar[4] and bar[5] <= hi for bar in merged[a:b+1]),
               "中心间合并 K 越出笔的价格区间")


def split_counts(counts):
    total = sum(counts)
    return {"H": total, "counts": counts,
            "shares": [[n, total] for n in counts] if total else None}


def verify_tally(layer):
    xs = layer["segments"]
    m = len(xs)
    runs = layer["runs"]
    ensure(len(runs) == m and layer["violations"] == 0, "主线检查失败")
    ensure(all(lo <= hi for _, lo, hi in layer["cores"]), "三段成核上下界倒置")
    ensure([n for n, _, _ in layer["cores"]] ==
           [n for n, run in enumerate(runs) if run >= 3], "成核位置不符")
    ensure(all(run == 0 or 3 <= run <= m - n for n, run in enumerate(runs)), "延伸长度错误")
    hits, merged = {}, {}
    for n, stop, k, side, code in layer["hits"]:
        ensure(0 <= n < m and n not in hits and stop == n + runs[n] and runs[n] >= 3,
               "种子身份、最大窗口或唯一性错误")
        ensure(stop - 1 <= k and k + 1 < m and side == 1 - xs[k + 1][0], "离开或回试身份错误")
        expected = 1 if k == n + 2 else 2 if k > stop else 0
        ensure(code == expected, "S1、S2、S3 归类有误")
        hits[n] = code
        key = (k, side)
        # 取类别优先级；不得取最早种子的类别。
        merged[key] = min(merged.get(key, code), code)
    ensure(layer["events"] == [[k, side, code] for (k, side), code in merged.items()],
           "事件去重或类别优先级有误")
    for key, codes in (("seed", hits.values()), ("event", merged.values())):
        counts = Counter(codes)
        ensure(layer[key] == [counts[i] for i in range(3)], f"{key} 三类计数不符")
    ensure(len(merged) <= len(hits) <= m, "He、Hs 或搜索分母有误")
    alt, strict, joined, zigzag = layer["flags"]
    pairs = list(zip(xs, xs[1:]))
    ensure(alt is all(a[0] != b[0] for a, b in pairs)
           and strict is all((s[3] < s[4] if s[0] else s[3] > s[4]) for s in xs)
           and joined is all(a[4] == b[3] for a, b in pairs)
           and zigzag is all(a[5 + a[0]] == b[6 - b[0]] for a, b in pairs),
           "形状标志与段表不符")
    if alt and zigzag:
        four = [n for n, run in enumerate(runs) if run == 3 and n + 3 < m]
        ensure([n for n, code in hits.items() if code == 1] == four and 2 not in hits.values(),
               "共端交替层的四段或非候选计数异常")
    return {"searched": m, "no_hit": m - len(hits), "flags": layer["flags"],
            "seed": split_counts(layer["seed"]), "event": split_counts(layer["event"]),
            "violations": layer["violations"]}


def verify_windows(layer):
    """只以回执段表对照三段核、最大延伸与旧 T 档首命中；不代替任一规则选块。"""
    xs = layer["segments"]
    cores, hits, runs = [], [], [0] * len(xs)
    for n in range(len(xs) - 2):
        triple = xs[n:n+3]
        lo, hi = max(s[5] for s in triple), min(s[6] for s in triple)
        if lo > hi:
            continue
        cores.append([n, lo, hi])
        stop = n + 3
        while stop < len(xs) and xs[stop][5] <= hi and lo <= xs[stop][6]:
            stop += 1
        runs[n] = stop - n
        for k in range(stop - 1, len(xs) - 1):
            leave, back = xs[k], xs[k+1]
            if (back[0] == 0 and hi < leave[6] and hi < back[5]) or (
                    back[0] == 1 and leave[5] < lo and back[6] < lo):
                hits.append([n, stop, k, 1 - back[0]])
                break
    ensure(layer["cores"] == cores and layer["runs"] == runs, "三段核或延伸与段表不符")
    ensure([h[:4] for h in layer["hits"]] == hits, "旧 T 档首命中缺失或错位")


def verify_carry(layer):
    """只验 rC 回执。由已对过的核、延伸及首命中，检查默认进位的占优块尾。"""
    xs, runs = layer["segments"], layer["runs"]
    cores = {i: (lo, hi) for i, lo, hi in layer["cores"]}
    # 扩展要求正式离开，其后一段必整段在核外，故前枢必用满最大窗口。
    # 只取 stop-1、stop 的首个形态且 k >= seed+3；不能拿四段形态或更晚命中替代。
    departures = {i: k for i, _, k, _, code in layer["hits"] if code == 0}

    def zone(first, end):
        # zZone 取成核首段的同向覆盖段；首段已含整个核。
        legs = [s for s in xs[first:end] if s[0] == xs[first][0]]
        return min(s[5] for s in legs), max(s[6] for s in legs)

    def preferred_end(seed, stop, start):
        if seed not in departures:
            return stop
        second = next((n for n in cores if n > departures[seed]), None)
        if second is None:
            return stop
        a, b = cores[seed]
        c, d = cores[second]
        if a <= d and c <= b:
            return stop
        lo, hi = zone(seed, stop)
        for end in range(second + 3, second + min(9, runs[second]) + 1):
            # blockExtWithin：块内任一连续延伸已超过九段，所有更长候选也失效。
            if any(runs[t] > 9 for t in range(start, end - 9)):
                break
            low, high = zone(second, end)
            if low <= hi and lo <= high:
                return end
        return stop

    marks = [0]
    for seed in cores:
        if seed < marks[-1]:
            continue
        stop = seed + runs[seed]
        if runs[seed] >= 9:  # 是否真升级影响分数，不影响默认档的封顶位置。
            marks.append(seed + 9)
        elif stop == len(xs):
            break
        else:
            marks.append(preferred_end(seed, stop, marks[-1]))
    ensure(layer["marks"] == marks, "rC 进位切点错表")


def verify_layers(output, row, dates, arm):
    layers, cuts = output["layers"], output["cuts"]
    ensure(isinstance(layers, list) and integer_table(cuts), "层表或切点格式不符")
    if row["reader"] != "tower":
        ensure(not layers and not cuts, "N 项不得混入塔读数")
        return []
    ensure(len(layers) == len(cuts) + 1, "实有层缺失或伪造顶层")
    base = output["base"]
    result = []
    for d, layer in enumerate(layers):
        raw, marks, xs = layer["raw"], layer["marks"], layer["segments"]
        ensure(all(integers(layer[k]) for k in ("marks", "raw", "runs", "seed", "event"))
               and integer_table(xs, 7) and integer_table(layer["cores"], 3)
               and integer_table(layer["hits"], 5) and integer_table(layer["events"], 3)
               and type(layer["violations"]) is int, "层坐标、价格和计数须为整数")
        ensure(raw == (cuts[d - 1] if d else list(range(len(base) + 1))), "底层边界错位")
        ensure(len(xs) + 1 == len(raw) and raw == sorted(set(raw)) and raw[0] == 0,
               "层段数与边界不符")
        ensure(marks and marks == sorted(set(marks)) and marks[0] == 0 and marks[-1] <= len(xs)
               and all(i + 3 <= j for i, j in zip(marks, marks[1:]))
               and (d == len(cuts) or len(marks) >= 2),
               "局部切点有误")
        ensure([raw[i] for i in marks] == (cuts[d] if d < len(cuts) else [0]), "坐标还原不符")
        ensure(d or xs == base, "首层未使用原始段表")
        for a, b, x in zip(raw, raw[1:], xs):
            group = base[a:b]
            ensure(x == [group[0][0], min(z[1] for z in group), max(z[2] for z in group),
                         group[0][3], group[-1][4], min(z[5] for z in group), max(z[6] for z in group)],
                   "粗段方向、来源、端价或包络不符")
        reading = verify_tally(layer)
        verify_windows(layer)
        if arm == "rS":
            # sameLevelRule 0：仅第 0 层连续三段成核即切，上方无块。
            expected = [0]
            while not d and expected[-1] < len(xs) and layer["runs"][expected[-1]]:
                expected.append(expected[-1] + 3)
            ensure(marks == expected, "rS 同级别切点错表")
        else:
            ensure(arm == "rC", "未知块规则")
            verify_carry(layer)
        spans = [[dates[s[1]], dates[s[2]]] for s in xs]
        reading.update(depth=d, raw=raw, marks=marks, source_dates=spans)
        reading["event_ids"] = [
            [k, side, cls, *spans[k], *spans[k+1]] for k, side, cls in layer["events"]]
        if "interval" in row:
            left, right = row["interval"]
            reading["cores_in_interval"] = [
                i for i, _, _ in layer["cores"]
                if all(left <= dates[s[1]] and dates[s[2]] <= right for s in xs[i:i+3])]
        if row["id"] == "D08":
            reading["cores_at_level"] = [
                i for i, low, high in layer["cores"] if low <= row["level"] * SCALE <= high]
        result.append(reading)
    return result


def contrast(row, cut, bars, support, output):
    dates = list(bars)
    idx = {d: i for i, d in enumerate(dates)}
    kind = row["reader"]
    if kind == "no_indicator":
        return {"status": "no_matching_indicator"}
    bottoms = [x for x in output["fractals"] if x[0] == 0]
    rightmost = [x for x in bottoms if x[2] == len(dates) - 1]
    if kind == "tower":
        if "pivot_date" in row:
            t = row["pivot_date"]
            if cut < t:
                return {"status": "before_pivot"}
            if cut == t:
                return {"status": "right_wing_unavailable"}
            return {"status": "no_signal_certificate",
                    "bottom_right": [dates[f[2]] for f in bottoms if f[3] == idx[t]]}
        if "interval" in row:
            return {"status": "no_certified_ledger", "interval_complete": cut >= row["interval"][1]}
        if row["id"] == "D07":
            down = [p for p in output["pens"] if p[0] == 0]
            if not down:
                return {"status": "no_down_pen"}
            _, a, b, confirmation, low, _ = down[-1]
            return {"status": "adjustment_identity_unresolved", "last_down": [dates[a], dates[b]],
                    "right": dates[confirmation], "low": low, "held": low >= row["level"] * SCALE}
        return {"status": "forming_not_completed"}
    if kind == "bottom_edge":
        target = row["level"] * SCALE
        return {"bottom": bool(rightmost),
                "edges": [{"extreme_at": dates[f[3]], "edge": f[5], "delta": f[5] - target,
                           "equal": f[5] == target} for f in rightmost]}
    if kind == "month_condition":
        end = row["condition_end"]
        broken = bars[end][0] < row["level"] * SCALE if cut >= end else None
        return {"at_post": cut == row["last_closed"], "sep_broke": broken,
                "high_above_upper": bars[cut][1] > row["upper"] * SCALE,
                "bottom_extremes": [dates[f[3]] for f in rightmost]}
    if kind == "week_inclusion":
        partial = cut == row["partial"][-1]
        bounds = row["bounds"]
        ans = {"partial": partial, "bottom_extremes": [dates[f[3]] for f in rightmost],
               "low_below_bound": bars[cut][0] < bounds[0] * SCALE,
               "high_above_bound": bars[cut][1] > bounds[1] * SCALE}
        if partial or cut == row["prefixes"][1]:
            ans["included"] = output["inclusion"]
        if not partial:
            ans["aug29_above"] = support[row["prefixes"][1]][1] > row["level"] * SCALE
        return ans
    ensure(kind == "up_pens", "读数器不在冻结清单内")
    up = [[dates[a], dates[b], dates[right]] for side, a, b, right, _, _ in output["pens"]
          if side == 1 and a >= idx[row["anchor"]]]
    return {"completed_weeks_only": True, "up": up, "count": len(up), "equal": len(up) == row["count"]}


def collect(work, head, freeze, grid, windows):
    binding = json.loads((work / "input.json").read_text(encoding="utf-8"))
    ensure(binding == {"head": head, "freeze": freeze, "version": grid["version"]}, "批次版本不符")
    adapter = (HERE / "Driver.lean.txt").read_text(encoding="utf-8").replace("@REVISION@", head)
    ensure((work / "Driver.lean").read_text(encoding="utf-8") == adapter, "驱动已变")
    rows = []
    base_keys = ("merged", "fractals", "pens", "base", "inclusion")
    previous = None
    with (
        (work / "observations.jsonl").open(encoding="utf-8") as stream,
        (work / "requests.jsonl").open(encoding="utf-8") as sent,
    ):
        for req, row, variant, cut, bars, support, initial, pen, arm in requests(grid, windows):
            expected = jsonline(req)
            ensure(sent.readline() == expected + "\n", f"原始请求缺失或已变：{req[0]}")
            line = stream.readline()
            ensure(line, f"缺少第 {req[0][0]} 格")
            out = json.loads(line)
            ensure(out["revision"] == head and jsonline(out["request"]) == expected,
                   f"输入与结果错位：{req[0]}")
            try:
                verify_base(out, bars, initial)
                verify_pairs(out, pen)
                levels = verify_layers(out, row, list(bars), arm)
            except (KeyError, TypeError, ValueError) as exc:
                raise ValueError(f"第 {req[0][0]} 格 {row['id']}/{variant}/{cut}/{initial}/{pen}/{arm}：{exc}") from exc
            base = [out[k] for k in base_keys]
            if arm == "rC":
                previous = base
                rows.append({"id": row["id"], "variant": variant, "through": cut, "init": initial,
                             "pen": pen, "n": len(bars), "merged": len(out["merged"]),
                             "fractals": len(out["fractals"]), "pens": len(out["pens"]),
                             "base": len(out["base"]),
                             "N": contrast(row, cut, bars, support, out)})
            else:
                ensure(previous == base, f"同一底层的两臂不同：{req[0]}")
                previous = None
            if levels:
                rows[-1][arm] = levels
                rows[-1].setdefault("absent_from", {})[arm] = len(levels)
        # 不容许重复、额外结果或尾部错误被忽略。
        ensure(not sent.read(), "批次末尾存在多余请求")
        ensure(not stream.read().strip(), "批次末尾存在多余输出")
    ensure(len(rows) == 220 and previous is None and
           sum("rC" in row and "rS" in row for row in rows) == 112, "未完成双臂对照")
    summary = {
        "scope": "FM-60a 已入库子集；不等同 B-41 的 12 处引文，不变更其审计结论。",
        "definition": "formal_math/sources/cases/fm60b/README.md",
        "freeze": "git:commit:" + freeze, "execution_head": "git:commit:" + head, "version": grid["version"],
        "parameters": grid["parameters"],
        "contexts": 440, "prefixes": 55, "tower_prefixes": 28,
        "cases": {r["id"]: [r["case"], r["reader"]] for r in grid["rows"]},
        "market_only": [r["id"] for r in grid["rows"] if r["category"] == "market_only"],
        "shared_windows": "D01、D02 的同变体输入相同，只是观察日不同，不算两段独立行情。",
        "N": "同输入 rC 和 rS 的合并 K、分型、笔、基底及末对包含逐项相同，只列一份。",
        "ordering": "counts / shares：正式、四段、非候选；flags：交替、严格价向、实际共端、包络共端。",
        "source_dates": "本层各段覆盖的原 K 线起止日（两端含），按本层段序，未命中也保留。不表示发布时间。",
        "event_ids": "依次是本层 k、方向（下 0 上 1）、类别（正式 0 四段 1 非候选 2）、离开及回试的来源起止日。",
        "scope_key": "id/variant/through/init/pen；层再分 rC 或 rS 及 depth。价格为原值 × 10000。",
        "missing": "absent_from 为各臂首个不存在的深度；shares 为 null 表示已建层分母为零。无塔行只读 N。",
        "kernel": "ChanTest.Fm60bKernelCases：已知值 100 项，N/rC/rS 各 51/27/22；E01 作者反事实为真，正式三卖为假。"
    }
    lines = ["  regression_readings:", "    fm60b:"]
    lines += [f"      {k}: {jsonline(v)}" for k, v in summary.items()]
    lines += ["      observations:", *["        - " + jsonline(r) for r in rows]]
    insertion = "\n".join(lines) + "\n"
    base_file = Path("formal_math/formalization.yaml")
    original = base_file.read_text(encoding="utf-8")
    updated = insert_readings(original, insertion)
    (work / "formalization.yaml").write_text(updated, encoding="utf-8")
    print(f"已核对 440 格，台账候选：{work / 'formalization.yaml'}；未修改仓内文件。")


def insert_readings(original, insertion):
    before, group = original.split('- id: "B-41"\n')
    section, after = group.split('- id: "B-42"\n')
    ensure("  regression_readings:" not in section, "B-41 已有回归分栏，禁止覆盖")
    updated = (before + '- id: "B-41"\n' + section.rstrip("\n") + "\n" + insertion
               + '\n- id: "B-42"\n' + after)
    ensure(updated.replace(insertion, "", 1) == original, "台账排版已变，拒绝改写旧内容")
    return updated


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["prepare", "collect"])
    parser.add_argument("--freeze", required=True, help="独立期望声明在主干的完整提交号")
    parser.add_argument("--work", required=True, type=Path, help="仓外本批目录（prepare 时须尚不存在）")
    args = parser.parse_args()
    work = args.work.resolve()
    root = Path(git("rev-parse", "--show-toplevel")).resolve()
    ensure(root == Path.cwd().resolve() and root not in (work, *work.parents), "从仓库根执行，批次保存在仓外")
    head, grid, windows = source_check(args.freeze)
    fn = prepare if args.mode == "prepare" else collect
    fn(work, head, args.freeze, grid, windows)


if __name__ == "__main__":
    main()
