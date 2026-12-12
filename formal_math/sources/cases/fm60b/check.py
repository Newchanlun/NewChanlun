"""FM-60b 事前核对：锁定材料与取样范围，不调用 Lean 或任何结构读数器。"""
import csv
import io
import json
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
CONTRACT = HERE / "expect-contract"
# 独立冻结的发布树（对象类型见 README）和整份取样声明，含锚点、条件价、日期和文字。
ARCHIVE = "git:tree:e5fc56f9ab52853435a196d5ff8a6934dc738785".removeprefix("git:tree:")
GRID = "git:blob:986292cab583e50b1d7f6a70bc94cfdf39799374".removeprefix("git:blob:")
FM60A = "formal_math/sources/cases/fm60a"
MARKET = FM60A + "/market"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def git(*args):
    return subprocess.check_output(["git", *args])


def source(path):
    return git("show", "HEAD:" + path).decode("utf-8")


def records(text):
    return [json.loads(line) for line in text.splitlines()]


def verify_archive():
    names = git("ls-tree", "-r", "--name-only", ARCHIVE).decode().splitlines()
    files = {p.relative_to(CONTRACT).as_posix() for p in CONTRACT.rglob("*") if p.is_file()}
    require(len(names) == 11 and set(names) == files, "原合同应恰有 11 件")
    for name in names:
        file = CONTRACT / name
        require(not file.is_symlink() and file.read_bytes() == git("show", ARCHIVE + ":" + name),
                f"获审原件有变：{name}")
    subprocess.run([sys.executable, "-I", str(CONTRACT / "verify.py")], check=True)


def verify_inputs(grid):
    pins = json.loads((CONTRACT / "previous-inputs.json").read_text(encoding="utf-8"))
    paths = dict(pins["paths"])
    paths[FM60A] = grid["market_tree"]
    for path, oid in paths.items():
        spec = "HEAD:" + path
        kind = git("cat-file", "-t", spec).decode().strip()
        require("git:" + kind + ":" + git("rev-parse", spec).decode().strip() == oid,
                f"请复核来源或声明变化：{path}（不能沿用旧回归）")
    classes = records(source(FM60A + "/inventory/classification.jsonl"))
    market = records(source(MARKET + "/cases-digitized.jsonl"))
    categories = {d["case_id"]: d["category"] for d in classes if d["batch_a_status"] == "已数字化"}
    inputs = {d["case_id"]: d for d in market}
    rows = grid["rows"]
    frozen = records((CONTRACT / "expect.jsonl").read_text(encoding="utf-8"))
    ids = [(d["entry_id"], d["case_id"]) for d in frozen if d["layer"] == "data"]
    require(ids == [(r["id"], r["case"]) for r in rows], "D 表次序、案例或对应关系变动")
    require(len(rows) == len(market) == 12 and set(inputs) == set(categories) == {r["case"] for r in rows},
            "D 表、分类表、已入库行情不一致")
    require(grid["parameters"] == {
        "scale": 10000, "timezone": "Asia/Shanghai", "skip": "停牌",
        "base": "segmentBase", "init": ["up", "down"], "pen": ["oldPenRule", "newPenRule"],
        "tie": "preferEarlier", "seg": "main", "start": 0, "dir": "firstSegment",
        "rules": ["rC", "rS"], "open_tail": True
    }, "执行网格改变")
    return categories, inputs


def verify_clock(row, time):
    # D10 发文前最后完整月、D11 日线合成的未完周各只有一格当时可见。
    cuts = row["prefixes"]
    if row["id"] in {"D10", "D11"}:
        bound = row["last_closed" if row["id"] == "D10" else "as_of"]
        require(cuts[0] == bound and all(t >= time[:10] for t in cuts[1:]),
                f"{row['case']}：事后观察边界")
        cuts = cuts[:1]
    require(all(t < time[:10] or (t == time[:10] and time[11:] >= "15:00:00") for t in cuts),
            f"{row['case']}：使用未收盘 K 线")


def verify_grid():
    declared = (HERE / "data-grid.json").read_bytes()
    require(declared == git("cat-file", "blob", GRID), "取样声明有变：请另行复核并冻结")
    grid = json.loads(declared)
    require(grid["version"] == "fm60b-data-1", "未知数据合同")
    categories, inputs = verify_inputs(grid)
    blog = git("ls-tree", "-rz", "--name-only", "HEAD", "docs/chanlun/text/blog").decode().split("\0")
    blogs = {Path(p).name[:3]: p for p in blog if re.search(r"/[0-9]{3}-[^/]+[.]md$", p)}
    windows = {}
    total = structural = 0
    for row in grid["rows"]:
        cid = row["case"]
        item = inputs[cid]
        require(row["category"] == categories[cid], f"{cid}：分类有误")
        if "clock" in row:
            lesson, line, time = row["clock"]
            require(time in source(blogs[lesson]).splitlines()[line - 1], f"{cid}：原帖时间")
            verify_clock(row, time)
        variants = {"raw": item["window_file"], **{w["role"]: w["file"] for w in item["extra_windows"]}}
        names = row["variants"] + ([row["support"]] if "support" in row else [])
        require(list(variants) == names, f"{cid}：窗口变体有误")
        for variant, name in variants.items():
            raw = list(csv.DictReader(io.StringIO(source(MARKET + "/" + name))))
            key = next(iter(raw[0]))
            require(key.startswith("时间[Asia/Shanghai|"), f"{name}：时钟")
            dates = [r[key] for r in raw]
            require(sorted(set(dates)) == dates, f"{name}：索引顺序")
            require(all(r.get("状态", "正常") in {"正常", "停牌"} for r in raw), f"{name}：状态")
            valid = {r[key] for r in raw if r.get("状态") != grid["parameters"]["skip"]}
            windows[cid, variant] = raw
            if variant == row.get("support"):
                part = row["partial"]
                require([t for t in dates if part[0] <= t <= part[-1]] == part and set(part) <= valid,
                        f"{name}：未完周来源")
                continue
            cuts = row["prefixes"]
            require(cuts and sorted(set(cuts)) == cuts, f"{name}：观察点")
            if "partial" in row:
                require(cuts[0] == row["partial"][-1] and cuts[0] not in dates, "未完周须由日线聚合")
                cuts = cuts[1:]
            require(set(cuts) <= valid, f"{name}：观察点不存在或停牌：{set(cuts) - valid}")
            total += len(row["prefixes"])
            structural += len(row["prefixes"]) if row["reader"] == "tower" else 0
    require((len(windows), total, structural) == (19, 55, 28), "窗口或前缀数改变")
    return grid, windows


if __name__ == "__main__":
    verify_archive()
    verify_grid()
    print("FM-60b：当前 HEAD 来源一致；19 文件、55 个观察前缀（其中 28 个读塔），未运行回归。")
