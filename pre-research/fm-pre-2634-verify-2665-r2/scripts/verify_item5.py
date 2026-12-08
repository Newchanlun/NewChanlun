#!/usr/bin/env python3
"""阻断项 5 独立验算脚本：不调用 sm_mine.py，直接读 objects.tsv 和 local.json 核对 always.json / classes.json / basis.jsonl。"""
import json
from pathlib import Path

REPO = Path("/var/tmp/fm-pre-2634-verify-2665-r2/repo")
OUT = Path("/var/tmp/fm-pre-2634-verify-2665-r2/mine-3-6")
MIN_SUPPORT = 20

local_cols = json.loads((REPO / "formal_lab/tools/smallmodel/local.json").read_text(encoding="utf-8"))
n_cols = len(local_cols)

lines = (OUT / "objects.tsv").read_text(encoding="utf-8").splitlines()
backed_flags = json.loads(lines[0])
assert len(backed_flags) == n_cols, f"backed_flags len {len(backed_flags)} != {n_cols}"

# 解析所有对象：(length, pos, bitmap_int)
lengths = set()
objects_by_len = {}
for line in lines[1:]:
    n_str, _key, masks_str = line.split("\t")
    n = int(n_str)
    lengths.add(n)
    masks = [int(x) for x in masks_str.split()]
    assert len(masks) == n
    objects_by_len.setdefault(n, []).append(masks)

lengths = sorted(lengths)
print(f"Loaded columns={n_cols}, lengths={lengths}")
print("Shapes per length:", {n: len(v) for n, v in sorted(objects_by_len.items())})

# 独立计算每个属性的适用数与真值数（按长度）
# 位图最高位（bit n_cols - 1 - c）对应词汇表第 c 列（README 说明：位图最高位对应词汇表第一列）
expected_always = {}
for c, col in enumerate(local_cols):
    bit = 1 << (n_cols - 1 - c)
    lo, hi = col["span"]
    assert lo >= 0
    app_by_len = {str(n): 0 for n in lengths}
    true_by_len = {str(n): 0 for n in lengths}
    for n, shapes in sorted(objects_by_len.items()):
        max_i = n - hi + 1
        if max_i <= 0:
            continue
        app = 0
        tr = 0
        for masks in shapes:
            for i in range(max_i):
                app += 1
                if masks[i] & bit:
                    tr += 1
        app_by_len[str(n)] = app
        true_by_len[str(n)] = tr
    total_app = sum(app_by_len.values())
    total_true = sum(true_by_len.values())
    if total_app == 0:
        continue
    if total_true == total_app:
        lit = col["id"]
        counts = app_by_len
    elif total_true == 0:
        lit = "!" + col["id"]
        counts = app_by_len
    else:
        continue
    sup = sum(counts.values())
    len_cov = sum(1 for v in counts.values() if v > 0)
    qual = (sup >= MIN_SUPPORT) and (len_cov >= 2)
    expected_always[lit] = {
        "literal": lit,
        "support": sup,
        "support_by_length": counts,
        "backed": bool(backed_flags[c]),
        "qualified": qual,
    }

actual_always_list = json.loads((OUT / "always.json").read_text(encoding="utf-8"))
actual_always = {r["literal"]: r for r in actual_always_list}

print(f"Independent constant literals count: {len(expected_always)}")
print(f"Actual always.json count: {len(actual_always_list)}")
for lit, info in expected_always.items():
    print(f"  {lit}: support={info['support']}, by_len={info['support_by_length']}, backed={info['backed']}, qualified={info['qualified']}")

assert len(actual_always_list) == len(actual_always), "always.json has duplicate literals"
assert set(expected_always) == set(actual_always), (
    f"Mismatch! missing={set(expected_always)-set(actual_always)}, extra={set(actual_always)-set(expected_always)}"
)
for lit, exp in expected_always.items():
    act = actual_always[lit]
    assert type(act.get("qualified")) is bool, f"qualified not bool for {lit}"
    assert act == exp, f"Field mismatch for {lit}: expected {exp}, got {act}"
print("CHECK 1 PASS: always.json matches independent constant literal computation 100%.")

# 检查 classes.json 与 basis.jsonl 中不出现任何常值文字（含正负）
const_both = set(expected_always) | {
    (lit[1:] if lit.startswith("!") else "!" + lit) for lit in expected_always
}

classes = json.loads((OUT / "classes.json").read_text(encoding="utf-8"))
class_lits = set()
for grp in classes["classes"]:
    class_lits.update(grp["members"])
for grp in classes["direction_alternation"]["classes"]:
    class_lits.update(grp["members"])
overlap_classes = const_both & class_lits
assert not overlap_classes, f"Constant literals leaked into classes.json: {overlap_classes}"
print(f"CHECK 2 PASS: 0 constant literals in classes.json (total class members={len(class_lits)}).")

basis = [json.loads(l) for l in (OUT / "basis.jsonl").read_text(encoding="utf-8").splitlines() if l.strip()]
basis_lits = set()
for r in basis:
    basis_lits.update(r["premises"])
    basis_lits.add(r["conclusion"])
overlap_basis = const_both & basis_lits
assert not overlap_basis, f"Constant literals leaked into basis.jsonl: {overlap_basis}"
print(f"CHECK 3 PASS: 0 constant literals in basis.jsonl (total basis rules={len(basis)}).")

# 独立验证 basis.jsonl 每条规则在全部适用对象上零反例
col_idx = {col["id"]: (c, col["span"][1]) for c, col in enumerate(local_cols)}


def eval_lit(mask, lit):
    neg = lit.startswith("!")
    cid = lit[1:] if neg else lit
    c, _ = col_idx[cid]
    val = bool(mask & (1 << (n_cols - 1 - c)))
    return (not val) if neg else val


def lit_hi(lit):
    cid = lit[1:] if lit.startswith("!") else lit
    return col_idx[cid][1]


cex_count = 0
for r in basis:
    lits = list(r["premises"]) + [r["conclusion"]]
    hi = max(lit_hi(l) for l in lits)
    rule_type = r["kind"]
    for n, shapes in sorted(objects_by_len.items()):
        max_i = n - hi + 1
        if max_i <= 0:
            continue
        for masks in shapes:
            for i in range(max_i):
                m = masks[i]
                prem_ok = all(eval_lit(m, p) for p in r["premises"])
                conc_ok = eval_lit(m, r["conclusion"])
                if rule_type == "implication":
                    if prem_ok and not conc_ok:
                        cex_count += 1
                        print(f"COUNTEREXAMPLE implication {r['id']} at len={n}, i={i}")
                elif rule_type == "equivalence":
                    if prem_ok != conc_ok:
                        cex_count += 1
                        print(f"COUNTEREXAMPLE equivalence {r['id']} at len={n}, i={i}")
                else:
                    raise ValueError(f"Unknown rule type: {rule_type}")

assert cex_count == 0, f"Found {cex_count} counterexamples in basis.jsonl!"
print(f"CHECK 4 PASS: All {len(basis)} basis rules have 0 counterexamples across all applicable objects.")
print("ITEM5_ALL_PASS=True")
