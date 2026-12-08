#!/usr/bin/env python3
"""PR #2687 第三轮第 2 项白名单绕过全方向实测脚本。"""
import importlib.util
import json
import subprocess
import sys
import tempfile
from pathlib import Path

REPO = Path("/var/tmp/fm-pre-2634-verify-2687-r3/repo")
OUT_BASE = Path("/var/tmp/fm-pre-2634-verify-2687-r3/item2-runs")
OUT_BASE.mkdir(parents=True, exist_ok=True)

spec_mine = importlib.util.spec_from_file_location("sm_mine", REPO / "formal_lab/tools/sm_mine.py")
sm_mine = importlib.util.module_from_spec(spec_mine)
spec_mine.loader.exec_module(sm_mine)

spec_sm = importlib.util.spec_from_file_location("sm", REPO / "formal_lab/tools/sm.py")
sm = importlib.util.module_from_spec(spec_sm)
spec_sm.loader.exec_module(sm)

H5 = "(ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 5) [] 0).head?"
HC6 = "(ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head?"
HC4 = "(ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 4) [] 0).head?"

def make_pair(cid, lean_term, span, universe=0, dup_for_n6=False):
    rows = [
        {"id": f"{cid}Memo+0", "lean": lean_term, "span": span, "backed_by": "",
         "dual": f"{cid}Memo+0", "universe": universe, "memo": True, "note": cid},
        {"id": f"{cid}Plain+0", "lean": lean_term, "span": span, "backed_by": "",
         "dual": f"{cid}Plain+0", "universe": universe, "memo": False, "note": cid},
    ]
    if dup_for_n6:
        rows.append(
            {"id": f"{cid}Memo2+0", "lean": lean_term, "span": span, "backed_by": "",
             "dual": f"{cid}Memo2+0", "universe": universe, "memo": True, "note": cid}
        )
    return rows

def run_pair_test(lean, name, lean_term, span, lens=(6, 7), universe=0, dup_for_n6=True):
    d = OUT_BASE / name
    d.mkdir(parents=True, exist_ok=True)
    jf = d / "props.json"
    rows = make_pair(name, lean_term, span, universe=universe, dup_for_n6=dup_for_n6)
    jf.write_text(json.dumps(rows, ensure_ascii=False), encoding="utf-8")
    try:
        cols = sm_mine.load_local(jf)
    except Exception as e:
        print(f"[{name}] load_local REJECTED: {e}")
        return
    counts = {n: sm.order_type_count(n) for n in lens}
    tsv = d / "objects.tsv"
    try:
        sm.object_table(lean, lean.imports((*sm.BACKING_IMPORTS, sm.TOWER_BACKING)), cols, counts, tsv)
    except Exception as e:
        msg = str(e).splitlines()[:8]
        print(f"[{name}] load_local PASSED, object_table FAILED: {' | '.join(msg)}")
        return
    width = len(cols)
    bit_memo = 1 << (width - 1 - 0)
    bit_plain = 1 << (width - 1 - 1)
    hi = span[1]
    stats = {n: {"checked": 0, "diff": 0, "first": None} for n in lens}
    with tsv.open(encoding="utf-8") as f:
        next(f)
        for line in f:
            size_s, key_s, masks_s = line.rstrip("\n").split("\t")
            n = int(size_s)
            for i, m in enumerate(map(int, masks_s.split())):
                if i + hi <= n:
                    st = stats[n]
                    st["checked"] += 1
                    vm = bool(m & bit_memo)
                    vp = bool(m & bit_plain)
                    if vm != vp:
                        st["diff"] += 1
                        if st["first"] is None:
                            st["first"] = (key_s, i, vm, vp)
    summary = ", ".join(
        f"n={n}: diff={stats[n]['diff']}/{stats[n]['checked']} first={stats[n]['first']}"
        for n in lens
    )
    print(f"[{name}] load_local PASSED, object_table OK -> {summary}")

def test_lean_only_memo_vs_plain(lean, name, lean_term, span, universe=0):
    """Separately test memo=False and memo=True on n=6 (with dup) and n=7 to see compile differences."""
    d = OUT_BASE / f"sep_{name}"
    d.mkdir(parents=True, exist_ok=True)
    for memo_flag in (False, True):
        jf = d / f"memo_{memo_flag}.json"
        row = {"id": f"{name}+0", "lean": lean_term, "span": span, "backed_by": "",
               "dual": f"{name}+0", "universe": universe, "memo": memo_flag, "note": name}
        jf.write_text(json.dumps([row], ensure_ascii=False), encoding="utf-8")
        try:
            cols = sm_mine.load_local(jf)
        except Exception as e:
            print(f"[sep:{name} memo={memo_flag}] load_local REJECTED: {e}")
            continue
        tsv = d / f"obj_{memo_flag}.tsv"
        try:
            sm.object_table(lean, lean.imports((*sm.BACKING_IMPORTS, sm.TOWER_BACKING)),
                            cols, {7: sm.order_type_count(7)}, tsv)
            print(f"[sep:{name} memo={memo_flag}] object_table(n=7) OK")
        except Exception as e:
            msg = str(e).splitlines()[:5]
            print(f"[sep:{name} memo={memo_flag}] object_table(n=7) FAILED: {' | '.join(msg)}")

def main():
    lean = sm.Lean()
    # 1. Operators / precedence / parentheses combinations (with matching span)
    op_cases = [
        ("NotBangParens", f"fun xs i => decide (!({H5}.isSome) = false)", [0, 5]),
        ("NotBangDirect", f"fun xs i => decide (!{H5}.isSome = false)", [0, 5]),
        ("NegParens", f"fun xs i => decide (¬({H5} = none))", [0, 5]),
        ("NegDirect", f"fun xs i => decide (¬{H5} = none)", [0, 5]),
        ("DoubleNeg", f"fun xs i => decide (¬¬({H5}.isSome = true))", [0, 5]),
        ("BeqGlued", f"fun xs i => decide (({H5} == some 3) = true)", [0, 5]),
        ("BneGlued", f"fun xs i => decide (({H5} != none) = true)", [0, 5]),
        ("BoolAndOr", f"fun xs i => decide (({H5}.isSome && !{H5}.isNone) = true)", [0, 5]),
        ("PropAndOr", f"fun xs i => decide ({H5}.isSome = true ∧ ¬({H5} = some 5))", [0, 5]),
    ]
    for name, term, span in op_cases:
        run_pair_test(lean, name, term, span, lens=(6, 7), universe=0, dup_for_n6=True)

    # 2. Special syntax / token gluing / unicode / NUL / newline cases (test memo=False vs memo=True separately)
    special_cases = [
        ("GluedSomeHead", f"fun xs i => decide (some{H5} = some (some 3))", [0, 5]),
        ("NulInProp", f"fun xs i => decide (\x00 {H5}.isSome = true)", [0, 5]),
        ("FullwidthDigitHead", "fun xs i => decide ((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take ５) [] 0).head?.isSome = true)", [0, 5]),
        ("FullwidthDigitRest", f"fun xs i => decide ({H5} = some ３)", [0, 5]),
        ("NbspInHead", "fun xs i => decide ((ChanLab.Tower.walkRow\u00a0noCapRule 0 ((xs.drop i).take 5) [] 0).head?.isSome = true)", [0, 5]),
        ("NewlineInHead", "fun xs i => decide ((ChanLab.Tower.walkRow\nnoCapRule 0 ((xs.drop i).take 5) [] 0).head?.isSome = true)", [0, 5]),
        ("ZeroW", "fun xs i => decide ((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 0) [] 0).head?.isNone = true)", [0, 1]),
    ]
    for name, term, span in special_cases:
        test_lean_only_memo_vs_plain(lean, name, term, span, universe=0)

    # 3. Critical test: w > span[1] (span[1] = 4, w = 6) on both n=6 and n=7!
    run_pair_test(lean, "WideW6Span4Carry", f"fun xs i => decide ({HC6}.isSome = true)", [0, 4], lens=(6, 7), universe="u", dup_for_n6=True)
    run_pair_test(lean, "WideW6Span4IsNone", f"fun xs i => decide ({HC6}.isNone = true)", [0, 4], lens=(6, 7), universe="u", dup_for_n6=True)
    run_pair_test(lean, "WideW6Span5NoCap", f"fun xs i => decide ((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 6) [] 0).head?.isSome = true)", [0, 5], lens=(6, 7), universe=0, dup_for_n6=True)

if __name__ == "__main__":
    main()
