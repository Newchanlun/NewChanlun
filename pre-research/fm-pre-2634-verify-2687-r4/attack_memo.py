#!/usr/bin/env python3
"""PR #2687 第四轮验收：阻断项 2（等价性对抗测试）"""

import importlib.util
import json
from pathlib import Path
import sys
import tempfile

REPO = Path("/var/tmp/fm-pre-2634-verify-2687-r4/repo")
LAB = REPO / "formal_lab"

def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod

sm = load_module("sm", LAB / "tools" / "sm.py")
sm_mine = load_module("sm_mine", LAB / "tools" / "sm_mine.py")

H_NOCAP_5 = "(ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 5) [] 0).head?"
H_NOCAP_05 = "(ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 05) [] 0).head?"
H_NOCAP_0 = "(ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 0) [] 0).head?"
H_CARRY_4 = "(ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 4) [] 0).head?"
H_CARRY_6 = "(ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head?"
H_SAME0_6 = "(ChanLab.Tower.walkRow (sameLevelRule 0 (carryNineRule CarryNineParams.default)) 0 ((xs.drop i).take 6) [] 0).head?"
H_CONF_7 = "(ChanLab.Tower.confirmedRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7)).head?"

def base_row(cid, lean_str, span, *, memo=True, universe=0):
    return {
        "id": cid,
        "lean": lean_str,
        "span": span,
        "backed_by": "",
        "dual": cid,
        "universe": universe,
        "note": "r4 attack",
        "memo": memo,
    }

def try_load(tmp, rows):
    p = tmp / "case.json"
    p.write_text(json.dumps(rows, ensure_ascii=False), encoding="utf-8")
    try:
        cols = sm_mine.load_local(p)
        return True, cols
    except Exception as e:
        return False, f"{type(e).__name__}: {e}"

def main():
    lean = sm.Lean(LAB, REPO)
    modules = lean.imports((*sm.BACKING_IMPORTS, sm.TOWER_BACKING))
    results = {}

    with tempfile.TemporaryDirectory(prefix="r4-attack-") as td:
        tmp = Path(td)

        # === Part 1: 静态拦截与编译行为测试 ===
        static_cases = [
            ("P1_dep_arrow", base_row("A+0", f"fun xs i => decide ((i : Fin 2) → {H_NOCAP_5}.isSome = true)", [0, 6])),
            ("P1_letI_i", base_row("A+0", f"fun xs i => decide (letI i : Nat := i + 1; {H_NOCAP_5}.isSome = true)", [0, 6])),
            ("P1_letI_xs", base_row("A+0", f"fun xs i => decide (letI xs := xs.drop 1; {H_NOCAP_5}.isSome = true)", [0, 6])),
            ("P1_fun_shadow", base_row("A+0", f"fun xs i => decide ((fun i => {H_NOCAP_5}.isSome) (i + 1) = true)", [0, 6])),
            ("P1_unbalanced_paren", base_row("A+0", f"fun xs i => decide (({H_NOCAP_5}.isSome = true) ∧ (true)", [0, 6])),
            ("P1_glue_some_nospace", base_row("A+0", f"fun xs i => decide (some{H_NOCAP_5} = some none)", [0, 6])),
            ("P1_unicode_digit_w", base_row("A+0", "fun xs i => decide ((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take ٥) [] 0).head?.isSome = true)", [0, 6])),
            ("P1_walkRow_missing_past", base_row("A+0", "fun xs i => decide ((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 5)).head?.isSome = true)", [0, 6])),
            ("P1_confirmedRow_extra_past", base_row("A+0", "fun xs i => decide ((ChanLab.Tower.confirmedRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head?.isSome = true)", [0, 7])),
            ("P1_nbsp_ws", base_row("A+0", f"fun xs i => decide ({H_NOCAP_5}.isSome\u00a0=\u00a0true)", [0, 6])),
            ("P1_nul_literal", base_row("A+0", f"fun xs i => decide ({H_NOCAP_5}.isSome = true\x00)", [0, 6])),
            ("P2_w_gt_span", base_row("A+0", f"fun xs i => decide ({H_NOCAP_5}.isSome = true)", [0, 4])),
            ("P2_multi_second_gt_span", base_row("A+0", f"fun xs i => decide ({H_CARRY_4} = {H_CARRY_6})", [0, 5])),
            ("P2_w_15_gt_14", base_row("A+0", "fun xs i => decide ((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 15) [] 0).head?.isSome = true)", [0, 15])),
        ]

        static_report = {}
        for name, row in static_cases:
            ok, res = try_load(tmp, [row])
            entry = {"load_ok": ok}
            if not ok:
                entry["load_err"] = res
            else:
                # 若通过 load_local，则实跑 6 段（强制 cnt>=2 走 mask）和 7 段（走 io）测试是否能编过或取值有异
                row_memo = dict(row, id="M1+0", dual="M1+0", memo=True)
                row_memo2 = dict(row, id="M2+0", dual="M2+0", memo=True)
                row_plain = dict(row, id="P1+0", dual="P1+0", memo=False)
                for label, rlist, n_val in [("plain_n6", [row_plain], 6), ("memo_mask_n6", [row_memo, row_memo2], 6), ("memo_io_n7", [row_memo], 7)]:
                    p_json = tmp / f"{name}_{label}.json"
                    p_json.write_text(json.dumps(rlist, ensure_ascii=False), encoding="utf-8")
                    cols = sm_mine.load_local(p_json)
                    out_tsv = tmp / f"{name}_{label}.tsv"
                    try:
                        sm.object_table(lean, modules, cols, {n_val: sm.order_type_count(n_val)}, out_tsv)
                        entry[label] = "OK"
                    except Exception as e:
                        entry[label] = f"ERR: {str(e).splitlines()[0][:200]}"
            static_report[name] = entry
            print(f"[STATIC] {name}: {json.dumps(entry, ensure_ascii=False)}", flush=True)
        results["static"] = static_report

        # === Part 2: 综合语义等价对拍（全方向覆盖）===
        # 包含：
        # 1) 同一命题里多个塔首元（不同规则、walkRow/confirmedRow、不同窗口）
        # 2) 不同列共享同一塔首元文本但 span 不同（[0,5], [0,6], [0,7], [2,6]）
        # 3) 同表混入 memo=false 且 span=[0,4] < w=5 的列，核对不被共享变量误伤
        # 4) span[0] > 0（[1,6], [2,7]）
        # 5) 塔首元在 ¬、!、比较两侧（=、≠）、∧、∨、&&、||、some/none
        # 6) w = 0、前导零 take 05
        equiv_specs = [
            ("MultiDiffRules+0", f"fun xs i => decide (({H_CARRY_4} = {H_NOCAP_5}) ∧ ({H_SAME0_6} ≠ none))", [0, 6], True),
            ("MultiWithConf+0", f"fun xs i => decide (({H_CONF_7}.isSome = true) ∨ ({H_CARRY_6} = some 3))", [0, 7], True),
            ("ShareSpan5+0", f"fun xs i => decide ({H_NOCAP_5}.isSome = true)", [0, 5], True),
            ("ShareSpan7+0", f"fun xs i => decide ({H_NOCAP_5}.isSome = true)", [0, 7], True),
            ("ShareSpan2_6+0", f"fun xs i => decide ({H_NOCAP_5} = some 3)", [2, 6], True),
            ("PlainShorterSpan4+0", f"fun xs i => decide ({H_NOCAP_5}.isSome = true)", [0, 4], False),
            ("SpanLo1_6+0", f"fun xs i => decide ({H_CARRY_6}.isNone = true)", [1, 6], True),
            ("SpanLo2_7+0", f"fun xs i => decide ({H_CONF_7} ≠ none)", [2, 7], True),
            ("NegProp+0", f"fun xs i => decide (¬ ({H_NOCAP_5}.isSome = true))", [0, 6], True),
            ("BangBool+0", f"fun xs i => decide ((!{H_NOCAP_5}.isSome) = true)", [0, 6], True),
            ("BangBoolNoParen+0", f"fun xs i => decide (!{H_NOCAP_5}.isSome = true)", [0, 6], True),
            ("BoolAndOr+0", f"fun xs i => decide ((({H_CARRY_4}.isSome && !{H_NOCAP_5}.isNone) || {H_SAME0_6}.isSome) = true)", [0, 6], True),
            ("CmpBothSidesEq+0", f"fun xs i => decide ({H_CARRY_6} = {H_SAME0_6})", [0, 6], True),
            ("CmpBothSidesNe+0", f"fun xs i => decide ({H_NOCAP_5} ≠ {H_CARRY_6})", [0, 6], True),
            ("ZeroWindow+0", f"fun xs i => decide ({H_NOCAP_0}.isNone = true)", [0, 1], True),
            ("LeadingZeroW05+0", f"fun xs i => decide ({H_NOCAP_05} = {H_NOCAP_5})", [0, 5], True),
            ("SameExprTwice+0", f"fun xs i => decide (({H_CARRY_4} = some 3) ∨ ({H_CARRY_4} = some 4))", [0, 4], True),
        ]

        rows_memo = [base_row(cid, l, sp, memo=m) for cid, l, sp, m in equiv_specs]
        rows_plain = [base_row(cid, l, sp, memo=False) for cid, l, sp, _ in equiv_specs]

        p_memo = tmp / "equiv_memo.json"
        p_plain = tmp / "equiv_plain.json"
        p_memo.write_text(json.dumps(rows_memo, ensure_ascii=False), encoding="utf-8")
        p_plain.write_text(json.dumps(rows_plain, ensure_ascii=False), encoding="utf-8")

        cols_memo = sm_mine.load_local(p_memo)
        cols_plain = sm_mine.load_local(p_plain)

        # 检查 _local_mask_source 模式：n=6 时必须走 mask，n=7 时走 io
        _, mode_n6 = sm._local_mask_source(cols_memo, use_memo=False)
        _, mode_n7 = sm._local_mask_source(cols_memo, use_memo=True)
        _, mode_plain_n6 = sm._local_mask_source(cols_plain, use_memo=False)
        _, mode_plain_n7 = sm._local_mask_source(cols_plain, use_memo=True)
        print(f"[MODES] memo_n6={mode_n6} memo_n7={mode_n7} plain_n6={mode_plain_n6} plain_n7={mode_plain_n7}", flush=True)
        assert mode_n6 == "mask" and mode_n7 == "io" and mode_plain_n6 == "cells" and mode_plain_n7 == "cells"

        # 2A: len 6..6 (mask vs cells)
        t6_memo = tmp / "t6_memo.tsv"
        t6_plain = tmp / "t6_plain.tsv"
        sm.object_table(lean, modules, cols_memo, {6: sm.order_type_count(6)}, t6_memo)
        sm.object_table(lean, modules, cols_plain, {6: sm.order_type_count(6)}, t6_plain)
        eq_6 = t6_memo.read_bytes() == t6_plain.read_bytes()
        print(f"[EQUIV len 6..6 mask vs cells] exact_equal={eq_6} bytes={t6_memo.stat().st_size}", flush=True)
        results["equiv_n6_mask"] = eq_6

        # 2B: len 4..7 (同一进程 small 分片跨 n=4,5,6 共用缓存 + n=7 四分片 vs 全部 memo=false)
        counts_4_7 = {n: sm.order_type_count(n) for n in range(4, 8)}
        t47_memo = tmp / "t47_memo.tsv"
        t47_plain = tmp / "t47_plain.tsv"
        sm.object_table(lean, modules, cols_memo, counts_4_7, t47_memo)
        sm.object_table(lean, modules, cols_plain, counts_4_7, t47_plain)
        eq_47 = t47_memo.read_bytes() == t47_plain.read_bytes()
        print(f"[EQUIV len 4..7 io+shared_small+shards vs cells] exact_equal={eq_47} bytes={t47_memo.stat().st_size}", flush=True)
        results["equiv_n4_7_io"] = eq_47

        # 2C: 分片独立性：len 7..7 四分片 vs 单进程 writeLocalMaskRowsIO 7
        t7_sharded = tmp / "t7_sharded.tsv"
        sm.object_table(lean, modules, cols_memo, {7: sm.order_type_count(7)}, t7_sharded)
        eval_src, mode = sm._local_mask_source(cols_memo, use_memo=True)
        assert mode == "io"
        header = (
            sm.lean_start(modules)
            + "set_option linter.unusedTactic false\nset_option linter.unreachableTactic false\n"
        )
        single_src = (
            header + eval_src
            + "def main : IO Unit := do\n"
            + "  let localMask ← makeLocalMaskIO\n"
            + f"  writeLocalMaskRowsIO 7 {sm.order_type_count(7)} localMask\n"
        )
        t7_single = tmp / "t7_single.tsv"
        with t7_single.open("wb") as sink:
            lean.lean(single_src, execute=True, output=sink)
        # 去掉 t7_sharded 首行背书数组
        sharded_lines = t7_sharded.read_bytes().split(b"\n", 1)[1]
        single_bytes = t7_single.read_bytes()
        eq_shard = sharded_lines == single_bytes
        print(f"[SHARD INDEPENDENCE n=7 4-shards vs 1-proc IO] exact_equal={eq_shard} bytes={len(single_bytes)}", flush=True)
        results["shard_independence_n7"] = eq_shard

        # 2D: denseSliceCode 4-bit 边界与高位大价位单射检验（w = 14）
        dense_src = sm.lean_start(modules) + """
def main : IO Unit := do
  let k1 : Array Nat := #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]
  let k2 : Array Nat := #[100,110,120,130,140,150,160,170,180,190,200,210,220,230,240]
  let k3 : Array Nat := #[14,13,12,11,10,9,8,7,6,5,4,3,2,1,0]
  let k4 : Array Nat := #[0,1,2,3,4,5,6,7,8,9,10,11,12,14,13]
  let c1 := denseSliceCode k1 0 14
  let c2 := denseSliceCode k2 0 14
  let c3 := denseSliceCode k3 0 14
  let c4 := denseSliceCode k4 0 14
  IO.println s!"c1={c1} c2={c2} eq12={c1 == c2} ne13={c1 != c3} ne14={c1 != c4}"
"""
        dense_out = lean.lean(dense_src, execute=True).strip()
        print(f"[DENSE_SLICE_CODE w=14] {dense_out}", flush=True)
        results["dense_slice_w14"] = dense_out

        # 2D-extra: 同一进程内跨 n=6 与 n=7 共用同一个 makeLocalMaskIO 缓存实例，对比无缓存
        shared_67_src = (
            header + eval_src
            + "def main : IO Unit := do\n"
            + "  let localMask ← makeLocalMaskIO\n"
            + f"  writeLocalMaskRowsIO 6 {sm.order_type_count(6)} localMask\n"
            + f"  writeLocalMaskRowsIO 7 {sm.order_type_count(7)} localMask\n"
        )
        t67_shared = tmp / "t67_shared.tsv"
        with t67_shared.open("wb") as sink:
            lean.lean(shared_67_src, execute=True, output=sink)
        t67_plain = tmp / "t67_plain.tsv"
        sm.object_table(lean, modules, cols_plain, {6: sm.order_type_count(6), 7: sm.order_type_count(7)}, t67_plain)
        eq_67_same_proc = t67_shared.read_bytes() == t67_plain.read_bytes().split(b"\n", 1)[1]
        print(f"[SAME_PROC_CACHE n=6+7 vs plain] exact_equal={eq_67_same_proc}", flush=True)
        results["same_proc_cache_n6_n7"] = eq_67_same_proc

        # 2E: 直接求值对拍（核对 7 段对象直接表达式求值与对象表位图一致）
        eval_check_src = sm.lean_start(modules) + f"""
def main : IO Unit := do
  let key : List Nat := [0, 3, 1, 4, 2, 5, 3, 6]
  let some z := zigzag? key | throw (IO.userError "bad")
  let xs := z.toAltSeq.items
  let b0 := decide (({H_CARRY_4.replace('(xs.drop i)', '(xs.drop 0)')} = {H_NOCAP_5.replace('(xs.drop i)', '(xs.drop 0)')}) ∧ ({H_SAME0_6.replace('(xs.drop i)', '(xs.drop 0)')} ≠ none))
  let b1 := decide (({H_CARRY_4.replace('(xs.drop i)', '(xs.drop 1)')} = {H_NOCAP_5.replace('(xs.drop i)', '(xs.drop 1)')}) ∧ ({H_SAME0_6.replace('(xs.drop i)', '(xs.drop 1)')} ≠ none))
  IO.println s!"direct_eval_i0={{b0}} direct_eval_i1={{b1}}"
"""
        direct_out = lean.lean(eval_check_src, execute=True).strip()
        # 与 t47_memo 中 key=[0,3,1,4,2,5,3,6] 的列 0（最高位）核对
        col0_bit = 1 << (len(cols_memo) - 1)
        table_b0 = table_b1 = None
        for line in t47_memo.read_text(encoding="utf-8").splitlines()[1:]:
            sz, k, ms = line.split("\t")
            if sz == "7" and k == "[0,3,1,4,2,5,3,6]":
                vals = list(map(int, ms.split()))
                table_b0 = bool(vals[0] & col0_bit)
                table_b1 = bool(vals[1] & col0_bit)
                break
        print(f"[DIRECT_EVAL] {direct_out} table_i0={table_b0} table_i1={table_b1}", flush=True)
        results["direct_eval"] = f"{direct_out} table_i0={table_b0} table_i1={table_b1}"
        assert f"direct_eval_i0={str(table_b0).lower()} direct_eval_i1={str(table_b1).lower()}" == direct_out

    print("=== SUMMARY ===")
    print(json.dumps(results, ensure_ascii=False, indent=2))
    assert results["equiv_n6_mask"] is True
    assert results["equiv_n4_7_io"] is True
    assert results["shard_independence_n7"] is True
    assert results["same_proc_cache_n6_n7"] is True

if __name__ == "__main__":
    main()
