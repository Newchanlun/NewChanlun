#!/usr/bin/env python3
"""详细检查 sep:* 的真实 Lean 错误，并对比 NewlineInHead / ZeroW / some(H) / 更多语法组合。"""
import importlib.util
import json
import traceback
from pathlib import Path

REPO = Path("/var/tmp/fm-pre-2634-verify-2687-r3/repo")
OUT_BASE = Path("/var/tmp/fm-pre-2634-verify-2687-r3/item2-diag")
OUT_BASE.mkdir(parents=True, exist_ok=True)

spec_mine = importlib.util.spec_from_file_location("sm_mine", REPO / "formal_lab/tools/sm_mine.py")
sm_mine = importlib.util.module_from_spec(spec_mine)
spec_mine.loader.exec_module(sm_mine)

spec_sm = importlib.util.spec_from_file_location("sm", REPO / "formal_lab/tools/sm.py")
sm = importlib.util.module_from_spec(spec_sm)
spec_sm.loader.exec_module(sm)

H5 = "(ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 5) [] 0).head?"

def inspect_case(lean, name, lean_term, span):
    d = OUT_BASE / name
    d.mkdir(parents=True, exist_ok=True)
    for memo_flag in (False, True):
        jf = d / f"memo_{memo_flag}.json"
        row = {"id": f"{name}+0", "lean": lean_term, "span": span, "backed_by": "",
               "dual": f"{name}+0", "universe": 0, "memo": memo_flag, "note": name}
        jf.write_text(json.dumps([row], ensure_ascii=False), encoding="utf-8")
        try:
            cols = sm_mine.load_local(jf)
        except Exception as e:
            print(f"[{name} memo={memo_flag}] load_local REJECTED: {e}")
            continue
        tsv = d / f"obj_{memo_flag}.tsv"
        try:
            sm.object_table(lean, lean.imports((*sm.BACKING_IMPORTS, sm.TOWER_BACKING)),
                            cols, {7: sm.order_type_count(7)}, tsv)
            print(f"[{name} memo={memo_flag}] OK, bytes={tsv.stat().st_size}")
        except Exception as e:
            print(f"[{name} memo={memo_flag}] EXC {type(e).__name__}: {repr(str(e)[:400])}")
    f0 = d / "obj_False.tsv"
    f1 = d / "obj_True.tsv"
    if f0.exists() and f1.exists() and f0.stat().st_size > 0 and f1.stat().st_size > 0:
        same = (f0.read_bytes() == f1.read_bytes())
        print(f"[{name}] obj_False == obj_True: {same}")

def main():
    lean = sm.Lean()
    cases = [
        ("GluedSomeNeNone", f"fun xs i => decide (some{H5} ≠ none)", [0, 5]),
        ("GluedSomeEq", f"fun xs i => decide (some{H5} = some (some 3))", [0, 5]),
        ("SpacedSomeNeNone", f"fun xs i => decide (some {H5} ≠ none)", [0, 5]),
        ("NulInProp", f"fun xs i => decide (\x00 {H5}.isSome = true)", [0, 5]),
        ("FullwidthDigitHead", "fun xs i => decide ((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take ５) [] 0).head?.isSome = true)", [0, 5]),
        ("FullwidthDigitRest", f"fun xs i => decide ({H5} = some ３)", [0, 5]),
        ("NbspInHead", "fun xs i => decide ((ChanLab.Tower.walkRow\u00a0noCapRule 0 ((xs.drop i).take 5) [] 0).head?.isSome = true)", [0, 5]),
        ("NewlineInHead", "fun xs i => decide ((ChanLab.Tower.walkRow\nnoCapRule 0 ((xs.drop i).take 5) [] 0).head?.isSome = true)", [0, 5]),
        ("ZeroW", "fun xs i => decide ((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 0) [] 0).head?.isNone = true)", [0, 1]),
        ("HeadAfterDigit", f"fun xs i => decide ({H5}0 = none)", [0, 5]),
        ("HeadAfterBang", f"fun xs i => decide ({H5}! = none)", [0, 5]),
        ("UnbalCloseOpen", f"fun xs i => decide ({H5}.isSome = true) ∧ (true = true)", [0, 5]),
        ("Take05LeadingZero", "fun xs i => decide ((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 05) [] 0).head?.isSome = true)", [0, 5]),
        ("ConfirmedWithExtraArgs", "fun xs i => decide ((ChanLab.Tower.confirmedRow noCapRule 0 ((xs.drop i).take 5) [] 0).head?.isSome = true)", [0, 5]),
        ("WalkWithoutExtraArgs", "fun xs i => decide ((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 5)).head?.isSome = true)", [0, 5]),
    ]
    for name, term, span in cases:
        inspect_case(lean, name, term, span)

if __name__ == "__main__":
    main()
