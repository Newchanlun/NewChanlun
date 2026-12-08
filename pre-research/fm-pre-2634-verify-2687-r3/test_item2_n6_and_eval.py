#!/usr/bin/env python3
"""1) 查看 n=6 下特殊语法用例的真实 Lean 报错；2) 用直接 #eval 与 CLI sm.py mine 复核 WideW6Span4Carry。"""
import importlib.util
import json
import subprocess
from pathlib import Path

REPO = Path("/var/tmp/fm-pre-2634-verify-2687-r3/repo")
OUT = Path("/var/tmp/fm-pre-2634-verify-2687-r3/item2-n6-errs")
OUT.mkdir(parents=True, exist_ok=True)

spec_mine = importlib.util.spec_from_file_location("sm_mine", REPO / "formal_lab/tools/sm_mine.py")
sm_mine = importlib.util.module_from_spec(spec_mine)
spec_mine.loader.exec_module(sm_mine)

spec_sm = importlib.util.spec_from_file_location("sm", REPO / "formal_lab/tools/sm.py")
sm = importlib.util.module_from_spec(spec_sm)
spec_sm.loader.exec_module(sm)

H5 = "(ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 5) [] 0).head?"
HC6 = "(ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head?"
lean = sm.Lean()

err_cases = [
    ("GluedSomeNeNone", f"fun xs i => decide (some{H5} ≠ none)"),
    ("NulInProp", f"fun xs i => decide (\x00 {H5}.isSome = true)"),
    ("FullwidthDigitHead", "fun xs i => decide ((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take ５) [] 0).head?.isSome = true)"),
    ("FullwidthDigitRest", f"fun xs i => decide ({H5} = some ３)"),
    ("NbspInHead", "fun xs i => decide ((ChanLab.Tower.walkRow\u00a0noCapRule 0 ((xs.drop i).take 5) [] 0).head?.isSome = true)"),
]

for name, term in err_cases:
    for memo_flag in (False, True):
        jf = OUT / f"{name}_{memo_flag}.json"
        row = {"id": f"{name}+0", "lean": term, "span": [0, 5], "backed_by": "",
               "dual": f"{name}+0", "universe": 0, "memo": memo_flag, "note": name}
        # duplicate to trigger let-sharing at n=6 when memo=True
        rows = [row, {**row, "id": f"{name}B+0", "dual": f"{name}B+0"}]
        jf.write_text(json.dumps(rows, ensure_ascii=False), encoding="utf-8")
        cols = sm_mine.load_local(jf)
        tsv = OUT / f"{name}_{memo_flag}.tsv"
        try:
            sm.object_table(lean, lean.imports((*sm.BACKING_IMPORTS, sm.TOWER_BACKING)),
                            cols, {6: sm.order_type_count(6)}, tsv)
            print(f"[{name} n=6 memo={memo_flag}] OK")
        except Exception as e:
            first_lines = " | ".join(line.strip() for line in str(e).splitlines() if line.strip())[:240]
            print(f"[{name} n=6 memo={memo_flag}] ERR: {first_lines}")

# Direct #eval on the witness of WideW6Span4Carry:
# n=6 key=[0,1,0,1,0,3,2], i=1 (remaining 5 segments; span=[0,4] => 1+4<=6, w=6 => 1+6>6)
# n=7 key=[0,1,0,1,0,3,2,3], i=2 (remaining 5 segments; span=[0,4] => 2+4<=7, w=6 => 2+6>7)
eval_src = (
    sm.lean_start(lean.imports((*sm.BACKING_IMPORTS, sm.TOWER_BACKING)))
    + """
def checkWitness (prices : List Nat) (i : Nat) : IO Unit := do
  let some z := zigzag? prices | throw (IO.userError "bad zigzag")
  let xs := z.toAltSeq.items
  let h := (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head?
  let p := decide (h.isSome = true)
  IO.println s!"prices={prices} len={xs.length} i={i} head?={h} prop={p}"

def main : IO Unit := do
  checkWitness [0, 1, 0, 1, 0, 3, 2] 1
  checkWitness [0, 1, 0, 1, 0, 3, 2, 3] 2
"""
)
print("=== Direct #eval ===")
print(lean.lean(eval_src, execute=True).strip())

# CLI sm.py mine reproduction on n=7
cli_json = OUT / "wide_w6_span4.json"
cli_rows = [
    {"id": "WideMemo+0", "lean": f"fun xs i => decide ({HC6}.isSome = true)", "span": [0, 4],
     "backed_by": "ChanLab.Tower.walkRow_carry_default_mapEmb", "dual": "WideMemo+0", "memo": True, "note": "w=6, span=[0,4], memo=true"},
    {"id": "WidePlain+0", "lean": f"fun xs i => decide ({HC6}.isSome = true)", "span": [0, 4],
     "backed_by": "ChanLab.Tower.walkRow_carry_default_mapEmb", "dual": "WidePlain+0", "memo": False, "note": "w=6, span=[0,4], memo=false"},
]
cli_json.write_text(json.dumps(cli_rows, ensure_ascii=False), encoding="utf-8")
cli_out = OUT / "cli-n7"
proc = subprocess.run(
    ["python3", "-I", str(REPO / "formal_lab/tools/sm.py"), "mine",
     "--len", "7..7", "--local", str(cli_json),
     "--import", "ChanLab.Proved.Tower.RowInvariance", "--out", str(cli_out)],
    cwd=REPO, capture_output=True, text=True
)
print(f"=== CLI sm.py mine exit={proc.returncode} ===")
if proc.returncode != 0:
    print(proc.stderr[:500])
else:
    diff_cnt = total_cnt = 0
    first_w = None
    with (cli_out / "objects.tsv").open(encoding="utf-8") as f:
        header = next(f).strip()
        for line in f:
            sz, key, masks = line.rstrip("\n").split("\t")
            for idx, m in enumerate(map(int, masks.split())):
                if idx + 4 <= int(sz):
                    total_cnt += 1
                    b_memo = bool(m & 2)
                    b_plain = bool(m & 1)
                    if b_memo != b_plain:
                        diff_cnt += 1
                        if first_w is None:
                            first_w = (key, idx, b_memo, b_plain, m)
    print(f"header={header}, diff={diff_cnt}/{total_cnt}, first={first_w}")
