import sys
from pathlib import Path
import importlib.util
import json
import tempfile

repo = Path("/var/tmp/fm-pre-2634-verify-2687-r3/repo")
spec = importlib.util.spec_from_file_location("sm_mine", repo / "formal_lab/tools/sm_mine.py")
sm_mine = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sm_mine)

tower = sm_mine.load_local(repo / "formal_lab/tools/smallmodel/tower.json")
local = sm_mine.load_local(repo / "formal_lab/tools/smallmodel/local.json")
print(f"tower.json loaded: {len(tower)} items")
print(f"local.json loaded: {len(local)} items, any memo: {any(r['memo'] for r in local)}")

H5 = "(ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 5) [] 0).head?"
HC6 = "(ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head?"
H5_fullwidth = "(ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take ５) [] 0).head?"
H5_arabic = "(ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take ٥) [] 0).head?"
H5_nbsp = "(ChanLab.Tower.walkRow\u00a0noCapRule 0 ((xs.drop i).take 5) [] 0).head?"
H5_nl = "(ChanLab.Tower.walkRow\nnoCapRule 0 ((xs.drop i).take 5) [] 0).head?"
H_zero = "(ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 0) [] 0).head?"
H_bad_arity_conf = "(ChanLab.Tower.confirmedRow noCapRule 0 ((xs.drop i).take 5) [] 0).head?"
H_bad_arity_walk = "(ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 5)).head?"

cases = [
    ("binder_fun", f"fun xs i => decide ((fun i => {H5}.isSome) (i+1) = true)", [0, 6]),
    ("binder_dep_arrow", f"fun xs i => decide ((i : Fin 2) → {H5}.isSome = true)", [0, 6]),
    ("binder_letI_i", f"fun xs i => decide (letI i : Nat := i + 1; {H5}.isSome = true)", [0, 6]),
    ("binder_letI_xs", f"fun xs i => decide (letI xs := xs.drop 1; {H5}.isSome = true)", [0, 6]),
    ("binder_by_tactic", f"fun xs i => decide (by exact {H5}.isSome = true)", [0, 6]),
    ("comment_line", f"fun xs i => decide ({H5}.isSome = true -- comment\n)", [0, 5]),
    ("comment_block", f"fun xs i => decide (/- c -/ {H5}.isSome = true)", [0, 5]),
    ("string_lit", f'fun xs i => decide ("a" = "a" ∧ {H5}.isSome = true)', [0, 5]),
    ("nul_in_prop", f"fun xs i => decide (\x00 {H5}.isSome = true)", [0, 5]),
    ("fullwidth_digit_head", f"fun xs i => decide ({H5_fullwidth}.isSome = true)", [0, 5]),
    ("arabic_digit_head", f"fun xs i => decide ({H5_arabic}.isSome = true)", [0, 5]),
    ("fullwidth_digit_rest", f"fun xs i => decide ({H5} = some ３)", [0, 5]),
    ("nbsp_in_head", f"fun xs i => decide ({H5_nbsp}.isSome = true)", [0, 5]),
    ("newline_in_head", f"fun xs i => decide ({H5_nl}.isSome = true)", [0, 5]),
    ("glued_some_head", f"fun xs i => decide (some{H5} = some (some 3))", [0, 5]),
    ("glued_not_head", f"fun xs i => decide (!{H5}.isSome = false)", [0, 5]),
    ("glued_neg_head", f"fun xs i => decide (¬{H5}.isSome = false)", [0, 5]),
    ("glued_beq_head", f"fun xs i => decide (({H5} == some 3) = true)", [0, 5]),
    ("glued_bne_head", f"fun xs i => decide (({H5} != none) = true)", [0, 5]),
    ("glued_ident", f"fun xs i => decide (sometrue = true ∧ {H5}.isSome = true)", [0, 5]),
    ("unbalanced_parens", f"fun xs i => decide ({H5}.isSome = true) ∧ (true = true", [0, 5]),
    ("wide_w_short_span", f"fun xs i => decide ({HC6}.isSome = true)", [0, 4]),
    ("wide_w_short_span_dup", f"fun xs i => decide ({HC6}.isSome = true ∧ {HC6}.isSome = true)", [0, 4]),
    ("zero_w", f"fun xs i => decide ({H_zero}.isNone = true)", [0, 1]),
    ("bad_arity_conf", f"fun xs i => decide ({H_bad_arity_conf}.isSome = true)", [0, 5]),
    ("bad_arity_walk", f"fun xs i => decide ({H_bad_arity_walk}.isSome = true)", [0, 5]),
]

with tempfile.TemporaryDirectory() as td:
    for name, lean_term, span in cases:
        p = Path(td) / f"{name}.json"
        row = {
            "id": "TestProp+0",
            "lean": lean_term,
            "span": span,
            "backed_by": "",
            "dual": "TestProp+0",
            "universe": 0,
            "memo": True,
            "note": name,
        }
        p.write_text(json.dumps([row], ensure_ascii=False), encoding="utf-8")
        try:
            sm_mine.load_local(p)
            print(f"[PASS load_local] {name}")
        except ValueError as e:
            print(f"[REJECT]          {name}: {e}")
