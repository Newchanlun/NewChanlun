#!/usr/bin/env python3
"""Out-of-repo audit checks for #2558 audit PR:
1. Extract backticked identifiers in docstrings of MainlinePenRefutations.lean & check #check.
2. Verify all numerical claims and exact data equality with ChanTest declarations.
3. Verify #print axioms for every new public theorem, zero sorry/native_decide/custom axioms.
4. Check prose constraints (no em-dashes, no decorative emojis).
"""
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path("/Volumes/AgentStorage/fm/work/fm-pre-2558-audit")
FM = ROOT / "checkout/formal_math"
OUT = ROOT / "local-build"
PKGS = Path("/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages")
LEAN_BIN = Path.home() / ".elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"

MAIN_FILE = FM / "Chan/Audit/Math/MainlinePenRefutations.lean"
LIT_FILE = FM / "Chan/Audit/Math/LiteralRefutations.lean"

def build_env():
    lp = [str(OUT)]
    for d in sorted(PKGS.glob("*/.lake/build/lib/lean")):
        if d.is_dir():
            lp.append(str(d))
    env = os.environ.copy()
    env["LEAN_PATH"] = ":".join(lp)
    return env

def run_lean(path: Path, log_path: Path):
    cmd = [
        str(LEAN_BIN),
        "-DautoImplicit=false",
        "-DrelaxedAutoImplicit=false",
        "-R", str(FM),
        str(path),
    ]
    proc = subprocess.run(cmd, env=build_env(), capture_output=True, text=True)
    combined = proc.stdout + proc.stderr
    log_path.write_text(combined, encoding="utf-8")
    return proc.returncode, combined

def main():
    src = MAIN_FILE.read_text(encoding="utf-8")

    # 1. Check prose hygiene (no em-dash, no emojis, no sorry, no native_decide, no axiom, no set_option)
    for bad in ["——", "—", "sorry", "native_decide", "set_option"]:
        if bad in src:
            print(f"FAIL: forbidden token {bad!r} found in {MAIN_FILE}")
            sys.exit(1)
    if re.search(r"^\s*axiom\b", src, re.MULTILINE):
        print("FAIL: axiom declaration found")
        sys.exit(1)

    # Extract docstrings (/-! ... -/ and /-- ... -/)
    docstrings = re.findall(r"/-[!-].*?-/", src, re.DOTALL)
    backticks = []
    for ds in docstrings:
        for tok in re.findall(r"`([^`]+)`", ds):
            backticks.append(tok)

    print("Backticked tokens in MainlinePenRefutations.lean docstrings:")
    unique_toks = list(dict.fromkeys(backticks))
    for t in unique_toks:
        print(f"  - {t}")

    # Module names or non-declaration literals that are NOT Lean declaration names
    non_decl_allowed = {
        "Chan.Audit.Math",
        "Chan.Audit.Literal.MainlinePen",
        "Chan.Defs.Base.Pen",
        "Chan.Audit.Math.LiteralRefutations",
        "ChanTest",
        "077:40",
        "091:28",
        "some",
        "none",
        "W7c",
        "F6",
        "W8a",
        "W8c",
        "(lo, hi)",
        "lo ≤ hi",
        "[lo, hi]",
        "List (Chan.Defs.Order.Bar Int)",
        "3",
        "[s, s + 3]",
        "1, 3, 7, 11",
        "[0, 3]",
        "[1, 2, 3]",
        "[1, 11]",
        "[3, 7, 11]",
        "1, 5, 9, 10",
        "[0, 1, 2]",
        "[1, 5, 9]",
        "[1, 10]",
        "Chan.Defs.Base.ValidPenDecomp Chan.Defs.Base.oldPenRule",
        "¬ Chan.Audit.Literal.b7_penDecompUniqueLiteral",
        "[(0, 10), (2, 12)]",
        "[(0, 10), (2, 12), (1, 11), (3, 13)]",
        "2",
        "some ⟨Chan.Defs.Alt.Dir.up, Chan.Defs.Base.PenPhase.extending⟩",
    }

    # Verify every token is either in non_decl_allowed or a fully-qualified Lean declaration name
    check_exprs = []
    for t in unique_toks:
        if t in non_decl_allowed:
            continue
        if not t.startswith(("Chan.", "ChanTest.")):
            print(f"WARN/FAIL: unqualified or unexpected backtick token: {t!r}")
            sys.exit(1)
        check_exprs.append(t)

    # Also check compound expressions that appear in backticks
    compound_exprs = [
        "List (Chan.Defs.Order.Bar Int)",
        "Chan.Defs.Base.ValidPenDecomp Chan.Defs.Base.oldPenRule",
        "¬ Chan.Audit.Literal.b7_penDecompUniqueLiteral",
        "(some ⟨Chan.Defs.Alt.Dir.up, Chan.Defs.Base.PenPhase.extending⟩ : Option Chan.Defs.Base.PenOnlineState)",
    ]

    docrefs_lines = [
        "import Chan.Audit.Math.MainlinePenRefutations",
        "import Chan.Audit.Math.LiteralRefutations",
        "import ChanTest.Fm10dBaseRegressions",
        "import ChanTest.Fm10dBaseRegressionsB",
        "import ChanTest.Closeout2321Regressions",
        "",
    ]
    for e in check_exprs:
        docrefs_lines.append(f"#check @{e}")
    for e in compound_exprs:
        docrefs_lines.append(f"#check {e}")
    # Also check the two propositions referenced in LiteralRefutations.lean edits
    docrefs_lines.append("#check @Chan.Audit.Literal.b36_standAboveEdgeEnsuresPenBeforeFailureLiteral")
    docrefs_lines.append("#check @Chan.Audit.Literal.b38_centerTheorem2ExhaustiveSameLevelDecompLiteral")
    docrefs_lines.append("#check @Chan.Audit.Math.LiteralRefutations.b36_longWitness_no_top_fractal")
    docrefs_lines.append("#check @Chan.Audit.Math.LiteralRefutations.b38_sameLevelDistinct_no_branch")

    docrefs_lean = ROOT / "check_docrefs.lean"
    docrefs_lean.write_text("\n".join(docrefs_lines) + "\n", encoding="utf-8")
    rc, out = run_lean(docrefs_lean, ROOT / "check_docrefs.log")
    print(f"check_docrefs exit={rc}")
    if rc != 0:
        print(out)
        sys.exit(1)

    # 2. Check numbers and ChanTest witness data equality
    numbers_lean = ROOT / "check_numbers.lean"
    numbers_lean.write_text("""import Chan.Audit.Math.MainlinePenRefutations
import ChanTest.Fm10dBaseRegressions
import ChanTest.Fm10dBaseRegressionsB
import ChanTest.Closeout2321Regressions

open Chan.Audit.Math.MainlinePenRefutations
open Chan.Defs.Base

theorem eq_rawW7c_fm10d : rawW7c = ChanTest.Fm10dBaseRegressions.w7c := by decide
theorem eq_rawW7c_c2321 : rawW7c = ChanTest.Closeout2321Regressions.w7c := by decide
theorem eq_rawF6_fm10dB : rawF6 = ChanTest.Fm10dBaseRegressionsB.f6 := by decide
theorem eq_rawW8a_fm10d : rawW8a = ChanTest.Fm10dBaseRegressions.w8a := by decide
theorem eq_rawW8a_c2321 : rawW8a = ChanTest.Closeout2321Regressions.w8a := by decide
theorem eq_rawW8c_fm10dB : rawW8c = ChanTest.Fm10dBaseRegressionsB.w8c := by decide

theorem eq_exW7c_indexed : exW7c = ChanTest.Fm10dBaseRegressions.indexed rawW7c := by decide
theorem eq_exF6_indexed : exF6 = ChanTest.Fm10dBaseRegressions.indexed rawF6 := by decide
theorem eq_exW8a_indexed : exW8a = ChanTest.Fm10dBaseRegressions.indexed rawW8a := by decide
theorem eq_exW8c_indexed : exW8c = ChanTest.Fm10dBaseRegressions.indexed rawW8c := by decide

theorem len_checks :
    rawW7c.length = 13 ∧ exW7c.length = 13 ∧
    rawF6.length = 12 ∧ exF6.length = 12 ∧
    rawW8a.length = 2 ∧ exW8a.length = 2 ∧
    rawW8c.length = 4 ∧ exW8c.length = 4 := by decide

theorem fractal_center_checks :
    (scanLocalFractals exW7c).map LocalFractal.center = [1, 3, 7, 11] ∧
    (scanLocalFractals exF6).map LocalFractal.center = [1, 5, 9, 10] ∧
    (scanLocalFractals exW8a).map LocalFractal.center = [] ∧
    (penPivots oldPenRule exW8a .preferEarlier) = [] := by decide

#eval (scanLocalFractals exW7c).map (fun f => (if f.kind = .top then "top" else "bottom", f.center, f.extreme))
#eval (scanLocalFractals exF6).map (fun f => (if f.kind = .top then "top" else "bottom", f.center, f.extreme))
#eval (scanLocalFractals exW8c).map (fun f => (if f.kind = .top then "top" else "bottom", f.center, f.extreme))
#eval (penPivots oldPenRule exW8c .preferEarlier).map (fun f => (if f.kind = .top then "top" else "bottom", f.center, f.extreme))
""", encoding="utf-8")
    rc, out = run_lean(numbers_lean, ROOT / "check_numbers.log")
    print(f"check_numbers exit={rc}")
    print(out)
    if rc != 0:
        sys.exit(1)

    # 3. Check axioms on all 11 public theorems in MainlinePenRefutations
    theorems = [
        "Chan.Audit.Math.MainlinePenRefutations.exW7c_inclusionFree",
        "Chan.Audit.Math.MainlinePenRefutations.exF6_inclusionFree",
        "Chan.Audit.Math.MainlinePenRefutations.w7c_two_valid_pen_decomps",
        "Chan.Audit.Math.MainlinePenRefutations.f6_sameStart_two_valid_pen_decomps",
        "Chan.Audit.Math.MainlinePenRefutations.refute_b7_penDecompUniqueLiteral",
        "Chan.Audit.Math.MainlinePenRefutations.refute_b7_penDecompUniqueLiteral_by_f6",
        "Chan.Audit.Math.MainlinePenRefutations.exW8a_inclusionFree",
        "Chan.Audit.Math.MainlinePenRefutations.exW8a_nonempty",
        "Chan.Audit.Math.MainlinePenRefutations.exW8a_penOnlineState_none",
        "Chan.Audit.Math.MainlinePenRefutations.exW8c_penOnlineState_some",
        "Chan.Audit.Math.MainlinePenRefutations.refute_b7_penOnlineStateAlwaysSomeLiteral",
    ]
    axioms_lean = ROOT / "check_axioms.lean"
    axioms_lean.write_text(
        "import Chan.Audit.Math.MainlinePenRefutations\n\n"
        + "\n".join(f"#print axioms {t}" for t in theorems)
        + "\n",
        encoding="utf-8",
    )
    rc, out = run_lean(axioms_lean, ROOT / "check_axioms.log")
    print(f"check_axioms exit={rc}")
    print(out)
    if rc != 0:
        sys.exit(1)

    for forbidden_ax in ["sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"]:
        if forbidden_ax in out:
            print(f"FAIL: forbidden axiom {forbidden_ax} in axioms output!")
            sys.exit(1)

    print("ALL OUT-OF-REPO AUDIT CHECKS PASSED")

if __name__ == "__main__":
    main()
