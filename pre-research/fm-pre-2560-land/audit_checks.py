#!/usr/bin/env python3
from pathlib import Path
import re
import subprocess
import os

ROOT = Path("/Volumes/AgentStorage/fm/work/fm-pre-2560-land")
FM = ROOT / "checkout/formal_math"
OUT = ROOT / "local-build"
PKGS = Path("/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages")
LEAN_BIN = Path.home() / ".elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"

MODULES = [
    ("Chan.Proofs.PenInvariantsBase", FM / "Chan/Proofs/PenInvariantsBase.lean"),
    ("Chan.Proofs.PenInvariantsOldDecomp", FM / "Chan/Proofs/PenInvariantsOldDecomp.lean"),
    ("Chan.Proofs.PenInvariantsBudget", FM / "Chan/Proofs/PenInvariantsBudget.lean"),
    ("Chan.Proofs.PenInvariantsPolarity", FM / "Chan/Proofs/PenInvariantsPolarity.lean"),
    ("Chan.Proofs.PenInvariantsDecomp", FM / "Chan/Proofs/PenInvariantsDecomp.lean"),
    ("Chan.Proofs.PenInvariantsState", FM / "Chan/Proofs/PenInvariantsState.lean"),
    ("Chan.Proofs.PenInvariantsDual", FM / "Chan/Proofs/PenInvariantsDual.lean"),
    ("Chan.Proofs.PenInvariantsUniqueness", FM / "Chan/Proofs/PenInvariantsUniqueness.lean"),
    ("ChanTest.PenInvariantsWitnesses", FM / "ChanTest/PenInvariantsWitnesses.lean"),
]

# 1. Text hygiene & forbidden pattern check
FORBIDDEN = [
    r"\bsorry\b",
    r"\badmit\b",
    r"\bnative_decide\b",
    r"^\s*axiom\b",
    r"^\s*unsafe\b",
    r"^\s*partial\b",
    r"^\s*set_option\b",
    r"^\s*#print\b",
    r"^\s*#eval\b",
    r"^\s*#check\b",
    r"—",
]

fq_names = set()
pub_decls = []  # (mod, kind, name)

for mod, fp in MODULES:
    text = fp.read_text(encoding="utf-8")
    for pat in FORBIDDEN:
        m = re.search(pat, text, re.M)
        if m:
            raise SystemExit(f"FORBIDDEN {pat!r} matched in {fp}: {m.group(0)!r}")
    if mod.startswith("Chan.Proofs."):
        for ln in text.splitlines():
            if ln.strip().startswith(("import ", "public import ")) and "ChanTest" in ln:
                raise SystemExit(f"Proof module imports ChanTest in {fp}: {ln}")

    # Extract doc comments (/-- ... -/ and /-! ... -/)
    for doc in re.findall(r"/(?:--|!)\s*[\s\S]*?-/", text):
        for bt in re.findall(r"`([^`]+)`", doc):
            for tok in re.findall(r"\b(?:Chan|ChanTest)(?:\.[A-Za-z0-9_']+)+", bt):
                fq_names.add(tok)

    # Extract public declarations
    for m in re.finditer(r"^(theorem|def|abbrev|structure|inductive)\s+([A-Za-z0-9_'?]+)", text, re.M):
        pub_decls.append((mod, m.group(1), m.group(2)))

print(f"Hygiene OK across {len(MODULES)} files.")
print(f"Public declarations: {len(pub_decls)} (theorems: {sum(1 for _, k, _ in pub_decls if k == 'theorem')})")
print(f"Qualified names in docstrings to #check: {len(fq_names)}")

# 2. Generate external audit Lean file
lines = [f"import {mod}" for mod, _ in MODULES]
lines.append("")
lines.append("-- 1. Check all qualified names cited in docstrings")
for name in sorted(fq_names):
    # Skip pure module names (not declarations)
    if name in {m for m, _ in MODULES} or name in {
        "Chan.Defs.Base.Pen",
        "Chan.Defs.Path.Symmetry",
        "Chan.Proofs.PenBridge",
        "Chan.Proofs.PenSublist",
    }:
        continue
    lines.append(f"#check @{name}")

lines.append("")
lines.append("-- 2. Check exact match with #2321 closeout 4.2")
lines.append("""section ExactBudget
open Chan.Defs.Base
universe u
theorem closeout42_exact1 {P : Type u} [LinearOrder P] (r : PenRule)
    (bars : List (MergedBar P)) (tie : PenTiePolicy) :
    let allPivots := scanLocalFractals bars
    let edge := fun a b => decide (ValidPenPair r bars a b)
    let init := ((allPivots.foldl (penPivots.stepPivots edge) []).head?.map
      (fun c => (c.first.1 :: c.first.2).reverse)).getD []
    let out := penPivots.saturatePivots tie edge allPivots (2 * allPivots.length ^ 2 + 1) init
    penPivots.penRepair tie edge allPivots none out = none :=
  Chan.Proofs.PenInvariantsBudget.r5_saturatePivots_reaches_fixpoint r bars tie

theorem closeout42_exact2 {P : Type u} [LinearOrder P] (r : PenRule)
    (bars : List (MergedBar P)) (tie : PenTiePolicy) :
    let allPivots := scanLocalFractals bars
    let edge := fun a b => decide (ValidPenPair r bars a b)
    let init := ((allPivots.foldl (penPivots.stepPivots edge) []).head?.map
      (fun c => (c.first.1 :: c.first.2).reverse)).getD []
    let out := penPivots.saturatePivots tie edge allPivots (2 * allPivots.length ^ 2 + 1) init
    penPivots.penRepair tie edge allPivots none out = none :=
  Chan.Proofs.PenInvariantsBudget.r5_penPivots_budget_sufficient r bars tie
end ExactBudget
""")

lines.append("-- 3. Print axioms for every public theorem")
for mod, kind, name in pub_decls:
    if kind == "theorem":
        lines.append(f"#print axioms {mod}.{name}")

audit_lean = ROOT / "audit_driver.lean"
audit_lean.write_text("\n".join(lines) + "\n", encoding="utf-8")

lp = [str(OUT)] + [str(p) for p in sorted(PKGS.glob("*/.lake/build/lib/lean")) if p.is_dir()]
env = os.environ.copy()
env["LEAN_PATH"] = ":".join(lp)

proc = subprocess.run(
    [str(LEAN_BIN), "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", str(audit_lean)],
    env=env,
    capture_output=True,
    text=True,
)
(ROOT / "audit_driver.log").write_text(proc.stdout + "\n" + proc.stderr, encoding="utf-8")
if proc.returncode != 0:
    print(proc.stdout)
    print(proc.stderr)
    raise SystemExit(f"audit_driver.lean failed with code {proc.returncode}")

# Parse axioms (handle line-wrapped lists)
allowed = {"propext", "Classical.choice", "Quot.sound"}
thm_axioms = []
for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", proc.stdout, re.S):
    name = m.group(1)
    axs = [x.strip() for x in m.group(2).split(",") if x.strip()]
    bad = [a for a in axs if a not in allowed]
    if bad:
        raise SystemExit(f"DISALLOWED AXIOMS for {name}: {bad}")
    thm_axioms.append((name, axs))
for m in re.finditer(r"'([^']+)' does not depend on any axioms", proc.stdout):
    thm_axioms.append((m.group(1), []))

expected_thms = [f"{m}.{n}" for m, k, n in pub_decls if k == "theorem"]
assert len(thm_axioms) == len(expected_thms), f"axiom count mismatch: {len(thm_axioms)} vs {len(expected_thms)}"
c_none = sum(1 for _, a in thm_axioms if a == [])
c_pq = sum(1 for _, a in thm_axioms if set(a) == {"propext", "Quot.sound"})
c_pcq = sum(1 for _, a in thm_axioms if set(a) == {"propext", "Classical.choice", "Quot.sound"})
c_other = len(thm_axioms) - c_none - c_pq - c_pcq
print(f"ALL {len(fq_names)} docstring refs resolved & ALL {len(thm_axioms)} public theorems axiom-checked OK!")
print(f"Axiom breakdown: empty={c_none}, [propext,Quot.sound]={c_pq}, [propext,Classical.choice,Quot.sound]={c_pcq}, other={c_other}")
for mod, _ in MODULES:
    ds = [(k, n) for m, k, n in pub_decls if m == mod]
    print(f"  {mod}: total={len(ds)} (theorems={sum(1 for k,_ in ds if k=='theorem')}, defs/abbrevs/structs={sum(1 for k,_ in ds if k!='theorem')})")
