#!/usr/bin/env python3
"""Cross-check pen_model.py against Lean 4 (#eval) on 200 diverse cases."""

import pathlib
import random
import subprocess
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from pen_model import (
    Bar,
    MergedBar,
    PenRule,
    SIX_RULES,
    Span,
    kline_normalize,
    parse_pens,
    pen_pivots,
    valid_pen_decomp,
    scan_local_fractals,
)

LOG_DIR = pathlib.Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm32/logs")
LOG_DIR.mkdir(parents=True, exist_ok=True)
LEAN_SCRATCH = pathlib.Path("/Users/silencehan/OrbStack/ubuntu/var/tmp/fm-pre-w4-rev-fm32/repo/formal_math/ScratchXCheck.lean")

RULES = SIX_RULES + [
    PenRule(0, 0, False),
    PenRule(0, 0, True),
    PenRule(7, 5, False),
    PenRule(7, 9, True),
]
TIES = ["preferEarlier", "preferLater"]
POLICIES = ["up", "down"]

rng = random.Random(26702026)

raw_cases = []
for _ in range(100):
    n = rng.randint(5, 22)
    bars = []
    for _ in range(n):
        a = rng.randint(0, 6)
        b = rng.randint(0, 6)
        bars.append(Bar(min(a, b), max(a, b)))
    raw_cases.append(bars)

merged_cases = []
for _ in range(100):
    n = rng.randint(5, 20)
    bars = []
    for idx in range(n):
        a = rng.randint(0, 6)
        b = rng.randint(0, 6)
        s0 = rng.randint(0, 25)
        s1 = s0 + rng.randint(0, 4)
        la = rng.randint(0, 29)
        ha = rng.randint(0, 29)
        bars.append(MergedBar(Bar(min(a, b), max(a, b)), Span(s0, s1), la, ha))
    merged_cases.append(bars)

py_lines = []
sig_count = 0
pen_count = 0

for ci, raw in enumerate(raw_cases):
    for pol in POLICIES:
        norm = kline_normalize(pol, raw)
        for ri, r in enumerate(RULES):
            for tie in TIES:
                pivs = pen_pivots(r, norm, tie)
                pens = parse_pens(r, norm, tie)
                sig_count += 1
                pen_count += len(pens)
                piv_str = ",".join(str(p.first) for p in pivs)
                pen_str = ",".join(f"{a.center}-{b.center}" for a, b in pens)
                vd = "1" if valid_pen_decomp(r, norm, pivs) else "0"
                py_lines.append(f"R|{ci}|{pol}|{ri}|{tie}|[{piv_str}]|[{pen_str}]|{vd}")

for ci, mbars in enumerate(merged_cases):
    for ri, r in enumerate(RULES):
        for tie in TIES:
            pivs = pen_pivots(r, mbars, tie)
            pens = parse_pens(r, mbars, tie)
            sig_count += 1
            pen_count += len(pens)
            piv_str = ",".join(str(p.first) for p in pivs)
            pen_str = ",".join(f"{a.center}-{b.center}" for a, b in pens)
            vd = "1" if valid_pen_decomp(r, mbars, pivs) else "0"
            py_lines.append(f"M|{ci}|{ri}|{tie}|[{piv_str}]|[{pen_str}]|{vd}")

# Emit Lean scratch file
def fmt_bar(b: Bar) -> str:
    return f"mkB {b.lo} {b.hi}"

def fmt_mbar(m: MergedBar) -> str:
    return f"mkM {m.range.lo} {m.range.hi} {m.source.first} {m.source.last} {m.low_at} {m.high_at}"

lean_parts = [
    "import Chan.Defs.Base.Pen",
    "open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base",
    "def mkB (a b : Nat) : Bar Nat := ⟨min a b, max a b, (min_le_left _ _).trans (le_max_left _ _)⟩",
    "def mkS (a b : Nat) : Span := ⟨min a b, max a b, Nat.le_trans (Nat.min_le_left _ _) (Nat.le_max_left _ _)⟩",
    "def mkM (a b s0 s1 la ha : Nat) : MergedBar Nat := ⟨mkB a b, mkS s0 s1, la, ha⟩",
    "def xRules : List (Nat × PenRule) := [",
]
for ri, r in enumerate(RULES):
    bstr = "true" if r.require_disjoint_fractal else "false"
    lean_parts.append(f"  ({ri}, ⟨{r.min_merged_span}, {r.min_raw_span}, {bstr}⟩),")
lean_parts[-1] = lean_parts[-1].rstrip(",")
lean_parts.append("]")

lean_parts.append("def xRawCases : List (Nat × List (Bar Nat)) := [")
for ci, raw in enumerate(raw_cases):
    lean_parts.append(f"  ({ci}, [{', '.join(fmt_bar(b) for b in raw)}]),")
lean_parts[-1] = lean_parts[-1].rstrip(",")
lean_parts.append("]")

lean_parts.append("def xMergedCases : List (Nat × List (MergedBar Nat)) := [")
for ci, mbars in enumerate(merged_cases):
    lean_parts.append(f"  ({ci}, [{', '.join(fmt_mbar(m) for m in mbars)}]),")
lean_parts[-1] = lean_parts[-1].rstrip(",")
lean_parts.append("]")

lean_parts.append(r'''
def tieName : PenTiePolicy → String
  | .preferEarlier => "preferEarlier"
  | .preferLater => "preferLater"

def polName : InitIncludePolicy → String
  | ⟨.up⟩ => "up"
  | ⟨.down⟩ => "down"

def fmtPivs (ps : List (LocalFractal Nat)) : String :=
  "[" ++ String.intercalate "," (ps.map fun f => toString f.first) ++ "]"

def fmtPens (ps : List (Pen Nat)) : String :=
  "[" ++ String.intercalate "," (ps.map fun q => s!"{q.start.pivot.center}-{q.stop.pivot.center}") ++ "]"

def checkValid (r : PenRule) (bars : List (MergedBar Nat)) (xs : List (LocalFractal Nat)) : String :=
  let all := scanLocalFractals bars
  let ok := decide (xs.IsChain (ValidPenPair r bars)) &&
    (!xs.isEmpty || all.isEmpty) &&
    penChoicesSaturated r bars all none xs &&
    penChainUndominated r bars all xs
  if ok then "1" else "0"

def runXCheck : IO Unit := do
  let pols : List InitIncludePolicy := [⟨.up⟩, ⟨.down⟩]
  let ties : List PenTiePolicy := [.preferEarlier, .preferLater]
  for (ci, raw) in xRawCases do
    for pol in pols do
      let norm := klineNormalize pol raw
      for (ri, r) in xRules do
        for tie in ties do
          let pivs := penPivots r norm tie
          let pens := parsePens r norm tie
          IO.println s!"R|{ci}|{polName pol}|{ri}|{tieName tie}|{fmtPivs pivs}|{fmtPens pens}|{checkValid r norm pivs}"
  for (ci, mbars) in xMergedCases do
    for (ri, r) in xRules do
      for tie in ties do
        let pivs := penPivots r mbars tie
        let pens := parsePens r mbars tie
        IO.println s!"M|{ci}|{ri}|{tieName tie}|{fmtPivs pivs}|{fmtPens pens}|{checkValid r mbars pivs}"

#eval runXCheck
''')

LEAN_SCRATCH.write_text("\n".join(lean_parts) + "\n", encoding="utf-8")

cmd = [
    "orb", "-m", "ubuntu", "bash", "-c",
    "cd /var/tmp/fm-pre-w4-rev-fm32/repo/formal_math && source ../scripts/fm_env.sh >/dev/null && lake env lean ScratchXCheck.lean"
]
proc = subprocess.run(cmd, capture_output=True, text=True)
if proc.returncode != 0:
    print("LEAN FAILED:", proc.stderr, proc.stdout)
    sys.exit(1)

lean_lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
(LOG_DIR / "xcheck_py.out").write_text("\n".join(py_lines) + "\n", encoding="utf-8")
(LOG_DIR / "xcheck_lean.out").write_text("\n".join(lean_lines) + "\n", encoding="utf-8")

diffs = []
for idx, (pl, ll) in enumerate(zip(py_lines, lean_lines)):
    if pl != ll:
        diffs.append((idx, pl, ll))
if len(py_lines) != len(lean_lines):
    print(f"LENGTH MISMATCH: py={len(py_lines)} lean={len(lean_lines)}")
    sys.exit(1)

print(f"XCHECK DONE: signatures={sig_count}, pens={pen_count}, diffs={len(diffs)}")
if diffs:
    for idx, pl, ll in diffs[:10]:
        print(f"  LINE {idx}:\n    PY  : {pl}\n    LEAN: {ll}")
    sys.exit(1)
