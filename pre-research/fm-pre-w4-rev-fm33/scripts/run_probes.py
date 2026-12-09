#!/usr/bin/env python3
import subprocess
import sys
from pathlib import Path

OUT_DIR = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm33")
PROBE_DIR = Path("/var/tmp/fm-pre-w4-rev-fm33/probes")
REPO = Path("/var/tmp/fm-pre-w4-rev-fm33/repo/formal_math")
ENV_SH = Path("/var/tmp/fm-pre-w4-rev-fm33/repo/scripts/fm_env.sh")

HEADER = """import Chan.Proofs.SegmentBasics

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Path
open Chan.Proofs.PenBridge Chan.Proofs.PenBasics Chan.Proofs.SegLand
open Chan.Proofs.SegmentBasics

universe u
variable {P : Type u} [LinearOrder P]
"""

STMTS = [
    (
        "16_nonmain_confirmed_iff_has_successor",
        """theorem probe_16 (cfg : SegRuleConfig) (hnm : cfg ≠ .main)
    (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain penLinks) (hg : ∀ d', penGeometry d' pens)
    (hpos : ∀ p ∈ pens, p.range.lo < p.range.hi)
    (j : Nat) (s : Segment P)
    (hs : (segmentTrace cfg pens start)[j]? = some s) :
    s.endedBy.isSome = true ↔
      ∃ s' : Segment P,
        (segmentTrace cfg pens start)[j + 1]? = some s' ∧
        s.firstPen + 3 + s.more.length = s'.firstPen ∧
        s.a.dir ≠ s'.a.dir := by""",
    ),
    (
        "addA_segmentBreak_no_revive",
        """theorem probe_addA (cfg : SegRuleConfig) (d : Dir)
    (before : List (Pen P)) (f : Pen P) (pre : List (Pen P)) (p : Pen P) (ext : List (Pen P))
    (hnone : segmentBreak cfg d before (f :: (pre ++ [p])) = none)
    (hadv : advances d f.start.pivot.extreme p.stop.pivot.extreme = true) :
    segmentBreak cfg d before (f :: (pre ++ p :: ext)) = none := by""",
    ),
    (
        "addB_fin_case2_unbounded_claude",
        """theorem probe_addB_claude (N : Nat) :
    ∃ (before after : List (Pen (Fin 8))),
      (before ++ after).IsChain penLinks ∧
      (∀ d', penGeometry d' (before ++ after)) ∧
      before.length = 3 ∧
      (segmentOfPens 0 none before).isSome = true ∧
      (∃ l f rest,
        (stdFeatureSeq .up (featureSeq .up before)).getLast? = some l ∧
        after = f :: rest ∧
        hasFeatureGap l ⟨f.range, ⟨before.length, before.length, Nat.le_refl _⟩⟩ ∧
        (∀ p ∈ rest, advances .up f.start.pivot.extreme p.stop.pivot.extreme = false)) ∧
      (∀ cfg : SegRuleConfig, segmentBreak cfg .up before after = none) ∧
      N ≤ (fm33Case2SecondStack .up after).length := by""",
    ),
    (
        "addB_fin_case2_unbounded_replaced",
        """theorem probe_addB_replaced (N : Nat) :
    ∃ (before after : List (Pen (Fin 8))),
      (before ++ after).IsChain penLinks ∧
      (∀ d', penGeometry d' (before ++ after)) ∧
      (∀ p ∈ before ++ after, p.range.lo < p.range.hi) ∧
      before.length = 3 ∧
      (segmentOfPens 0 none before).isSome = true ∧
      (∃ l f s t rest,
        (stdFeatureSeq .up (featureSeq .up before)).getLast? = some l ∧
        after = f :: s :: t :: rest ∧
        overlapsList f.range [s.range, t.range] ∧
        advances .up l.range.hi f.start.pivot.extreme = true ∧
        hasFeatureGap l ⟨f.range, ⟨before.length, before.length, Nat.le_refl _⟩⟩ ∧
        (∀ p ∈ s :: t :: rest, advances .up f.start.pivot.extreme p.stop.pivot.extreme = false)) ∧
      (∀ cfg : SegRuleConfig, segmentBreak cfg .up before after = none) ∧
      N ≤ (fm33Case2SecondStack .up after).length := by""",
    ),
    (
        "addC_pen_confirmedEndingAt_latency_unbounded",
        """theorem probe_addC (hinf : fm33HasInfiniteAsc P) (k : Nat) :
    ∃ h : History (Pen P),
      h.IsChain penLinks ∧ (∀ d', penGeometry d' h) ∧
      (∀ p ∈ h, p.range.lo < p.range.hi) ∧
      3 + k < h.length ∧
      fm33PenConfirmedEndingAt 0 (h.take (3 + k + 1)) 3 = [] ∧
      fm33PenConfirmedEndingAt 0 h 3 ≠ [] := by""",
    ),
    (
        "addD_pen_confirmedEndingAt_unbounded",
        """theorem probe_addD (hinf : fm33HasInfiniteAsc P) (k : Nat) :
    ¬ DelayedCausal (fm33PenConfirmedEndingAt (P := P) 0) k := by""",
    ),
]

TACTICS = ["rfl", "decide", "simp", "omega", "grind", "aesop"]

def main():
    PROBE_DIR.mkdir(parents=True, exist_ok=True)
    log_lines = []
    passed = 0
    failed = 0
    for name, stmt in STMTS:
        row = []
        for tac in TACTICS:
            fp = PROBE_DIR / f"{name}__{tac}.lean"
            fp.write_text(f"{HEADER}\n{stmt}\n  {tac}\n", encoding="utf-8")
            cmd = f"source '{ENV_SH}' >/dev/null && cd '{REPO}' && lake env lean '{fp}'"
            res = subprocess.run(["bash", "-c", cmd], capture_output=True, text=True)
            status = "PASS" if res.returncode == 0 else "FAIL"
            if res.returncode == 0:
                passed += 1
            else:
                failed += 1
            first_err = ""
            for line in (res.stdout + "\n" + res.stderr).splitlines():
                if "error" in line:
                    first_err = line.strip()
                    break
            row.append(f"{tac}:{status}")
            log_lines.append(f"[{status}] {name} / {tac} :: {first_err}")
        print(f"{name}: " + " ".join(row), flush=True)
    print(f"SUMMARY total={passed + failed} pass={passed} fail={failed}")
    (OUT_DIR / "logs" / "probes_detail.log").write_text("\n".join(log_lines) + "\n", encoding="utf-8")

if __name__ == "__main__":
    main()
