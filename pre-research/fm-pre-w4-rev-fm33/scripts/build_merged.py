#!/usr/bin/env python3
from pathlib import Path

BASE = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm33")
IN = BASE / "inputs"

# 1. Build merged Fm33Stmts.lean from Fm33Stmts.revised.lean, replacing only the blocked Add-B statement.
rev_text = (IN / "Fm33Stmts.revised.lean").read_text(encoding="utf-8")

OLD_ADDB = """/-- 有限格 `Fin 8` 上第二种情况候选整体未决的反例族：对任意 `N`，存在共端且双向几何的笔列，
分界处有特征缺口、后侧无笔越过转折点、四种配置均未确认，而第二特征标准栈长度不小于 `N`
（栈内已有底分型，首特征列始终未成转折）。 -/
theorem fm33_fin_case2_pending_secondStack_unbounded (N : Nat) :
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
      N ≤ (fm33Case2SecondStack .up after).length := by
  sorry"""

NEW_ADDB = """/-- 有限格 `Fin 8` 上第二种情况候选整体未决的反例族：对任意 `N`，存在共端、双向几何且每笔严格正宽的笔列，
前三笔构成向上段，后侧至少三笔且满足三笔共交、左邻推进与特征缺口（真正进入第二种情况观察器）、
后侧无笔越过转折点、四种配置均未确认，而第二特征标准栈长度不小于 `N`
（栈内已有底分型，首特征列始终未成转折）。 -/
theorem fm33_fin_case2_pending_secondStack_unbounded (N : Nat) :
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
      N ≤ (fm33Case2SecondStack .up after).length := by
  sorry"""

assert rev_text.count(OLD_ADDB) == 1, "OLD_ADDB not found uniquely"
merged_stmts = rev_text.replace(OLD_ADDB, NEW_ADDB, 1)
(BASE / "Fm33Stmts.lean").write_text(merged_stmts, encoding="utf-8")

# 2. Build merged Fm33Witnesses.lean by inserting the body of Fm33CexWitnesses.lean verbatim
#    right before `end ChanTest.SegmentBasicsWitnesses`.
orig_wit = (IN / "Fm33Witnesses.orig.lean").read_text(encoding="utf-8")
cex_wit = (IN / "Fm33CexWitnesses.lean").read_text(encoding="utf-8")

END_ORIG = "end ChanTest.SegmentBasicsWitnesses"
assert orig_wit.rstrip().endswith(END_ORIG)

# Extract verbatim body between `open Chan.Proofs.PenBridge ...` and `end ChanTest.SegmentBasicsCex`
start_marker = "open Chan.Proofs.PenBridge Chan.Proofs.SegmentBasics ChanTest.SegmentBasicsWitnesses\n"
end_marker = "\nend ChanTest.SegmentBasicsCex"
assert start_marker in cex_wit and end_marker in cex_wit
cex_body = cex_wit.split(start_marker, 1)[1].split(end_marker, 1)[0].strip("\n")

prefix_wit = orig_wit[:orig_wit.rindex(END_ORIG)]
merged_wit = (
    prefix_wit
    + "/-! ## 八、反例先行核验补充见证 -/\n\n"
    + cex_body
    + "\n\n"
    + END_ORIG
    + "\n"
)
(BASE / "Fm33Witnesses.lean").write_text(merged_wit, encoding="utf-8")
print("MERGED_OK")
