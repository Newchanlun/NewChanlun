#!/usr/bin/env python3
from pathlib import Path

draft_proofs = Path("/Users/silencehan/.t3/worktrees/NewChanlun/proof-fm-w4-fm30-kline--37a3ca10e9086a00/formal_math/Chan/Proofs/KlineBasics.lean")
frozen_witnesses = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm30/Fm30Witnesses.lean")

# 1. Build KlineBasicsWitnesses.lean directly from frozen Fm30Witnesses.lean
# replacing every `sorry` proof body with `decide +kernel`.
w_text = frozen_witnesses.read_text(encoding="utf-8")
w_out = w_text.replace(":= by sorry", ":= by\n  decide +kernel").replace(":= by\n  sorry", ":= by\n  decide +kernel")
assert "sorry" not in w_out
Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm30/KlineBasicsWitnesses.lean").write_text(w_out, encoding="utf-8")

# 2. Build KlineBasics.lean from draft with:
#    - exact frozen theorem order (klineNormalize_adjacent_strict before not_hasInclusion_iff_strict)
#    - docstrings compliant with Iron Rule 5 (no "仅当", etc.)
p_text = draft_proofs.read_text(encoding="utf-8")

old_block = """/-- 对任意两个区间 `a`、`b`，互不包含等价于 `a` 严格上升到 `b` 或 `a` 严格下降到 `b`。 -/
theorem not_hasInclusion_iff_strict (a b : Bar P) :
    ¬ hasInclusion a b ↔ a.strictUp b ∨ a.strictDown b := by
  constructor
  · intro h
    rcases Chan.Proofs.OrderIntervals.contains_or_strict a b with hc | hc | hu | hd
    · exact absurd (Or.inl hc) h
    · exact absurd (Or.inr hc) h
    · exact Or.inl hu
    · exact Or.inr hd
  · rintro (hu | hd)
    · have hnc := Chan.Proofs.OrderIntervals.strictUp_not_contains hu
      exact fun hc => hc.elim hnc.1 hnc.2.1
    · have hnc := Chan.Proofs.OrderIntervals.strictUp_not_contains hd
      exact fun hc => hc.elim hnc.2.1 hnc.1

/-- 对任意初始方向策略与输入列表，`klineNormalize policy xs` 中相邻两项的值域满足严格上升或严格下降。 -/
theorem klineNormalize_adjacent_strict (policy : InitIncludePolicy) (xs : List (Bar P)) :
    (klineNormalize policy xs).IsChain
      (fun a b => a.range.strictUp b.range ∨ a.range.strictDown b.range) :=
  (klineNormalize_inclusionFree policy xs).imp (fun a b h =>
    (not_hasInclusion_iff_strict a.range b.range).mp h)"""

new_block = """/-- 对任意初始方向策略与输入列表，`klineNormalize policy xs` 中相邻两项的值域满足严格上升或严格下降。 -/
theorem klineNormalize_adjacent_strict (policy : InitIncludePolicy) (xs : List (Bar P)) :
    (klineNormalize policy xs).IsChain
      (fun a b => a.range.strictUp b.range ∨ a.range.strictDown b.range) :=
  (klineNormalize_inclusionFree policy xs).imp fun a b h => by
    rcases Chan.Proofs.OrderIntervals.contains_or_strict a.range b.range with hc | hc | hu | hd
    · exact absurd (Or.inl hc) h
    · exact absurd (Or.inr hc) h
    · exact Or.inl hu
    · exact Or.inr hd

/-- 对任意两个区间 `a`、`b`，互不包含等价于 `a` 严格上升到 `b` 或 `a` 严格下降到 `b`。 -/
theorem not_hasInclusion_iff_strict (a b : Bar P) :
    ¬ hasInclusion a b ↔ a.strictUp b ∨ a.strictDown b := by
  constructor
  · intro h
    rcases Chan.Proofs.OrderIntervals.contains_or_strict a b with hc | hc | hu | hd
    · exact absurd (Or.inl hc) h
    · exact absurd (Or.inr hc) h
    · exact Or.inl hu
    · exact Or.inr hd
  · rintro (hu | hd)
    · have hnc := Chan.Proofs.OrderIntervals.strictUp_not_contains hu
      exact fun hc => hc.elim hnc.1 hnc.2.1
    · have hnc := Chan.Proofs.OrderIntervals.strictUp_not_contains hd
      exact fun hc => hc.elim hnc.2.1 hnc.1"""

assert old_block in p_text, "old_block not found"
p_text = p_text.replace(old_block, new_block, 1)

# Fix forbidden word "仅当" in two docstrings
old_doc1 = "/-- 规范化输出长度等于输入长度，当且仅当输入列表中相邻两根互不包含。 -/"
new_doc1 = "/-- `klineNormalize policy xs` 的长度等于 `xs` 的长度，等价于 `xs` 中相邻两根互不包含。 -/"
assert old_doc1 in p_text, "old_doc1 not found"
p_text = p_text.replace(old_doc1, new_doc1, 1)

old_doc2 = "/-- `klineNormalize policy xs` 为空列表，当且仅当输入 `xs` 为空列表。 -/"
new_doc2 = "/-- `klineNormalize policy xs` 为空列表，等价于输入 `xs` 为空列表。 -/"
assert old_doc2 in p_text, "old_doc2 not found"
p_text = p_text.replace(old_doc2, new_doc2, 1)

# Check forbidden words in all docstrings of KlineBasics.lean
import re
forbidden_doc = ["全部", "均", "仅当", "最小", "主干已有", "本 PR"]
for m in re.finditer(r"/--(.*?)-/", p_text, re.S):
    doc = m.group(1)
    for w in forbidden_doc:
        assert w not in doc, f"Forbidden word {w!r} found in docstring: {doc}"

Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm30/KlineBasics.lean").write_text(p_text, encoding="utf-8")
print("Generated staged files cleanly.")
