module

public import ChanLab.Proved.Tower.OptionCallReplacement

/-!
# 已否证：`expansionUp` 仍保持后枢 `GG` 不低于前枢 `GG`（#2634 猜想第三批庚 R4 滚动打断）

当三类向上离开后首个后枢与前枢呈 `.expansionUp`（而非 `.separatedUp`）时，
两枢合并为更大级别中枢，原先沿 `GG` 向上滚动行权价的单调性被打断：
不仅不保证严格递增，甚至不保证弱递增 `z₁.GG ≤ z₂.GG`。

7 段最短反例 `r4ExpansionUpGGLtWit7`（价位 `[1, 0, 4, 0, 3, 2, 3, 0]`）：
- 前枢 `z₁ = [0..4)`，核 `[0, 1]`，因 Z 段 `[0, 4]` 冲高使 `GG₁ = 4`；
- 离开段 `k = 3`（`0 → 3`），回试段 `4`（`3 → 2 > 1`）起成后枢 `z₂ = [4..7)`；
- 后枢核 `[2, 3]` 严格高于前枢核 `[0, 1]`，但 `z₂.zZone.hull = [0, 3]`，与前枢外缘重叠呈 `.expansionUp`，
  且 `GG₂ = 3 < 4 = GG₁`（后枢外缘上沿反而严格低于前枢）。
-/

namespace ChanLab.Tower

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order

@[expose] public section

/-- 被否证陈述（R4 扩张打断）：在 `Zigzag Nat` 上，三类向上离开后首个后枢若为 `.expansionUp`，
仍满足后枢 `GG` 不低于前枢 `GG`（`z₁.zZone.hull.hi ≤ z₂.zZone.hull.hi`）。 -/
def ExpansionUpGGMonotone : Prop :=
  ∀ (ys : Zigzag Nat) (z₁ z₂ : Center Nat) (k n m : Nat),
    z₁.departureIndex? .up ys.toAltSeq.items = some k →
    firstSeedFrom ys.toAltSeq.items (k + 1) = some n →
    Center.window? ys.toAltSeq.items n m = some z₂ →
    relPos z₁.zZone z₂.zZone = .expansionUp →
    z₁.zZone.hull.hi ≤ z₂.zZone.hull.hi

end

public section

/-- 内核否定证明：以 7 段最短反例 `r4ExpansionUpGGLtWit7` 否证 `ExpansionUpGGMonotone`。 -/
theorem ExpansionUpGGMonotone_refuted : ¬ ExpansionUpGGMonotone := by
  intro h
  obtain ⟨z₁, z₂, _, hdep, hfn, hwn, hexp, hlt⟩ := r4_expansionUp_gg_lt_wit7_kernel
  have hle := h r4ExpansionUpGGLtWit7 z₁ z₂ 3 4 7 hdep hfn hwn hexp
  exact not_lt_of_ge hle hlt

end

end ChanLab.Tower
