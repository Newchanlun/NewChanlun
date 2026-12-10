module

public import ChanLab.Proved.Tower.OptionCallReplacement

/-!
# 已否证：`separatedUp` 保证从回试段至后枢结束的全部段（含非 Z 段）均严格高于 `GG`（#2634 猜想第三批庚 R3）

无论采用主线 `firstSeedFrom (k + 1)` 还是定义正本 Z-5 `firstSeedFrom (k + 2)` 口径，
当三类向上离开后首个后枢为 `relPos z.zZone next.zZone = .separatedUp` 时，
仅有后枢的全部 **Z 段**（及回试段与全部内部非 Z 段）必严格高于 `GG`；
当后枢起于 `n = k + 2` 且长度 `m - n` 为偶数时，末段 `ys[m - 1]` 是向下非 Z 段，其终点可跌破 `GG`。

9 段最短反例 `r3NonZDipWit9`（价位 `[1, 0, 1, 0, 3, 2, 5, 4, 5, 0]`）同时否证 `k + 1` 与 `k + 2` 两种口径：
- 前枢 `z = [0..4)`，核 `[0, 1]`，`GG = 1`，离开段 `k = 3`（`0 → 3`），回试段 `4`（`3 → 2 > 1`）；
- `firstSeedFrom ys 4 = some 5` 且 `firstSeedFrom ys 5 = some 5`；
- 后枢 `next = [5..9)` 长 4 段（偶数）：Z 段为段 `5`（`[2, 5]`）与段 `7`（`[4, 5]`），均严格高于 `GG = 1`，
  故 `relPos z.zZone next.zZone = .separatedUp`；
- 但末段 `8`（`5 → 0`，向下非 Z 段）与核 `[4, 5]` 重叠（合法延伸），其终点 `0 ≤ 1 = GG`，
  行权价 `GG = 1` 的看涨期权在该端点已跌至深度价外。
-/

namespace ChanLab.Tower

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order

@[expose] public section

/-- 被否证陈述（R3 全段版，`k + 1` 口径）：在 `Zigzag Nat` 上，三类向上离开后首个后枢若为 `.separatedUp`，
则从回试段 `k + 1` 至后枢结束 `m` 的全部段（含非 Z 段）终点均严格高于 `GG`。 -/
def SeparatedUpAllSegsAboveGG_k1 : Prop :=
  ∀ (ys : Zigzag Nat) (z next : Center Nat) (k n m : Nat),
    z.departureIndex? .up ys.toAltSeq.items = some k →
    firstSeedFrom ys.toAltSeq.items (k + 1) = some n →
    Center.window? ys.toAltSeq.items n m = some next →
    relPos z.zZone next.zZone = .separatedUp →
    ∀ t seg, k + 1 ≤ t → t < m → ys.toAltSeq.items[t]? = some seg →
      z.zZone.hull.hi < seg.zigEnd

/-- 被否证陈述（R3 全段版，Z-5 `k + 2` 口径）：在 `Zigzag Nat` 上，按 `firstSeedFrom (k + 2)` 起扫的首个后枢
若为 `.separatedUp`，则从回试段 `k + 1` 至后枢结束 `m` 的全部段（含非 Z 段）终点均严格高于 `GG`。 -/
def SeparatedUpAllSegsAboveGG_k2 : Prop :=
  ∀ (ys : Zigzag Nat) (z next : Center Nat) (k n m : Nat),
    z.departureIndex? .up ys.toAltSeq.items = some k →
    firstSeedFrom ys.toAltSeq.items (k + 2) = some n →
    Center.window? ys.toAltSeq.items n m = some next →
    relPos z.zZone next.zZone = .separatedUp →
    ∀ t seg, k + 1 ≤ t → t < m → ys.toAltSeq.items[t]? = some seg →
      z.zZone.hull.hi < seg.zigEnd

end

public section

/-- 内核否定证明：以 9 段最短反例 `r3NonZDipWit9` 否证 `k + 1` 口径全段版 `SeparatedUpAllSegsAboveGG_k1`。 -/
theorem SeparatedUpAllSegsAboveGG_k1_refuted : ¬ SeparatedUpAllSegsAboveGG_k1 := by
  intro h
  obtain ⟨z, next, lastSeg, _, hdep, hfn1, _, hwn, hsep, hlast, hle⟩ := r3_nonZ_dip_wit9_kernel
  have hgt := h r3NonZDipWit9 z next 3 5 9 hdep hfn1 hwn hsep 8 lastSeg (by omega) (by omega) hlast
  exact not_lt_of_ge hle hgt

/-- 内核否定证明：以同一 9 段最短反例 `r3NonZDipWit9` 否证 Z-5 `k + 2` 口径全段版 `SeparatedUpAllSegsAboveGG_k2`。 -/
theorem SeparatedUpAllSegsAboveGG_k2_refuted : ¬ SeparatedUpAllSegsAboveGG_k2 := by
  intro h
  obtain ⟨z, next, lastSeg, _, hdep, _, hfn2, hwn, hsep, hlast, hle⟩ := r3_nonZ_dip_wit9_kernel
  have hgt := h r3NonZDipWit9 z next 3 5 9 hdep hfn2 hwn hsep 8 lastSeg (by omega) (by omega) hlast
  exact not_lt_of_ge hle hgt

end

end ChanLab.Tower
