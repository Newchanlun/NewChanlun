module

public import ChanLab.Proved.Tower.PostDepartureCoreShift

/-!
# 已否证：定义正本 Z-5 `firstSeedFrom (k + 2)` 口径下三买后首个后枢核严格上移（#2634 猜想第三批庚 O4，供 #2732 第 2 问）

按定义正本 Z-5 从 `k + 2`（跳过回试段）起扫首个后枢时，即使前枢 `z` 已确立向上第三类离开，
首个后枢核下沿 `next.core.lo` 仍不再保证严格大于前枢核上沿 `z.core.hi`。

最短反例为 9 段折线 `z5CoresOverlapWit9`（价位 `[1, 0, 1, 0, 3, 2, 3, 0, 1, 0]`）：
- 前枢 `z = [0..4)`，核 `[0, 1]`，离开段 `k = 3`（`0 → 3`），回试段 `4`（`3 → 2`，严格高于 `ZG = 1`）；
- 按 `k + 2 = 5` 起扫：段 `5`（`2 → 3`）、段 `6`（`3 → 0`）、段 `7`（`0 → 1`）三段公共交为空（`1 < 2`），
  故 `firstSeedFrom ys 5 = some 6`（落到 `k + 3 = 6`）；
- 后枢 `next = [6..9)` 的核为 `[0, 1]`，与前枢核重叠（`.coresOverlap`），`next.core.lo = 0 ≤ 1 = z.core.hi`。
同长 9 段反例 `z5ExpansionDownWit9`（`[2, 0, 3, 2, 4, 3, 4, 0, 1, 0]`）更给出 `.expansionDown`（后枢核严格低于前枢核）。
-/

namespace ChanLab.Tower

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order

@[expose] public section

/-- 被否证陈述（O4 Z-5 `k + 2` 口径）：在 `Zigzag Nat` 上，三类向上离开确立后，
按 `firstSeedFrom ys (k + 2)` 起扫的首个后枢核下沿恒严格大于前枢核上沿（`z.core.hi < next.core.lo`）。 -/
def Z5ScanCoreShiftUp : Prop :=
  ∀ (ys : Zigzag Nat) (z next : Center Nat) (k n m : Nat),
    z.departureIndex? .up ys.toAltSeq.items = some k →
    firstSeedFrom ys.toAltSeq.items (k + 2) = some n →
    Center.window? ys.toAltSeq.items n m = some next →
    gapUp z.core next.core

end

public section

/-- 内核否定证明：以 9 段最短反例 `z5CoresOverlapWit9` 否证 `Z5ScanCoreShiftUp`。 -/
theorem Z5ScanCoreShiftUp_refuted : ¬ Z5ScanCoreShiftUp := by
  intro h
  obtain ⟨⟨z, next, _, hdep, hfn, hwn, hle, _⟩, _⟩ := o4_z5_k2_min_counterexamples_kernel
  have hgap := h z5CoresOverlapWit9 z next 3 6 9 hdep hfn hwn
  exact not_lt_of_ge hle hgap

end

end ChanLab.Tower
