module

public import ChanLab.Proved.Option.RatioWitnesses

/-!
# 已否证：结构同构（含整座规范级别塔切点表一致）蕴含段列序型相同（#2634 猜想第三批癸，结构同构 / 原 P4 逆命题）

`SameSegOrderType` 蕴含 `StructIso` 与 `TowerStructIso`，但逆命题严格不成立。
最短反例为 2 段折线 `iso2A = [0, 2, 1]` 与 `iso2B = [1, 2, 0]`：
二者满足最强的整塔结构同构 `TowerStructIso RRule dir`，但在第 0 段起点与第 1 段终点的大小次序上相反（`0 < 1` 对比 `1 > 0`），
因此不满足 `SameSegOrderType`。
在更高长度上，非平凡有核（3 段 `iso3A/iso3B`）、有切点（4 段 `iso4A/iso4B`）乃至带三买（5 段 `iso5A/iso5B`）
的异序型同构对同样大量存在，表明结构同构严格粗于序型等价。
-/

namespace ChanLab.Option.Ratio

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order

@[expose] public section

/-- 被否证陈述：对任意两条满足整塔结构同构 `TowerStructIso RRule dir` 的交替段列，
它们的段列序型必相同（`SameSegOrderType`）。 -/
def StructIsoImpliesOrderType : Prop :=
  ∀ (dir : CoarseDirPolicy) (xs ys : AltSeq Nat),
    TowerStructIso RRule.{0} dir xs ys →
    SameSegOrderType xs.items ys.items

end

public section

/-- 内核否定证明：以 2 段最短反例 `iso2AAlt = [0, 2, 1]` 与 `iso2BAlt = [1, 2, 0]` 否证 `StructIsoImpliesOrderType`。 -/
theorem StructIsoImpliesOrderType_refuted : ¬ StructIsoImpliesOrderType := by
  intro h
  have hord := h .firstSegment iso2AAlt iso2BAlt (iso2A_iso2B_towerStructIso .firstSegment)
  exact iso2A_iso2B_not_sameSegOrderType hord

end

end ChanLab.Option.Ratio
