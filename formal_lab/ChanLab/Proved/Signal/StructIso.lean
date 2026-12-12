module

public import ChanLab.Proved.Signal.StructIso.Core
public import ChanLab.Proved.Signal.StructIso.Lift
public import ChanLab.Proved.Signal.OrderInvariance
public import Chan.Proofs.SmallModelSegs

/-! # 段列结构同构与 K 线保序证书

用 `StructIso`、`RRule` 和 `SameSegOrderType` 表述段列同构及序型；`common_seg_model` 给出公共有限格。
用全名 `ChanLab.Signal.towerStructIso_of_sameSegOrderType` 将同序型提升为整塔同构。
本入口也公开 K 线的 P/Q 证书和先策略、后嵌入的中枢定理。比价的 A/B 证书继续由原入口提供。
-/

namespace ChanLab.Signal

open Chan.Defs.Alt
universe u v

public section

/-- 四个端点与主线小模型的价格读取逐项一致。 -/
theorem segEnd_eq_segPrice {A : Type u} [LinearOrder A] (s : Seg A) (k : Fin 4) :
    segEnd s k = Chan.Proofs.SmallModelSegs.segPrice s k := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl

/-- 两种序型都恰好刻画同一小段表的两幅保序像（含方向与来源跨度）。 -/
theorem sameSegOrderType_iff_smallModel {A : Type u} {B : Type v}
    [LinearOrder A] [LinearOrder B] (xs : List (Seg A)) (ys : List (Seg B)) :
    SameSegOrderType xs ys ↔ Chan.Proofs.SmallModelSegs.SameSegOrderType xs ys :=
  common_seg_model.trans Chan.Proofs.SmallModelSegs.common_seg_model.symm

end

end ChanLab.Signal
