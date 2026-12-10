module

public import ChanLab.Proved.Signal.StructIso.Core
import ChanLab.Proved.Signal.OrderInvariance

/-! # 比价研究的旧结构接口

只公开共同的结构接口；#2747 的命名表只在证明内部使用。此处保留 A/B 具名参数及 `greedyCenters_mapEmb f pol` 的调用顺序。
-/

-- Lean 按需生成方程和消去原理。这里先解析签名，下面的 export 才能把旧名直接指向同一条声明。
namespace ChanLab.Signal
variable (_ : type_of% @embOfAnti.eq_1) (_ : type_of% @embOfAnti.eq_def) (_ : type_of% @embOfAnti.eq_unfold)
variable (_ : type_of% @embOfAnti.fun_cases)
variable (_ : type_of% @mapBarAnti.eq_1) (_ : type_of% @mapBarAnti.eq_def) (_ : type_of% @mapBarAnti.eq_unfold)
variable (_ : type_of% @mapBarAnti.fun_cases)
variable (_ : type_of% @segMapAnti.eq_1) (_ : type_of% @segMapAnti.eq_def) (_ : type_of% @segMapAnti.eq_unfold)
variable (_ : type_of% @segMapAnti.fun_cases)
variable (_ : type_of% @altSeqMapAnti.eq_1) (_ : type_of% @altSeqMapAnti.eq_def)
variable (_ : type_of% @altSeqMapAnti.eq_unfold) (_ : type_of% @altSeqMapAnti.fun_cases)
variable (_ : type_of% @segEnd.eq_1) (_ : type_of% @segEnd.eq_def) (_ : type_of% @segEnd.eq_unfold)
variable (_ : type_of% @segEnd.fun_cases)
variable (_ : type_of% @SameSegOrderType.eq_1) (_ : type_of% @SameSegOrderType.eq_def)
variable (_ : type_of% @SameSegOrderType.eq_unfold) (_ : type_of% @SameSegOrderType.fun_cases)
variable (_ : type_of% @StructIso.eq_1) (_ : type_of% @StructIso.eq_def) (_ : type_of% @StructIso.eq_unfold)
variable (_ : type_of% @StructIso.fun_cases)
variable (_ : type_of% @StructDualIso.eq_1) (_ : type_of% @StructDualIso.eq_def)
variable (_ : type_of% @StructDualIso.eq_unfold) (_ : type_of% @StructDualIso.fun_cases)
variable (_ : type_of% @TowerStructIso.eq_1) (_ : type_of% @TowerStructIso.eq_def)
variable (_ : type_of% @TowerStructIso.eq_unfold) (_ : type_of% @TowerStructIso.fun_cases)
variable (_ : type_of% @TowerStructDualIso.eq_1) (_ : type_of% @TowerStructDualIso.eq_def)
variable (_ : type_of% @TowerStructDualIso.eq_unfold) (_ : type_of% @TowerStructDualIso.fun_cases)
variable (_ : type_of% @RRule.eq_1) (_ : type_of% @RRule.eq_def) (_ : type_of% @RRule.eq_unfold)
variable (_ : type_of% @RRule.fun_cases)
end ChanLab.Signal

namespace ChanLab.Option.Ratio

open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Center
open Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.InterfaceLaws
open ChanLab.Tower ChanLab.Signal

universe u

@[expose] public section

export ChanLab.Signal (embOfAnti mapBarAnti segMapAnti altSeqMapAnti segEnd SameSegOrderType StructIso
  StructDualIso TowerStructIso TowerStructDualIso RRule segMapAnti_eq_mapEmb_dual
  map_segMapAnti_eq altSeqMapAnti_eq structIso_refl structIso_symm structIso_trans
  structDualIso_trans_iso decompAtDepth0?_mapEmb_isEmbDecomp decompAtDepth0?_dual_isDualDecomp
  phaseAt_of_isEmbDecomp thirdGeometry_of_isEmbDecomp thirdPoint_of_isEmbDecomp
  oscillationPoint_of_isEmbDecomp isConfirmedOscillation_of_isEmbDecomp
  firstPoint_of_isEmbDecomp secondStrength?_of_isEmbDecomp structIso_of_mapEmb
  towerStructIso_of_mapEmb structDualIso_of_dual structDualIso_of_mapAnti
  towerStructDualIso_of_mapAnti common_seg_model structIso_of_sameSegOrderType
  towerStructIso_of_sameSegOrderType sameSegOrderType_refl sameSegOrderType_symm
  sameSegOrderType_trans towerStructIso_carry_default_of_sameSegOrderType)

abbrev IsEmbDecomp {A B : Type u} [LinearOrder A] [LinearOrder B]
    (f : OrderEmb A B) (d : Decomposition A) (d' : Decomposition B) : Prop :=
  Embedding.IsEmbDecomp f d d'

namespace IsEmbDecomp

@[match_pattern] abbrev mk {A B : Type u} [LinearOrder A] [LinearOrder B] :=
  @Embedding.IsEmbDecomp.mk A B _ _
@[elab_as_elim] noncomputable abbrev rec.{v, w} {A B : Type w} [LinearOrder A] [LinearOrder B] :=
  @Embedding.IsEmbDecomp.rec.{v, w} A B _ _
@[elab_as_elim] noncomputable abbrev recOn.{v, w} {A B : Type w} [LinearOrder A] [LinearOrder B] :=
  @Embedding.IsEmbDecomp.recOn.{v, w} A B _ _
@[elab_as_elim] noncomputable abbrev casesOn.{v, w} {A B : Type w} [LinearOrder A] [LinearOrder B] :=
  @Embedding.IsEmbDecomp.casesOn.{v, w} A B _ _

-- 点记法须能识别旧类型的接收者；投影仍然只读 Signal 结构的同一个字段。
variable {A B : Type u} [LinearOrder A] [LinearOrder B]
variable {f : OrderEmb A B} {d : Decomposition A} {d' : Decomposition B}

abbrev depthEq (self : IsEmbDecomp f d d') := Embedding.IsEmbDecomp.depthEq self
abbrev stepsEq (self : IsEmbDecomp f d d') := Embedding.IsEmbDecomp.stepsEq self
abbrev marksEq (self : IsEmbDecomp f d d') := Embedding.IsEmbDecomp.marksEq self
abbrev originEq (self : IsEmbDecomp f d d') := Embedding.IsEmbDecomp.originEq self
abbrev centersEq (self : IsEmbDecomp f d d') := Embedding.IsEmbDecomp.centersEq self
abbrev completedEq (self : IsEmbDecomp f d d') := Embedding.IsEmbDecomp.completedEq self
abbrev closingEq (self : IsEmbDecomp f d d') := Embedding.IsEmbDecomp.closingEq self

end IsEmbDecomp

abbrev greedyCenters_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    (f : OrderEmb A B) (pol : CenterPolicy) (xs : List (Seg A)) (pos hi : Nat) :
    greedyCenters pol (xs.map (Seg.mapEmb f)) pos hi =
      (greedyCenters pol xs pos hi).map (centerMapEmb f) := by
  exact ChanLab.Signal.greedyCenters_mapEmb pol f xs pos hi

abbrev greedyCenters_dual {A : Type u} [LinearOrder A]
    (pol : CenterPolicy) (xs : List (Seg A)) (pos hi : Nat) :
    greedyCenters pol (xs.map dualSeg) pos hi =
      (greedyCenters pol xs pos hi).map Center.dual := by
  exact ChanLab.Signal.greedyCenters_dual pol xs pos hi

export ChanLab.Signal (embOfAnti.eq_1 embOfAnti.eq_def embOfAnti.eq_unfold embOfAnti.fun_cases)
export ChanLab.Signal (mapBarAnti.eq_1 mapBarAnti.eq_def mapBarAnti.eq_unfold mapBarAnti.fun_cases)
export ChanLab.Signal (segMapAnti.eq_1 segMapAnti.eq_def segMapAnti.eq_unfold segMapAnti.fun_cases)
export ChanLab.Signal (altSeqMapAnti.eq_1 altSeqMapAnti.eq_def altSeqMapAnti.eq_unfold
  altSeqMapAnti.fun_cases)
export ChanLab.Signal (segEnd.eq_1 segEnd.eq_def segEnd.eq_unfold segEnd.fun_cases)
export ChanLab.Signal (SameSegOrderType.eq_1 SameSegOrderType.eq_def SameSegOrderType.eq_unfold
  SameSegOrderType.fun_cases)
export ChanLab.Signal (StructIso.eq_1 StructIso.eq_def StructIso.eq_unfold StructIso.fun_cases)
export ChanLab.Signal (StructDualIso.eq_1 StructDualIso.eq_def StructDualIso.eq_unfold
  StructDualIso.fun_cases)
export ChanLab.Signal (TowerStructIso.eq_1 TowerStructIso.eq_def TowerStructIso.eq_unfold
  TowerStructIso.fun_cases)
export ChanLab.Signal (TowerStructDualIso.eq_1 TowerStructDualIso.eq_def TowerStructDualIso.eq_unfold
  TowerStructDualIso.fun_cases)
export ChanLab.Signal (RRule.eq_1 RRule.eq_def RRule.eq_unfold RRule.fun_cases)

end

end ChanLab.Option.Ratio
