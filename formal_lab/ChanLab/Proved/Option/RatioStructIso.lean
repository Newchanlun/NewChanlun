module

public import ChanLab.Proved.Signal.StructIso

/-! # 比价研究的旧结构接口

结构定义和证明位于 Signal。此处保留旧全名及 `greedyCenters_mapEmb f pol` 的调用顺序。
-/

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
  ChanLab.Signal.IsEmbDecomp f d d'

namespace IsEmbDecomp

export ChanLab.Signal.IsEmbDecomp (mk rec recOn casesOn)

-- 点记法须能识别旧类型的接收者；投影仍然只读 Signal 结构的同一个字段。
variable {A B : Type u} [LinearOrder A] [LinearOrder B]
variable {f : OrderEmb A B} {d : Decomposition A} {d' : Decomposition B}

abbrev depthEq (self : IsEmbDecomp f d d') := ChanLab.Signal.IsEmbDecomp.depthEq self
abbrev stepsEq (self : IsEmbDecomp f d d') := ChanLab.Signal.IsEmbDecomp.stepsEq self
abbrev marksEq (self : IsEmbDecomp f d d') := ChanLab.Signal.IsEmbDecomp.marksEq self
abbrev originEq (self : IsEmbDecomp f d d') := ChanLab.Signal.IsEmbDecomp.originEq self
abbrev centersEq (self : IsEmbDecomp f d d') := ChanLab.Signal.IsEmbDecomp.centersEq self
abbrev completedEq (self : IsEmbDecomp f d d') := ChanLab.Signal.IsEmbDecomp.completedEq self
abbrev closingEq (self : IsEmbDecomp f d d') := ChanLab.Signal.IsEmbDecomp.closingEq self

end IsEmbDecomp

abbrev greedyCenters_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    (f : OrderEmb A B) (pol : CenterPolicy) (xs : List (Seg A)) (pos hi : Nat) :
    greedyCenters pol (xs.map (Seg.mapEmb f)) pos hi =
      (greedyCenters pol xs pos hi).map (centerMapEmb f) :=
  ChanLab.Signal.greedyCenters_mapEmb pol f xs pos hi

abbrev greedyCenters_dual {A : Type u} [LinearOrder A]
    (pol : CenterPolicy) (xs : List (Seg A)) (pos hi : Nat) :
    greedyCenters pol (xs.map dualSeg) pos hi =
      (greedyCenters pol xs pos hi).map Center.dual :=
  ChanLab.Signal.greedyCenters_dual pol xs pos hi

end

end ChanLab.Option.Ratio
