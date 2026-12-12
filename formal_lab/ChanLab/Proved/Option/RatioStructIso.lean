module

public import ChanLab.Proved.Signal.StructIso.Core
import Chan.Proofs.CenterBasics
import Chan.Proofs.CenterBasicsDual
import Chan.Proofs.DirectionReadersStructure
import Chan.Proofs.DirectionReadersDefs
import ChanLab.Proved.Signal.StructIso.Lift

/-! # 比价的 A/B 分解证书及其不变性

通用段列定义从 Signal 取得；本文件保留原生 A/B 证书、先嵌入后策略的原调用。选枢和认证传输统一委托纯结构层。
独立的 K 线证书不经此入口引入。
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
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws Chan.Proofs.SymmetryBasics
open Chan.Proofs.DirectionReadersStructure Chan.Proofs.SignalBasics
open Chan.Proofs.SecondPointCandidatesMirror
open ChanLab.Tower ChanLab.Signal

universe u v

@[expose] public section

export ChanLab.Signal (embOfAnti mapBarAnti segMapAnti altSeqMapAnti segEnd SameSegOrderType StructIso
  StructDualIso TowerStructIso TowerStructDualIso RRule segMapAnti_eq_mapEmb_dual map_segMapAnti_eq
  altSeqMapAnti_eq structIso_refl structIso_symm structIso_trans structDualIso_trans_iso common_seg_model
  sameSegOrderType_refl sameSegOrderType_symm sameSegOrderType_trans)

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


/-- 成对保序嵌入分解关系（仿主线 `IsDualDecomp`）：两分解在层深、切点、观察起点、收笔方向上一致，
且段表、中枢与完成块逐项经 `OrderEmb f` 映射对应。 -/
structure IsEmbDecomp {A B : Type u} [LinearOrder A] [LinearOrder B]
    (f : OrderEmb A B) (d : Decomposition A) (d' : Decomposition B) : Prop where
  depthEq : d'.depth = d.depth
  stepsEq : d'.steps = d.steps.map (Seg.mapEmb f)
  marksEq : d'.marks = d.marks
  originEq : d'.origin = d.origin
  centersEq : d'.ledger.centers = d.ledger.centers.map (centerMapEmb f)
  completedEq : d'.ledger.completed.map (fun b => (b.first, b.stop, b.centers)) =
    d.ledger.completed.map (fun b => (b.first, b.stop, b.centers.map (centerMapEmb f)))
  closingEq : ∀ i, d'.closingDir? i = d.closingDir? i

end

public section

/-! ## 贪心中枢与认证器在 `OrderEmb` 与 `dualSeg` 下的精确等变性 -/

-- 旧台账也按内核名登记 private 定理。保留原声明，传输证明只在共享层做一次。
private theorem canSeedCenter_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    (f : OrderEmb A B) (xs : List (Seg A)) (s : Nat) :
    CanSeedCenter (xs.map (Seg.mapEmb f)) s = CanSeedCenter xs s := by
  -- 保留本侧按实际三段窗判非空的旧引理；共同传输层直接比较端点。
  rw [Bool.eq_iff_iff, Chan.Proofs.CenterBasics.canSeedCenter_iff_window3,
    Chan.Proofs.CenterBasics.canSeedCenter_iff_window3, window?_mapEmb, Option.isSome_map]

private theorem canSeedCenter_dual {A : Type u} [LinearOrder A]
    (xs : List (Seg A)) (s : Nat) :
    CanSeedCenter (xs.map dualSeg) s = CanSeedCenter xs s :=
  CenterTransport.canSeedCenter_dual xs s

private theorem firstSeedIn_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    (f : OrderEmb A B) (xs : List (Seg A)) (pos hi : Nat) :
    firstSeedIn (xs.map (Seg.mapEmb f)) pos hi = firstSeedIn xs pos hi :=
  CenterTransport.firstSeedIn_mapEmb f xs pos hi

private theorem firstSeedIn_dual {A : Type u} [LinearOrder A]
    (xs : List (Seg A)) (pos hi : Nat) :
    firstSeedIn (xs.map dualSeg) pos hi = firstSeedIn xs pos hi :=
  CenterTransport.firstSeedIn_dual xs pos hi

private theorem centerStop_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    (f : OrderEmb A B) (pol : CenterPolicy) (xs : List (Seg A)) (s hi : Nat) :
    centerStop pol (xs.map (Seg.mapEmb f)) s hi = centerStop pol xs s hi :=
  CenterTransport.centerStop_mapEmb pol f xs s hi

private theorem centerStop_dual {A : Type u} [LinearOrder A]
    (pol : CenterPolicy) (xs : List (Seg A)) (s hi : Nat) :
    centerStop pol (xs.map dualSeg) s hi = centerStop pol xs s hi :=
  CenterTransport.centerStop_dual pol xs s hi

private theorem mkFinishedList_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    (f : OrderEmb A B) (pol : CenterPolicy) (xs : List (Seg A)) :
    ∀ (ps : List (Nat × Nat))
      (hps1 : ∀ p ∈ ps, p.1 < p.2 ∧ p.2 ≤ xs.length)
      (hps2 : ∀ p ∈ ps, p.1 < p.2 ∧ p.2 ≤ (xs.map (Seg.mapEmb f)).length),
      (mkFinishedList pol (xs.map (Seg.mapEmb f)) ps hps2).map (fun b => (b.first, b.stop, b.centers)) =
        (mkFinishedList pol xs ps hps1).map (fun b => (b.first, b.stop, b.centers.map (centerMapEmb f))) :=
  CenterTransport.mkFinishedList_mapEmb pol f xs

private theorem mkFinishedList_dual {A : Type u} [LinearOrder A]
    (pol : CenterPolicy) (xs : List (Seg A)) :
    ∀ (ps : List (Nat × Nat))
      (hps1 : ∀ p ∈ ps, p.1 < p.2 ∧ p.2 ≤ xs.length)
      (hps2 : ∀ p ∈ ps, p.1 < p.2 ∧ p.2 ≤ (xs.map dualSeg).length),
      (mkFinishedList pol (xs.map dualSeg) ps hps2).map (fun b => (b.first, b.stop, b.centers)) =
        (mkFinishedList pol xs ps hps1).map (fun b => (b.first, b.stop, b.centers.map Center.dual)) :=
  CenterTransport.mkFinishedList_dual pol xs

private theorem greedyCenters_unfold_none {P : Type u} [LinearOrder P]
    (pol : CenterPolicy) (xs : List (Seg P)) (pos hi : Nat)
    (hfs : firstSeedIn xs pos hi = none) :
    greedyCenters pol xs pos hi = [] := by
  rw [greedyCenters]
  split
  · rfl
  · rename_i s hs; rw [hfs] at hs; cases hs

private theorem greedyCenters_unfold_some {P : Type u} [LinearOrder P]
    (pol : CenterPolicy) (xs : List (Seg P)) (pos hi s : Nat)
    (hfs : firstSeedIn xs pos hi = some s) :
    greedyCenters pol xs pos hi =
      match Center.window? xs s (centerStop pol xs s hi) with
      | none => []
      | some z =>
        if pos < centerStop pol xs s hi then
          z :: greedyCenters pol xs (centerStop pol xs s hi) hi
        else [] := by
  rw [greedyCenters]
  split
  · rename_i hn; rw [hfs] at hn; cases hn
  · rename_i s2 hs2
    rw [hfs] at hs2
    injection hs2 with hEq
    subst hEq
    rfl

private theorem flatMap_centers_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    (f : OrderEmb A B) {xs : List (Seg A)} {xs' : List (Seg B)}
    {bs : List (Finished xs)} {bs' : List (Finished xs')}
    (h : bs'.map (fun b => (b.first, b.stop, b.centers)) =
         bs.map (fun b => (b.first, b.stop, b.centers.map (centerMapEmb f)))) :
    bs'.flatMap Finished.centers = (bs.flatMap Finished.centers).map (centerMapEmb f) := by
  apply CenterTransport.flatMap_map_of_list (centerMapEmb f) Finished.centers Finished.centers
  have hh := congrArg (List.map (fun t => t.2.2)) h
  simpa only [List.map_map, Function.comp_def] using hh

private theorem flatMap_centers_dual {A : Type u} [LinearOrder A]
    {xs : List (Seg A)} {xs' : List (Seg (OrderDual A))}
    {bs : List (Finished xs)} {bs' : List (Finished xs')}
    (h : bs'.map (fun b => (b.first, b.stop, b.centers)) =
         bs.map (fun b => (b.first, b.stop, b.centers.map Center.dual))) :
    bs'.flatMap Finished.centers = (bs.flatMap Finished.centers).map Center.dual := by
  apply CenterTransport.flatMap_map_of_list Center.dual Finished.centers Finished.centers
  have hh := congrArg (List.map (fun t => t.2.2)) h
  simpa only [List.map_map, Function.comp_def] using hh

/-- 贪心中枢在严格保序嵌入下逐枢等变。 -/
theorem greedyCenters_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    (f : OrderEmb A B) (pol : CenterPolicy) (xs : List (Seg A)) (pos hi : Nat) :
    greedyCenters pol (xs.map (Seg.mapEmb f)) pos hi =
      (greedyCenters pol xs pos hi).map (centerMapEmb f) :=
  CenterTransport.mapCenters pol f xs pos hi

/-- 贪心中枢在镜像对偶 `dualSeg` 下逐枢等变。 -/
theorem greedyCenters_dual {A : Type u} [LinearOrder A]
    (pol : CenterPolicy) (xs : List (Seg A)) (pos hi : Nat) :
    greedyCenters pol (xs.map dualSeg) pos hi =
      (greedyCenters pol xs pos hi).map Center.dual :=
  CenterTransport.dualCenters pol xs pos hi

/-- 深度 0 分解在严格保序嵌入下产生 `IsEmbDecomp` 成对分解。 -/
theorem decompAtDepth0?_mapEmb_isEmbDecomp {A B : Type u} [LinearOrder A] [LinearOrder B]
    {r : BlockRule.{u}} (hlaws : InterfaceLaws r) (pol : CenterPolicy)
    (f : OrderEmb A B) (origin : Nat) (xs : List (Seg A)) :
    match decompAtDepth0? pol r origin xs, decompAtDepth0? pol r origin (xs.map (Seg.mapEmb f)) with
    | none, none => True
    | some d1, some d2 => IsEmbDecomp f d1 d2
    | _, _ => False :=
  CenterTransport.mapZero pol hlaws f origin xs (result := IsEmbDecomp f) (fun {_ _} => IsEmbDecomp.mk)

/-- 深度 0 分解在镜像对偶 `dualSeg` 下产生主线 `IsDualDecomp` 成对分解。 -/
theorem decompAtDepth0?_dual_isDualDecomp {A : Type u} [LinearOrder A]
    {r : BlockRule.{u}} (hlaws : InterfaceLaws r) (pol : CenterPolicy)
    (origin : Nat) (xs : List (Seg A)) :
    match decompAtDepth0? pol r origin xs, decompAtDepth0? pol r origin (xs.map dualSeg) with
    | none, none => True
    | some d1, some d2 => IsDualDecomp d1 d2
    | _, _ => False :=
  CenterTransport.dualZero pol hlaws origin xs

/-! ## `IsEmbDecomp` 下的阶段与全部买卖点不变性 -/

private theorem ahead_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    (f : OrderEmb A B) (side : Dir) (x y : A) :
    ahead side (f.apply x) (f.apply y) = ahead side x y :=
  CenterTransport.mapAhead f side x y

private theorem edge_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    (f : OrderEmb A B) (side : Dir) (b : Bar A) :
    edge side (mapBarEmb f b) = f.apply (edge side b) :=
  CenterTransport.mapEdge f side b

private theorem embDecomp_prices? {A B : Type u} [LinearOrder A] [LinearOrder B]
    {f : OrderEmb A B} {d : Decomposition A} {d' : Decomposition B}
    (h : IsEmbDecomp f d d') (i : Nat) :
    d'.prices? i = (d.prices? i).map (fun p => (f.apply p.1, f.apply p.2)) :=
  CenterTransport.prices h.stepsEq i

private theorem embDecomp_recent {A B : Type u} [LinearOrder A] [LinearOrder B]
    {f : OrderEmb A B} {d : Decomposition A} {d' : Decomposition B}
    (h : IsEmbDecomp f d d') (since cut : Nat) :
    d'.recent since cut = (d.recent since cut).map (centerMapEmb f) :=
  CenterTransport.recent h.centersEq since cut

/-- 成对保序嵌入分解下，阶段 `phaseAt` 逐切点不变。 -/
theorem phaseAt_of_isEmbDecomp {A B : Type u} [LinearOrder A] [LinearOrder B]
    {f : OrderEmb A B} {d : Decomposition A} {d' : Decomposition B}
    (h : IsEmbDecomp f d d') (cut : Nat) :
    phaseAt d' cut = phaseAt d cut :=
  CenterTransport.phase h.stepsEq h.originEq h.centersEq cut

/-- 成对保序嵌入分解下，`thirdGeometry` 逐切点不变。 -/
theorem thirdGeometry_of_isEmbDecomp {A B : Type u} [LinearOrder A] [LinearOrder B]
    {f : OrderEmb A B} {d : Decomposition A} {d' : Decomposition B}
    (h : IsEmbDecomp f d d') (side : Dir) (cut : Nat) :
    thirdGeometry d' side cut = thirdGeometry d side cut :=
  CenterTransport.geometry h.stepsEq h.originEq h.centersEq side cut

/-- 成对保序嵌入分解下，`thirdPoint` 逐切点不变。 -/
theorem thirdPoint_of_isEmbDecomp {A B : Type u} [LinearOrder A] [LinearOrder B]
    {f : OrderEmb A B} {d : Decomposition A} {d' : Decomposition B}
    (h : IsEmbDecomp f d d') (side : Dir) (cut : Nat) :
    thirdPoint d' side cut = thirdPoint d side cut :=
  CenterTransport.third h.stepsEq h.originEq h.centersEq side cut

/-- 成对保序嵌入分解下，`oscillationPoint` 逐切点不变。 -/
theorem oscillationPoint_of_isEmbDecomp {A B : Type u} [LinearOrder A] [LinearOrder B]
    {f : OrderEmb A B} {d : Decomposition A} {d' : Decomposition B}
    (h : IsEmbDecomp f d d') (side : Dir) (cut : Nat) :
    oscillationPoint d' side cut = oscillationPoint d side cut :=
  CenterTransport.oscillation h.stepsEq h.originEq h.centersEq side cut

/-- 成对保序嵌入分解下，确认版震荡买/卖点逐切点不变。 -/
theorem isConfirmedOscillation_of_isEmbDecomp {A B : Type u} [LinearOrder A] [LinearOrder B]
    {f : OrderEmb A B} {d : Decomposition A} {d' : Decomposition B}
    (h : IsEmbDecomp f d d') (cut : Nat) :
    isConfirmedOscillationBuy d' cut = isConfirmedOscillationBuy d cut ∧
    isConfirmedOscillationSell d' cut = isConfirmedOscillationSell d cut :=
  CenterTransport.confirmed h.stepsEq h.originEq h.centersEq cut

private theorem classifyTrend_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    (f : OrderEmb A B) {xs : List (Seg A)} {xs' : List (Seg B)}
    (b : Finished xs) (b' : Finished xs')
    (hcs : b'.centers = b.centers.map (centerMapEmb f)) :
    classifyTrend b' = classifyTrend b :=
  CenterTransport.trend f b b' hcs

/-- 成对保序嵌入分解下，在对应保序力度判定 `hj` 配合时，一类点 `firstPoint` 逐切点不变。 -/
theorem firstPoint_of_isEmbDecomp {A B : Type u} [LinearOrder A] [LinearOrder B]
    {f : OrderEmb A B} {d : Decomposition A} {d' : Decomposition B}
    (h : IsEmbDecomp f d d') {jA : StrengthJudge A} {jB : StrengthJudge B}
    (hj : ∀ z i k, jB d' (centerMapEmb f z) i k = jA d z i k)
    (side : Dir) (cut : Nat) :
    firstPoint d' jB side cut = firstPoint d jA side cut :=
  CenterTransport.first h.stepsEq h.originEq h.centersEq h.completedEq h.closingEq
    hj side cut

/-- 成对保序嵌入分解下，在对应保序力度判定 `hj` 配合时，二类点强弱分级 `secondStrength?` 逐切点不变（宇宙 0）。 -/
theorem secondStrength?_of_isEmbDecomp {A B : Type} [LinearOrder A] [LinearOrder B]
    {f : OrderEmb A B} {d : Decomposition A} {d' : Decomposition B}
    (h : IsEmbDecomp f d d') {jA : StrengthJudge A} {jB : StrengthJudge B}
    (hj : ∀ z i k, jB d' (centerMapEmb f z) i k = jA d z i k)
    (side : Dir) (cut : Nat) :
    secondStrength? d' jB side cut = secondStrength? d jA side cut :=
  CenterTransport.second h.stepsEq h.originEq h.centersEq h.completedEq h.closingEq
    hj side cut

/-! ## `OrderEmb` 与 `StrictAnti` 导出结构同构与对偶同构主定理 -/

/-- **保序嵌入结构同构主定理**：对任意满足主线 `InterfaceLaws` 的块规则 `r` 与严格保序嵌入 `f`，
原段列 `xs` 与像段列 `xs.map (Seg.mapEmb f)` 满足完整的深度 0 结构同构 `StructIso`。 -/
theorem structIso_of_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    {r : BlockRule.{u}} (hlaws : InterfaceLaws r) (f : OrderEmb A B) (xs : List (Seg A)) :
    StructIso r xs (xs.map (Seg.mapEmb f)) :=
  ChanLab.Signal.structIso_of_mapEmb hlaws f xs

/-- **保序嵌入整塔结构同构主定理**。 -/
theorem towerStructIso_of_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    {r : BlockRule.{u}} (hlaws : InterfaceLaws r) (dir : CoarseDirPolicy)
    (f : OrderEmb A B) (base : AltSeq A) :
    TowerStructIso r dir base (base.mapEmb f) :=
  ChanLab.Signal.towerStructIso_of_mapEmb hlaws dir f base

/-- **镜像对偶结构对偶同构主定理**：`xs` 与 `xs.map dualSeg` 满足 `StructDualIso`（买点对卖点）。 -/
theorem structDualIso_of_dual {A : Type u} [LinearOrder A]
    {r : BlockRule.{u}} (hlaws : InterfaceLaws r) (xs : List (Seg A)) :
    StructDualIso r xs (xs.map dualSeg) :=
  ChanLab.Signal.structDualIso_of_dual hlaws xs

/-- **严格单调减变换结构对偶同构主定理**：任意严格单调减映射 `g : A → B` 使 `xs` 与
`xs.map (segMapAnti g hg)` 满足 `StructDualIso`（切点、中枢下标、阶段相同，买点对卖点）。 -/
theorem structDualIso_of_mapAnti {A B : Type u} [LinearOrder A] [LinearOrder B]
    {r : BlockRule.{u}} (hlaws : InterfaceLaws r)
    (g : A → B) (hg : StrictAnti g) (xs : List (Seg A)) :
    StructDualIso r xs (xs.map (segMapAnti g hg)) :=
  ChanLab.Signal.structDualIso_of_mapAnti hlaws g hg xs

/-- **严格单调减变换整塔结构对偶同构主定理**。 -/
theorem towerStructDualIso_of_mapAnti {A B : Type u} [LinearOrder A] [LinearOrder B]
    {r : BlockRule.{u}} (hlaws : InterfaceLaws r) (dir : CoarseDirPolicy)
    (g : A → B) (hg : StrictAnti g) (base : AltSeq A) :
    TowerStructDualIso r dir base (altSeqMapAnti g hg base) :=
  ChanLab.Signal.towerStructDualIso_of_mapAnti hlaws dir g hg base

/-- 宇宙提升辅助嵌入：将 `Fin m` 提升到任意宇宙 `ULift.{u} (Fin m)` 的保序嵌入。 -/
private def embULift {A : Type u} [LinearOrder A] {m : Nat} (f : OrderEmb (Fin m) A) :
    OrderEmb (ULift.{u} (Fin m)) A :=
  ⟨fun x => f.apply x.down, fun a b => f.le_iff a.down b.down⟩

private def segULift {m : Nat} (s : Seg (Fin m)) : Seg (ULift.{u} (Fin m)) :=
  ⟨s.dir, ⟨ULift.up s.range.lo, ULift.up s.range.hi, s.range.ordered⟩, s.source,
    ULift.up s.entry, ULift.up s.exit, s.entryInside, s.exitInside⟩

private theorem map_segULift_emb {A : Type u} [LinearOrder A] {m : Nat}
    (f : OrderEmb (Fin m) A) (cs : List (Seg (Fin m))) :
    (cs.map (segULift.{u})).map (Seg.mapEmb (embULift f)) = cs.map (Seg.mapEmb f) :=
  CenterTransport.map_segULift_emb f cs

/-- **原 P4 主定理（序型相同蕴含结构同构）**：在任意宇宙 `u` 与任意满足 `InterfaceLaws` 的规则 `r` 下，
若两条段列端点序型相同（`SameSegOrderType xs ys`），则它们在全部切点、中枢、阶段与纯序买卖点上完全同构。 -/
theorem structIso_of_sameSegOrderType {A B : Type u} [LinearOrder A] [LinearOrder B]
    {r : BlockRule.{u}} (hlaws : InterfaceLaws r)
    {xs : List (Seg A)} {ys : List (Seg B)} (h : SameSegOrderType xs ys) :
    StructIso r xs ys :=
  ChanLab.Signal.structIso_of_sameSegOrderType hlaws h

/-- **整塔版（序型相同蕴含整塔结构同构）**：两条交替段列 `AltSeq` 若端点序型相同，则整塔切点 `canonicalCuts` 也相同。 -/
theorem towerStructIso_of_sameSegOrderType {A B : Type u} [LinearOrder A] [LinearOrder B]
    {r : BlockRule.{u}} (hlaws : InterfaceLaws r) (dir : CoarseDirPolicy)
    {xs : AltSeq A} {ys : AltSeq B} (h : SameSegOrderType xs.items ys.items) :
    TowerStructIso r dir xs ys :=
  ChanLab.Signal.towerStructIso_of_sameSegOrderType hlaws dir h

/-- 默认九段规则实例推论：序型相同蕴含默认九段规则整塔结构同构。 -/
theorem towerStructIso_carry_default_of_sameSegOrderType {A B : Type u}
    [LinearOrder A] [LinearOrder B] (dir : CoarseDirPolicy)
    {xs : AltSeq A} {ys : AltSeq B} (h : SameSegOrderType xs.items ys.items) :
    TowerStructIso RRule dir xs ys :=
  ChanLab.Signal.towerStructIso_carry_default_of_sameSegOrderType dir h

end

end ChanLab.Option.Ratio
