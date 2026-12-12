module

public import ChanLab.Proved.Signal.StructIso.Core
public import ChanLab.Proved.Signal.StructIso.Readout
import Chan.Proofs.CenterBasics
import Chan.Proofs.CenterBasicsDual
import Chan.Proofs.DirectionReadersStructure
import Chan.Proofs.DirectionReadersDefs

/-! # 从纯序读数到段列与整塔同构（#2770） -/

namespace ChanLab.Signal

open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Center
open Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws Chan.Proofs.SymmetryBasics
open Chan.Proofs.DirectionReadersStructure Chan.Proofs.SignalBasics
open Chan.Proofs.SecondPointCandidatesMirror
open ChanLab.Tower

universe u

public section

-- 用全名调用以下八个定理，旧入口下同时打开 Signal 与比价命名空间仍只解析旧短名。
open CenterTransport

/-- **保序嵌入结构同构主定理**：对任意满足主线 `InterfaceLaws` 的块规则 `r` 与严格保序嵌入 `f`，
原段列 `xs` 与像段列 `xs.map (Seg.mapEmb f)` 满足完整的深度 0 结构同构 `StructIso`。 -/
protected theorem structIso_of_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    {r : BlockRule.{u}} (hlaws : InterfaceLaws r) (f : OrderEmb A B) (xs : List (Seg A)) :
    StructIso r xs (xs.map (Seg.mapEmb f)) := by
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [List.getElem?_map, Option.map_map]
    rfl
  · intro k past i; exact (walkRow_mapEmb hlaws k f xs past i).symm
  · intro k; exact (confirmedRow_mapEmb hlaws k f xs).symm
  · intro s j; rw [window?_mapEmb, Option.isSome_map]
  · intro pol pos hi
    rw [CenterTransport.mapCenters, List.map_map]
    congr 1; funext z
    simp [centerMapEmb_start, centerMapEmb_stop]
  · intro pol origin
    have h := CenterTransport.mapZero pol hlaws f origin xs
      (result := fun d e => e.depth = d.depth ∧ e.steps = d.steps.map (Seg.mapEmb f) ∧
        e.origin = d.origin ∧ e.ledger.centers = d.ledger.centers.map (centerMapEmb f))
      (fun hd hs _ ho hc _ _ => ⟨hd, hs, ho, hc⟩)
    cases h1 : decompAtDepth0? pol r origin xs with
    | none =>
      cases h2 : decompAtDepth0? pol r origin (xs.map (Seg.mapEmb f)) with
      | none => trivial
      | some _ => simp only [h1, h2] at h
    | some d1 =>
      cases h2 : decompAtDepth0? pol r origin (xs.map (Seg.mapEmb f)) with
      | none => simp only [h1, h2] at h
      | some d2 =>
        simp only [h1, h2] at h
        obtain ⟨hd, hs, ho, hc⟩ := h
        intro cut side
        have hosc := CenterTransport.confirmed hs ho hc cut
        refine ⟨(CenterTransport.phase hs ho hc cut).symm,
          (CenterTransport.geometry hs ho hc side cut).symm,
          (CenterTransport.third hs ho hc side cut).symm,
          ?_, ?_, ?_, ?_,
          (CenterTransport.oscillation hs ho hc side cut).symm,
          (CenterTransport.oscillation hs ho hc .up cut).symm,
          (CenterTransport.oscillation hs ho hc .down cut).symm,
          hosc.1.symm, hosc.2.symm⟩
        · unfold isThirdBuy; rw [hd, CenterTransport.third hs ho hc .up cut]
        · unfold isThirdSell; rw [hd, CenterTransport.third hs ho hc .down cut]
        · unfold isPseudoThirdBuy; rw [hd, CenterTransport.third hs ho hc .up cut]
        · unfold isPseudoThirdSell; rw [hd, CenterTransport.third hs ho hc .down cut]

/-- **保序嵌入整塔结构同构主定理**。 -/
protected theorem towerStructIso_of_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    {r : BlockRule.{u}} (hlaws : InterfaceLaws r) (dir : CoarseDirPolicy)
    (f : OrderEmb A B) (base : AltSeq A) :
    TowerStructIso r dir base (base.mapEmb f) :=
  ⟨ChanLab.Signal.structIso_of_mapEmb hlaws f base.items, (canonicalCuts_mapEmb hlaws dir f base).symm⟩

/-- **镜像对偶结构对偶同构主定理**：`xs` 与 `xs.map dualSeg` 满足 `StructDualIso`（买点对卖点）。 -/
protected theorem structDualIso_of_dual {A : Type u} [LinearOrder A]
    {r : BlockRule.{u}} (hlaws : InterfaceLaws r) (xs : List (Seg A)) :
    StructDualIso r xs (xs.map dualSeg) := by
  have hrank := fun k => CenterTransport.rankDual hlaws k xs
  have hconf : ∀ k past i j, r.confirmed k (xs.map dualSeg) past i j = r.confirmed k xs past i j := by
    intro k p a b
    have h := hlaws k xs xs ⟨id, fun _ _ => Iff.rfl⟩ p a b
    unfold checkStageInterfaceLaws at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.2.2
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [List.getElem?_map, Option.map_map, Option.map_map]
    rfl
  · intro k past i; exact walkRow_map_invariant dualSeg k xs (hrank k) past i
  · intro k; exact confirmedWalk_map_invariant dualSeg k xs (hrank k) (hconf k) [] 0
  · intro s j; rw [window?_dual, Option.isSome_map]
  · intro pol pos hi
    rw [CenterTransport.dualCenters, List.map_map]
    congr 1; funext z
    simp [dual_start, dual_stop]
  · intro pol origin
    have h := CenterTransport.dualZero pol hlaws origin xs
    cases h1 : decompAtDepth0? pol r origin xs with
    | none =>
      cases h2 : decompAtDepth0? pol r origin (xs.map dualSeg) with
      | none => trivial
      | some _ => simp only [h1, h2] at h
    | some d1 =>
      cases h2 : decompAtDepth0? pol r origin (xs.map dualSeg) with
      | none => simp only [h1, h2] at h
      | some d2 =>
        simp only [h1, h2] at h
        intro cut side
        have hphase := CenterTransport.dualPhase h cut
        have hoscSide := CenterTransport.dualOscillation h side cut
        have htb := isThirdBuy_mirror h cut
        have hptb := isPseudoThirdBuy_mirror h cut
        have hco := isConfirmedOscillation_mirror h cut
        refine ⟨hphase, thirdGeometry_mirror h side cut, thirdPoint_mirror h side cut,
          htb.1, htb.2, hptb.1, hptb.2, hoscSide, ?_, ?_, hco.1, hco.2⟩
        · exact CenterTransport.dualOscillation h .up cut
        · exact CenterTransport.dualOscillation h .down cut

/-- **严格单调减变换结构对偶同构主定理**：任意严格单调减映射 `g : A → B` 使 `xs` 与
`xs.map (segMapAnti g hg)` 满足 `StructDualIso`（切点、中枢下标、阶段相同，买点对卖点）。 -/
protected theorem structDualIso_of_mapAnti {A B : Type u} [LinearOrder A] [LinearOrder B]
    {r : BlockRule.{u}} (hlaws : InterfaceLaws r)
    (g : A → B) (hg : StrictAnti g) (xs : List (Seg A)) :
    StructDualIso r xs (xs.map (segMapAnti g hg)) := by
  rw [map_segMapAnti_eq g hg xs]
  exact structDualIso_trans_iso (ChanLab.Signal.structDualIso_of_dual hlaws xs)
    (ChanLab.Signal.structIso_of_mapEmb hlaws (embOfAnti g hg) (xs.map dualSeg))

/-- **严格单调减变换整塔结构对偶同构主定理**。 -/
protected theorem towerStructDualIso_of_mapAnti {A B : Type u} [LinearOrder A] [LinearOrder B]
    {r : BlockRule.{u}} (hlaws : InterfaceLaws r) (dir : CoarseDirPolicy)
    (g : A → B) (hg : StrictAnti g) (base : AltSeq A) :
    TowerStructDualIso r dir base (altSeqMapAnti g hg base) := by
  refine ⟨ChanLab.Signal.structDualIso_of_mapAnti hlaws g hg base.items, ?_⟩
  rw [altSeqMapAnti_eq g hg base, canonicalCuts_mapEmb hlaws dir (embOfAnti g hg) (dualAltSeq base),
      canonicalCuts_dual hlaws dir base]

namespace CenterTransport

/-- 宇宙提升辅助嵌入：将 `Fin m` 提升到任意宇宙 `ULift.{u} (Fin m)` 的保序嵌入。 -/
@[expose] def embULift {A : Type u} [LinearOrder A] {m : Nat} (f : OrderEmb (Fin m) A) :
    OrderEmb (ULift.{u} (Fin m)) A :=
  ⟨fun x => f.apply x.down, fun a b => f.le_iff a.down b.down⟩

@[expose] def segULift {m : Nat} (s : Seg (Fin m)) : Seg (ULift.{u} (Fin m)) :=
  ⟨s.dir, ⟨ULift.up s.range.lo, ULift.up s.range.hi, s.range.ordered⟩, s.source,
    ULift.up s.entry, ULift.up s.exit, s.entryInside, s.exitInside⟩

theorem map_segULift_emb {A : Type u} [LinearOrder A] {m : Nat}
    (f : OrderEmb (Fin m) A) (cs : List (Seg (Fin m))) :
    (cs.map (segULift.{u})).map (Seg.mapEmb (embULift f)) = cs.map (Seg.mapEmb f) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro s _
  cases s with | mk d r sp en ex he hx =>
  cases r
  rfl

end CenterTransport

/-- **原 P4 主定理（序型相同蕴含结构同构）**：在任意宇宙 `u` 与任意满足 `InterfaceLaws` 的规则 `r` 下，
若两条段列端点序型相同（`SameSegOrderType xs ys`），则它们在全部切点、中枢、阶段与纯序买卖点上完全同构。 -/
protected theorem structIso_of_sameSegOrderType {A B : Type u} [LinearOrder A] [LinearOrder B]
    {r : BlockRule.{u}} (hlaws : InterfaceLaws r)
    {xs : List (Seg A)} {ys : List (Seg B)} (h : SameSegOrderType xs ys) :
    StructIso r xs ys := by
  obtain ⟨m, _, cs, ⟨f, hf⟩, ⟨g, hg⟩⟩ := common_seg_model.mp h
  let csU : List (Seg (ULift.{u} (Fin m))) := cs.map segULift
  have hfU : csU.map (Seg.mapEmb (embULift f)) = xs := by
    rw [map_segULift_emb]; exact hf
  have hgU : csU.map (Seg.mapEmb (embULift g)) = ys := by
    rw [map_segULift_emb]; exact hg
  have h1 := ChanLab.Signal.structIso_of_mapEmb hlaws (embULift f) csU
  have h2 := ChanLab.Signal.structIso_of_mapEmb hlaws (embULift g) csU
  rw [hfU] at h1
  rw [hgU] at h2
  exact structIso_trans (structIso_symm h1) h2

/-- **整塔版（序型相同蕴含整塔结构同构）**：两条交替段列 `AltSeq` 若端点序型相同，则整塔切点 `canonicalCuts` 也相同。 -/
protected theorem towerStructIso_of_sameSegOrderType {A B : Type u} [LinearOrder A] [LinearOrder B]
    {r : BlockRule.{u}} (hlaws : InterfaceLaws r) (dir : CoarseDirPolicy)
    {xs : AltSeq A} {ys : AltSeq B} (h : SameSegOrderType xs.items ys.items) :
    TowerStructIso r dir xs ys := by
  refine ⟨ChanLab.Signal.structIso_of_sameSegOrderType hlaws h, ?_⟩
  obtain ⟨m, _, cs, ⟨f, hf⟩, ⟨g, hg⟩⟩ := common_seg_model.mp h
  let csU : List (Seg (ULift.{u} (Fin m))) := cs.map segULift
  have hfU : csU.map (Seg.mapEmb (embULift f)) = xs.items := by
    rw [map_segULift_emb]; exact hf
  have hgU : csU.map (Seg.mapEmb (embULift g)) = ys.items := by
    rw [map_segULift_emb]; exact hg
  have halt : csU.IsChain (fun a b => a.dir ≠ b.dir) := by
    have hx := xs.alternating
    rw [← hfU] at hx
    have haux : ∀ (l : List (Seg (ULift.{u} (Fin m)))),
        (l.map (Seg.mapEmb (embULift f))).IsChain (fun a b => a.dir ≠ b.dir) →
        l.IsChain (fun a b => a.dir ≠ b.dir) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a tl ih =>
        cases tl with
        | nil => intro _; simp
        | cons b tl2 =>
          intro hch
          simp only [List.map_cons, List.isChain_cons_cons] at hch ⊢
          exact ⟨hch.1, ih hch.2⟩
    exact haux csU hx
  let baseU : AltSeq (ULift.{u} (Fin m)) := ⟨csU, halt⟩
  have hbx : baseU.mapEmb (embULift f) = xs := by
    cases xs; simp [AltSeq.mapEmb, baseU, hfU]
  have hby : baseU.mapEmb (embULift g) = ys := by
    cases ys; simp [AltSeq.mapEmb, baseU, hgU]
  have hc1 := canonicalCuts_mapEmb hlaws dir (embULift f) baseU
  have hc2 := canonicalCuts_mapEmb hlaws dir (embULift g) baseU
  rw [hbx] at hc1
  rw [hby] at hc2
  exact hc1.trans hc2.symm

/-- 默认九段规则实例推论：序型相同蕴含默认九段规则整塔结构同构。 -/
protected theorem towerStructIso_carry_default_of_sameSegOrderType {A B : Type u}
    [LinearOrder A] [LinearOrder B] (dir : CoarseDirPolicy)
    {xs : AltSeq A} {ys : AltSeq B} (h : SameSegOrderType xs.items ys.items) :
    TowerStructIso RRule dir xs ys :=
  ChanLab.Signal.towerStructIso_of_sameSegOrderType carryNine_default_interfaceLaws dir h

end

end ChanLab.Signal
