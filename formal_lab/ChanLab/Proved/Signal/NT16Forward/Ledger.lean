module

public import ChanLab.Proved.Signal.NT17Reversal
public import ChanLab.Proved.Signal.NT16Forward.Centers
public import Chan.Proofs.CanonicalTowerBase

/-! # 规范塔深度一的真账：起点零必返，任何实返起点保留同一对跌涨块。 -/

@[expose] public section

namespace ChanLab.Signal.NT16Forward

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.InterfaceLaws Chan.Proofs.CanonicalTower ChanLab.Signal ChanLab.Tower ChanLab.Signal.NT17Reversal
set_option maxHeartbeats 0
set_option maxRecDepth 200000

local instance : DecidableEq (Stage ℚ) := fun ⟨x,r⟩ ⟨y,t⟩ =>
  if h : x = y ∧ r = t then isTrue (by rcases h with ⟨rfl,rfl⟩; rfl)
  else isFalse (by rintro ⟨⟩; exact h ⟨rfl,rfl⟩)

def initialStage : Stage ℚ := ⟨depthOne.steps,lowerCuts⟩

theorem initialAscent : (Stage.bottom base).ascend coarseDir (0 :: confirmedRow rule 0 base.items) =
    some (0 :: confirmedRow rule 0 base.items,initialStage) := by decide +kernel

theorem hasBottomConfirmation : confirmedRow rule 0 base.items ≠ [] := by decide +kernel

theorem depthOneConfirmations : confirmedRow rule 1 initialStage.items = [8,16] := adjacent.2.2.2.2.2.2.2.1

/-- 新塔的实际第二个非顶层，与旧塔前 16 段、17 个原始边界及两个确认点逐项相同。 -/

theorem stageOnePrefix {b : AltSeq ℚ} (hp : base.items <+: b.items) :
    ∃ (w : LevelTower rule coarseDir b) (s : Stage ℚ) (marks : List Nat) (z : Stage ℚ × List Nat)
      (rest : List (Stage ℚ × List Nat)) (top : Stage ℚ),
      canonicalTower? rule coarseDir b = some w ∧ w.stages? = some (z :: (s,marks) :: rest,top) ∧
      depthOne.steps <+: s.items ∧ lowerCuts <+: s.raw ∧
      marks = 0 :: walkRow rule 1 s.items [] 0 ∧ [8,16] <+: confirmedRow rule 1 s.items ∧
      [0,8,16] <+: marks := by
  obtain ⟨w,hw,hl,hcuts⟩ := canonicalTower?_isSome rule coarseDir carry_det carry_minThree b
  obtain ⟨u,s,ha,hs,pi,pr⟩ := confirmed_upper_prefix (dir:=coarseDir) carryNine_default_interfaceLaws carry_det hp hasBottomConfirmation
  rw [initialAscent] at ha
  obtain rfl : initialStage = u := congrArg Prod.snd (Option.some.inj ha)
  have hwp := confirmedRow_prefix_walkRow carryNine_default_interfaceLaws carry_det 0 hp
  have ne : walkRow rule 0 b.items [] 0 ≠ [] := by
    intro he; rw [he] at hwp; exact hasBottomConfirmation (List.prefix_nil.mp hwp)
  have first := canonicalCuts_head (dir:=coarseDir) carry_det b ne
  have hh : (confirmedCuts rule coarseDir base)[1]? = some [0,71,141] := by rw [canonical_tower.2.2.2.2]; rfl
  obtain ⟨r1,h1,-⟩ := (confirmedCuts_stable carryNine_default_interfaceLaws carry_det hp 1 hh).1
  rw [←hcuts] at first h1
  obtain ⟨r0,rs,hrows⟩ := List.ne_nil_iff_exists_cons.mp (show w.cuts ≠ [] by intro h; simp [h] at first)
  rw [hrows] at first h1
  simp only [List.getElem?_cons_zero,Option.some.injEq] at first
  subst r0
  cases rs with
  | nil => simp at h1
  | cons r rs =>
    have hr := w.realized
    change (realize coarseDir (Stage.bottom b) w.cuts).isSome = true at hr
    rw [hrows] at hr
    cases ha2 : s.ascend coarseDir r with
    | none => simp [realize,hs,ha2] at hr
    | some v =>
      obtain ⟨marks,up⟩ := v
      cases htail : realize coarseDir up rs with
      | none => simp [realize,hs,ha2,htail] at hr
      | some v =>
        obtain ⟨rest,top⟩ := v
        have hstage : w.stages? = some (((Stage.bottom b,0 :: walkRow rule 0 b.items [] 0) ::
            (s,marks) :: rest),top) := by simp [LevelTower.stages?,hrows,realize,hs,ha2,htail]
        unfold IsLocalCanonical at hl
        rw [hstage] at hl
        have hdet : DeterministicBlocks rule 1 s.items marks = true :=
          List.all_eq_true.mp (Bool.and_eq_true_iff.mp hl).1 ((s,marks),1) (by simp [List.zipIdx_cons])
        obtain ⟨tail,hm,hwalk⟩ := blocks_walk rule 1 s.items hdet
        have hmarks := hm.trans (congrArg (0 :: ·) (walkRow_eq_of_walk rule 1 s.items hwalk).symm)
        have hc := confirmedRow_mono carryNine_default_interfaceLaws carry_det 1 pi
        have hp' := confirmedRow_prefix_walkRow carryNine_default_interfaceLaws carry_det 1 pi
        rw [depthOneConfirmations] at hc hp'
        exact ⟨w,s,marks,_,rest,top,hw,hstage,pi,pr,hmarks,hc,hmarks ▸ List.cons_prefix_cons.mpr ⟨rfl,hp'⟩⟩

def InitialPair {xs : List (Seg ℚ)} (bs : List (Finished xs)) : Prop :=
  ∃ l r more, bs = l :: r :: more ∧
    (l.first,l.stop,r.first,r.stop) = (0,8,8,16) ∧
    l.centers = downBlock.centers ∧ r.centers = upBlock.centers ∧
    classifyTrend l = some .downtrend ∧ classifyTrend r = some .uptrend

theorem classifyOfEqualCenters {xs ys : List (Seg ℚ)} {l : Finished xs} {r : Finished ys} (h : l.centers = r.centers) :
    classifyTrend l = classifyTrend r := by unfold classifyTrend; rw [h]

theorem initialCenters : greedyCenters centerPolicy depthOne.steps 0 8 = downBlock.centers ∧ greedyCenters centerPolicy depthOne.steps 8 16 = upBlock.centers := by decide +kernel

theorem completedPair {xs : List (Seg ℚ)} {marks : List Nat} {origin : Nat} (hp : depthOne.steps <+: xs)
    (hm : [0,8,16] <+: marks) (L : StageLedger rule 1 xs marks)
    (h : certifyStage centerPolicy rule 1 origin xs marks = some L) : InitialPair L.completed := by
  obtain ⟨ms,rfl⟩ := hm
  unfold certifyStage at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  let h0 : 8 ≤ depthOne.steps.length := by decide +kernel
  let h1 : 16 ≤ depthOne.steps.length := by decide +kernel
  let left := mkFinished centerPolicy xs 0 8 ⟨by decide,h0.trans hp.length_le⟩
  let right := mkFinished centerPolicy xs 8 16 ⟨by decide,h1.trans hp.length_le⟩
  have hl : left.centers = downBlock.centers := (greedyCentersPrefix hp centerPolicy 0 8 h0).trans initialCenters.1
  have hr : right.centers = upBlock.centers := (greedyCentersPrefix hp centerPolicy 8 16 h1).trans initialCenters.2
  refine ⟨left,right,_,rfl,rfl,hl,hr,(classifyOfEqualCenters hl).trans ?_,(classifyOfEqualCenters hr).trans ?_⟩
  · exact congrArg Prod.fst adjacent.2.2.2.1
  · exact congrArg Prod.snd adjacent.2.2.2.1

/-- 与 T 的取账分支同步选 stage.raw；不对无该层的塔补坐标。 -/

def rawAt {base' : AltSeq ℚ} (w : LevelTower rule coarseDir base') (m k : Nat) : Option Nat :=
  w.stages?.bind fun (ls,top) =>
    (if m == ls.length then some (top,[0]) else ls[m]?).bind fun q => q.1.raw[k]?

/-- 深度一的同一底摆界；前两完成块、两份完整枢列、类别和两个确认边界都实读。 -/

def Retains (base' : AltSeq ℚ) (p : Nat) (o : Nat) : Prop :=
  ∃ (w : LevelTower rule coarseDir base') (d : Decomposition ℚ),
    canonicalTower? rule coarseDir base' = some w ∧ decompAtDepth? centerPolicy rule coarseDir 1 o base' = some d ∧
    d.origin = o ∧ rawAt w 1 8 = some p ∧ rawAt w 1 16 = some 141 ∧
    [8,16] <+: confirmedRow rule 1 d.steps ∧ InitialPair d.ledger.completed

theorem retainedLedgers {base' : AltSeq ℚ} (hp : base.items <+: base'.items) :
    Retains base' 71 0 ∧ ∀ (o : Nat) (d : Decomposition ℚ),
      decompAtDepth? centerPolicy rule coarseDir 1 o base' = some d → Retains base' 71 o := by
  obtain ⟨w,s,marks,z,rest,top,hw,hs,pi,pr,hm,hc,hp'⟩ := stageOnePrefix hp
  have pick : (1 == (z :: (s,marks) :: rest).length) = false := by simp
  have coord1 (k : Nat) : rawAt w 1 k = s.raw[k]? := by simp [rawAt,hs]
  have ra : rawAt w 1 8 = some 71 := (coord1 8).trans ((getElem?_of_prefix pr (by decide : 8 < lowerCuts.length)).symm.trans (by decide +kernel))
  have rb : rawAt w 1 16 = some 141 := (coord1 16).trans ((getElem?_of_prefix pr (by decide : 16 < lowerCuts.length)).symm.trans (by decide +kernel))
  let make (L : StageLedger rule 1 s.items marks) : Decomposition ℚ :=
    ⟨1,rule,s.items,marks,L,w.closingDir? 1,fun h => by contradiction⟩
  have parsed (o : Nat) : decompAtDepth? centerPolicy rule coarseDir 1 o base' =
      (certifyStage centerPolicy rule 1 o s.items marks).map make := by
    unfold decompAtDepth?
    rw [hw]
    change Decomposition.ofTowerStage? w 1 _ = _
    unfold Decomposition.ofTowerStage?
    split
    · rename_i he; rw [hs] at he; cases he
    · rename_i ls t ht
      rw [hs] at ht; cases ht
      split
      · rename_i he; simp at he
      · rename_i st mr he
        simp only [pick,Bool.false_eq_true,↓reduceIte,List.getElem?_cons_succ,List.getElem?_cons_zero,
          Option.some.injEq,Prod.mk.injEq] at he
        obtain ⟨rfl,rfl⟩ := he
        cases h : certifyStage centerPolicy rule 1 o s.items marks <;> rfl
  have read (o : Nat) (L : StageLedger rule 1 s.items marks) (hl : certifyStage centerPolicy rule 1 o s.items marks = some L) :
      Retains base' 71 o := by
    refine ⟨w,make L,hw,?_,?_,ra,rb,hc,completedPair pi hp' L hl⟩
    · rw [parsed,hl]; rfl
    · unfold certifyStage at hl
      repeat' first | split at hl | contradiction
      cases hl; rfl
  constructor
  · have ok : (certifyStage centerPolicy rule 1 0 s.items marks).isSome := by
      rw [hm]; exact certifyStage_isSome_of_walk centerPolicy rule carry_det 1 0 s.items (Nat.zero_le _)
    obtain ⟨L,hL⟩ := Option.isSome_iff_exists.mp ok
    exact read 0 L hL
  · intro o d hd
    rw [parsed] at hd
    cases hL : certifyStage centerPolicy rule 1 o s.items marks with
    | none => simp [hL] at hd
    | some L => exact read o L hL

def TurnAt (base' : AltSeq ℚ) (m p : Nat) : Prop :=
  ∃ (w : LevelTower rule coarseDir base') (o : Nat) (d : Decomposition ℚ),
    canonicalTower? rule coarseDir base' = some w ∧ decompAtDepth? centerPolicy rule coarseDir m o base' = some d ∧
    ∃ q ∈ d.ledger.completed.zip d.ledger.completed.tail,
      classifyTrend q.1 = some .downtrend ∧ classifyTrend q.2 = some .uptrend ∧
      q.1.stop = q.2.first ∧ q.1.stop ∈ confirmedRow rule m d.steps ∧ q.2.stop ∈ confirmedRow rule m d.steps ∧
      rawAt w m q.1.stop = some p ∧ rawAt w m q.2.first = some p ∧
      ∃ e, rawAt w m q.2.stop = some e ∧ 0 < p ∧ p < e

theorem turnOfRetained {b' : AltSeq ℚ} {o : Nat} (h : Retains b' 71 o) : TurnAt b' 1 71 := by
  obtain ⟨w,d,hw,hd,_,ra,rb,hpre,l,r,rest,hlist,hidx,_,_,hl,hr⟩ := h
  have hi : l.first = 0 ∧ l.stop = 8 ∧ r.first = 8 ∧ r.stop = 16 := by simpa using hidx
  refine ⟨w,o,d,hw,hd,(l,r),?_,hl,hr,hi.2.1.trans hi.2.2.1.symm,?_,?_,?_,?_,141,?_,by decide,by decide⟩
  · rw [hlist]; simp
  · rw [hi.2.1]; exact hpre.mem (by simp)
  · rw [hi.2.2.2]; exact hpre.mem (by simp)
  · rwa [hi.2.1]
  · rwa [hi.2.2.1]
  · rwa [hi.2.2.2]

def BuyAt (base' : AltSeq ℚ) (J : StrengthJudge ℚ) (p : Nat) : Prop :=
  ∃ (w : LevelTower rule coarseDir base') (m o k : Nat) (d : Decomposition ℚ),
    canonicalTower? rule coarseDir base' = some w ∧ decompAtDepth? centerPolicy rule coarseDir m o base' = some d ∧
    rawAt w m k = some p ∧ (firstPoint d J .up k = true ∨ (secondStrength? d J .up k).isSome = true ∨
        thirdPoint d .up k = true)

end ChanLab.Signal.NT16Forward
