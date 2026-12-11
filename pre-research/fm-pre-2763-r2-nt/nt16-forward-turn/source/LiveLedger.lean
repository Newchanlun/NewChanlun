import StableStage
namespace Forward
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.CanonicalTower ChanLab.Signal ChanLab.Tower Reversal
set_option maxHeartbeats 0
set_option maxRecDepth 200000

def pairIn {xs : List (Seg ℚ)} (bs : List (Finished xs)) : Prop :=
  ∃ l r more, bs = l :: r :: more ∧
    (l.first,l.stop,r.first,r.stop) = (0,8,8,16) ∧
    l.centers = a.centers ∧ r.centers = b.centers ∧
    classifyTrend l = some .downtrend ∧ classifyTrend r = some .uptrend

theorem classEq {xs ys : List (Seg ℚ)} {l : Finished xs} {r : Finished ys} (h : l.centers = r.centers) :
    classifyTrend l = classifyTrend r := by unfold classifyTrend; rw [h]

theorem oldWindows : greedyCenters pol d1.steps 0 8 = a.centers ∧ greedyCenters pol d1.steps 8 16 = b.centers := by decide +kernel
theorem bookPair {xs : List (Seg ℚ)} {marks : List Nat} {origin : Nat} (hp : d1.steps <+: xs)
    (hm : [0,8,16] <+: marks) (L : StageLedger R 1 xs marks)
    (h : certifyStage pol R 1 origin xs marks = some L) : pairIn L.completed := by
  obtain ⟨ms,rfl⟩ := hm
  unfold certifyStage at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  let h0 : 8 ≤ d1.steps.length := by decide +kernel
  let h1 : 16 ≤ d1.steps.length := by decide +kernel
  let left := mkFinished pol xs 0 8 ⟨by decide,h0.trans hp.length_le⟩
  let right := mkFinished pol xs 8 16 ⟨by decide,h1.trans hp.length_le⟩
  have hl : left.centers = a.centers := (greedyPre hp pol 0 8 h0).trans oldWindows.1
  have hr : right.centers = b.centers := (greedyPre hp pol 8 16 h1).trans oldWindows.2
  refine ⟨left,right,_,rfl,rfl,hl,hr,(classEq hl).trans ?_,(classEq hr).trans ?_⟩
  · exact congrArg Prod.fst adjacent.2.2.1
  · exact congrArg Prod.snd adjacent.2.2.1

/-- 与 T 的取账分支同步选 stage.raw；不对无该层的塔补坐标。 -/
def rawAt {base' : AltSeq ℚ} (w : LevelTower R dir base') (m k : Nat) : Option Nat :=
  w.stages?.bind fun (ls,top) =>
    (if m == ls.length then some (top,[0]) else ls[m]?).bind fun q => q.1.raw[k]?

/-- 深度一的同一来源坐标；前两完成块、两份完整枢列、类别和两个确认边界都实读。 -/
def retains (base' : AltSeq ℚ) (p : Nat) (o : Nat) : Prop :=
  ∃ (w : LevelTower R dir base') (d : Decomposition ℚ),
    canonicalTower? R dir base' = some w ∧ decompAtDepth? pol R dir 1 o base' = some d ∧
    d.origin = o ∧ rawAt w 1 8 = some p ∧ rawAt w 1 16 = some 141 ∧
    [8,16] <+: confirmedRow R 1 d.steps ∧ pairIn d.ledger.completed

theorem actualLater {base' : AltSeq ℚ} (hp : base.items <+: base'.items) :
    retains base' 71 0 ∧ ∀ (o : Nat) (d : Decomposition ℚ),
      decompAtDepth? pol R dir 1 o base' = some d → retains base' 71 o := by
  obtain ⟨w,s,marks,z,rest,top,hw,hs,pi,pr,hm,hc,hp'⟩ := stageOne hp
  have pick : (1 == (z :: (s,marks) :: rest).length) = false := by simp
  have coord1 (k : Nat) : rawAt w 1 k = s.raw[k]? := by simp [rawAt,hs]
  have ra : rawAt w 1 8 = some 71 := (coord1 8).trans ((getElem?_of_prefix pr (by decide : 8 < row.length)).symm.trans (by decide +kernel))
  have rb : rawAt w 1 16 = some 141 := (coord1 16).trans ((getElem?_of_prefix pr (by decide : 16 < row.length)).symm.trans (by decide +kernel))
  let make (L : StageLedger R 1 s.items marks) : Decomposition ℚ :=
    ⟨1,R,s.items,marks,L,w.closingDir? 1,fun h => by contradiction⟩
  have parsed (o : Nat) : decompAtDepth? pol R dir 1 o base' =
      (certifyStage pol R 1 o s.items marks).map make := by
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
        cases h : certifyStage pol R 1 o s.items marks <;> rfl
  have read (o : Nat) (L : StageLedger R 1 s.items marks) (hl : certifyStage pol R 1 o s.items marks = some L) :
      retains base' 71 o := by
    refine ⟨w,make L,hw,?_,?_,ra,rb,hc,bookPair pi hp' L hl⟩
    · rw [parsed,hl]; rfl
    · unfold certifyStage at hl
      repeat' first | split at hl | contradiction
      cases hl; rfl
  constructor
  · have ok : (certifyStage pol R 1 0 s.items marks).isSome := by
      rw [hm]; exact certifyStage_isSome_of_walk pol R carry_det 1 0 s.items (Nat.zero_le _)
    obtain ⟨L,hL⟩ := Option.isSome_iff_exists.mp ok
    exact read 0 L hL
  · intro o d hd
    rw [parsed] at hd
    cases hL : certifyStage pol R 1 o s.items marks with
    | none => simp [hL] at hd
    | some L => exact read o L hL
end Forward
