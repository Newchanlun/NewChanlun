module

public import ChanLab.Proved.Base.SegmentCertificate.PenWindow
public import ChanLab.Proved.Base.OrderInvariance

/-! 用原笔候选的有限价档核对段表。模型与目标可以使用不同的线性序价域。 -/

@[expose] public section

namespace ChanLab.Base.SegmentCertificate
open Chan.Defs Chan.Defs.Base Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Order
open ChanLab.Base.QueryCertificate
variable {I P : Type} [LinearOrder P]

def barSlots (k : Key I) : List (Slot I) := [(.lo,k.lo),(.hi,k.hi)]
def pivotSlots (p : Pivot I) := barSlots p.left ++ barSlots p.middle ++ barSlots p.right

/-- 只从实际扫描候选三根窗生成。每档一个源键；相等价只取一名代表。 -/
def representatives (t : I → Bar P) (ks : List (Pivot I)) : List (Slot I) :=
  let ss := ks.flatMap pivotSlots
  let vs := ((ss.map (slotPrice t)).eraseDups).mergeSort (· ≤ ·)
  vs.filterMap fun v => ss.find? fun s => slotPrice t s == v

structure RankTicket (I : Type) where
  reps : List (Slot I)
  model : List (LocalFractal (Fin reps.length))

def rank? (t : I → Bar P) (ss : List (Slot I)) (s : Slot I) : Option (Fin ss.length) :=
  (List.finRange ss.length).find? fun i => slotPrice t (ss.get i) == slotPrice t s

def rankBar (t : I → Bar P) (ss : List (Slot I)) (k : Key I) :
    Option (MergedBar (Fin ss.length)) := do
  let l ← rank? t ss (.lo,k.lo)
  let h ← rank? t ss (.hi,k.hi)
  if w : l ≤ h then return ⟨⟨l,h,w⟩,k.span,k.lowAt,k.highAt⟩ else none

def rankPivot (t : I → Bar P) (ss : List (Slot I)) (k : Pivot I) :
    Option (LocalFractal (Fin ss.length)) := do
  let a ← rankBar t ss k.left
  let b ← rankBar t ss k.middle
  let c ← rankBar t ss k.right
  if h : classifyTriple a.range b.range c.range =
      some (match k.kind with | .top => .top | .bottom => .bottom) then
    return ⟨k.first,a,b,c,k.kind,h⟩ else none

def draft (t : I → Bar P) (ks : List (Pivot I)) : Option (RankTicket I) := do
  let ss := representatives t ks
  let fs ← ks.mapM (rankPivot t ss)
  return ⟨ss,fs⟩

def Increasing (t : I → Bar P) (ss : List (Slot I)) : Prop :=
  ss.IsChain (fun a b => slotPrice t a < slotPrice t b)
instance (t : I → Bar P) (ss : List (Slot I)) : Decidable (Increasing t ss) :=
  inferInstanceAs (Decidable (ss.IsChain _))

def ladder (t : I → Bar P) (ss : List (Slot I)) (h : Increasing t ss) :
    OrderEmb (Fin ss.length) P :=
  letI : Trans (fun a b : Slot I => slotPrice t a < slotPrice t b) (fun a b => slotPrice t a < slotPrice t b)
      (fun a b => slotPrice t a < slotPrice t b) := ⟨lt_trans⟩
  .strict (fun i => slotPrice t (ss.get i)) (fun i j hij => List.pairwise_iff_get.mp h.pairwise i j hij)

def within [DecidableEq I] (z : RankTicket I) (ks : List (Pivot I)) :=
  z.reps.all (fun s => (ks.flatMap pivotSlots).contains s)

/-- 模型只读候选三根的价槽；每一档都得由目标自己的报价实现。 -/
def rankEmbedding? (p : InitIncludePolicy) (r : PenRule) (xs : List (Bar P)) (pen : Receipt xs.length)
    (z : RankTicket (Fin xs.length)) : Option (OrderEmb (Fin z.reps.length) P) := do
  let ks ← penKeys? p r xs pen
  guard (within z ks)
  let fs ← ks.mapM (restorePivot xs.get)
  if h : Increasing xs.get z.reps then
    let e := ladder xs.get z.reps h
    if fs = z.model.map (mapLocalFractal e) then some e else none
  else none

def issueRanks (p : InitIncludePolicy) (r : PenRule) (xs : List (Bar P)) (pen : Receipt xs.length)
    : Option (RankTicket (Fin xs.length)) := do
  let ks ← penKeys? p r xs pen
  let z ← draft xs.get ks
  if (rankEmbedding? p r xs pen z).isSome then some z else none

theorem rankEmbedding_sound (p : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy)
    (xs : List (Bar P)) (pen : Receipt xs.length) (z : RankTicket (Fin xs.length))
    {f : OrderEmb (Fin z.reps.length) P} (ok : rankEmbedding? p r xs pen z = some f) :
    parsePens r (klineNormalize p xs) tie = (assemble z.model).map (mapPen f) := by
  have connect_map {A B : Type} [LinearOrder A] [LinearOrder B] (f : OrderEmb A B)
      (a : RetainedFractal A) (bs : List (LocalFractal A)) :
      connectPivots (mapRetainedFractal f a) (bs.map (mapLocalFractal f)) =
        (connectPivots a bs).map (mapPen f) := by
    induction bs generalizing a with
    | nil => rfl
    | cons b bs ih =>
      unfold connectPivots
      simp only [List.map_cons]
      by_cases h : a.pivot.kind ≠ b.kind ∧ a.pivot.first + 3 ≤ b.first
      · have h' : (mapRetainedFractal f a).pivot.kind ≠ (mapLocalFractal f b).kind ∧
            (mapRetainedFractal f a).pivot.first + 3 ≤ (mapLocalFractal f b).first := h
        rw [dite_eq_left h', dite_eq_left h]
        simp only [List.map_cons]; congr 1
        exact ih ⟨b,some a.pivot,by simpa using h⟩
      · have h' : ¬ ((mapRetainedFractal f a).pivot.kind ≠ (mapLocalFractal f b).kind ∧
            (mapRetainedFractal f a).pivot.first + 3 ≤ (mapLocalFractal f b).first) := h
        rw [dite_eq_right h', dite_eq_right h]; rfl

  have assemble_map {A B : Type} [LinearOrder A] [LinearOrder B] (f : OrderEmb A B)
      (fs : List (LocalFractal A)) :
      assemble (fs.map (mapLocalFractal f)) = (assemble fs).map (mapPen f) := by
    cases fs with
    | nil => rfl
    | cons a as => exact connect_map f ⟨a,none,by simp⟩ as

  unfold rankEmbedding? at ok
  cases hk : penKeys? p r xs pen with
  | none => simp [hk] at ok
  | some ks =>
    have hf := restore_list_correct (penKeys_fit p r tie xs hk).1
    cases keys : within z ks with
    | false => simp [hk,keys,guard] at ok
    | true =>
      by_cases hh : Increasing xs.get z.reps
      · let e := ladder xs.get z.reps hh
        have el : ladder xs.get z.reps hh = e := rfl
        by_cases hm : penPivots r (klineNormalize p xs) tie = z.model.map (mapLocalFractal e)
        · have he : e = f := by simpa [hk,keys,guard,hf,hh,el,hm] using ok
          rw [← he]
          change assemble (penPivots r (klineNormalize p xs) tie) = _
          rw [hm,assemble_map]
        · simp [hk,keys,guard,hf,hh,el,hm] at ok
      · simp [hk,guard,hh] at ok

end ChanLab.Base.SegmentCertificate
