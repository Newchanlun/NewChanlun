import Windows
import ChanLab.Proved.Signal.OrderInvariance

namespace QSC
open Chan.Defs Chan.Defs.Base Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Order
open ChanLab.Base QCert
variable {I P Q : Type} [LinearOrder P] [LinearOrder Q]

/-- 指向某一原始拍的某一端；高和低不混用。 -/
abbrev Slot (I : Type) := Side × I
def val (t : I → Bar P) (s : Slot I) := price t s.1 s.2

def barSlots (k : Key I) : List (Slot I) := [(.lo,k.lo),(.hi,k.hi)]
def pivotSlots (p : Pivot I) := barSlots p.left ++ barSlots p.middle ++ barSlots p.right

/-- 只从实际扫描候选三根窗生成。每档一个源键；相等价只取一名代表。 -/
def representatives (t : I → Bar P) (ks : List (Pivot I)) : List (Slot I) :=
  let ss := ks.flatMap pivotSlots
  let vs := ((ss.map (val t)).eraseDups).mergeSort (· ≤ ·)
  vs.filterMap fun v => ss.find? fun s => val t s == v

structure Ticket (I : Type) where
  reps : List (Slot I)
  model : List (LocalFractal (Fin reps.length))

def rank? (t : I → Bar P) (ss : List (Slot I)) (s : Slot I) : Option (Fin ss.length) :=
  (List.finRange ss.length).find? fun i => val t (ss.get i) == val t s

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

def draft (t : I → Bar P) (ks : List (Pivot I)) : Option (Ticket I) := do
  let ss := representatives t ks
  let fs ← ks.mapM (rankPivot t ss)
  return ⟨ss,fs⟩

def Increasing (t : I → Bar P) (ss : List (Slot I)) : Prop :=
  ss.IsChain (fun a b => val t a < val t b)
instance (t : I → Bar P) (ss : List (Slot I)) : Decidable (Increasing t ss) :=
  inferInstanceAs (Decidable (ss.IsChain _))

def ladder (t : I → Bar P) (ss : List (Slot I)) (h : Increasing t ss) :
    OrderEmb (Fin ss.length) P :=
  letI : Trans (fun a b : Slot I => val t a < val t b) (fun a b => val t a < val t b)
      (fun a b => val t a < val t b) := ⟨lt_trans⟩
  .strict (fun i => val t (ss.get i)) (fun i j hij => List.pairwise_iff_get.mp h.pairwise i j hij)

-- 主干对应连接引理为 private。依原生 connectPivots 的两分支重证，不复制段规。
private theorem connect_map (f : OrderEmb P Q) (a : RetainedFractal P) (bs : List (LocalFractal P)) :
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

theorem assemble_map (f : OrderEmb P Q) (fs : List (LocalFractal P)) :
    assemble (fs.map (mapLocalFractal f)) = (assemble fs).map (mapPen f) := by
  cases fs with
  | nil => rfl
  | cons a as => exact connect_map f ⟨a,none,by simp⟩ as

def within [DecidableEq I] (z : Ticket I) (ks : List (Pivot I)) :=
  z.reps.all (fun s => (ks.flatMap pivotSlots).contains s)

/-- 不读取、更不比较目标段表或中枢。后端只做 (1) 相邻代表严格递增；
    (2) 原生候选的结构字段与键位匹配，六个报价端点等于其档位代表。
    前端使用已经证明正确的真笔票。 -/
def validate [DecidableEq I] (t : I → Bar P) (p : InitIncludePolicy) (r : PenRule) (js : List I)
    (log : Prog.Log (Query I)) (z : Ticket I) : Bool := Id.run do
  let some (some ks) := Prog.verify (oracle t) (readyQ p r js) log | return false
  if !(within z ks) then return false
  let some fs := ks.mapM (restorePivot t) | return false
  if h : Increasing t z.reps then
    return decide (fs = z.model.map (mapLocalFractal (ladder t z.reps h)))
  else return false

theorem validate_sound [DecidableEq I] (t : I → Bar P) (p : InitIncludePolicy) (r : PenRule)
    (tie : PenTiePolicy) (js : List I) (log : Prog.Log (Query I)) (z : Ticket I)
    (ok : validate t p r js log z = true) :
    ∃ f : OrderEmb (Fin z.reps.length) P,
      parsePens r (klineNormalize p (js.map t)) tie = (assemble z.model).map (mapPen f) := by
  unfold validate at ok
  cases he : Prog.verify (oracle t) (readyQ p r js) log with
  | none => simp [he] at ok
  | some ps =>
    cases ps with
    | none => simp [he] at ok
    | some ks =>
      have ha := (ready_correct t p r tie js ((Prog.verify_iff _ _ _ _).mp he).2.symm).1
      have hf := restore_list_correct ha
      cases keys : within z ks with
      | false => simp [he,keys] at ok
      | true =>
        by_cases hh : Increasing t z.reps
        · have hm : penPivots r (klineNormalize p (js.map t)) tie =
              z.model.map (mapLocalFractal (ladder t z.reps hh)) := by
            simpa [he,keys,hf,hh] using ok
          refine ⟨ladder t z.reps hh,?_⟩
          change assemble (penPivots r (klineNormalize p (js.map t)) tie) = _
          rw [hm,assemble_map]
        · simp [he,keys,hf,hh] at ok

/-- 出票时先自验，构造器与外部编码不进信任边界。 -/
def issue [DecidableEq I] (t : I → Bar P) (p : InitIncludePolicy) (r : PenRule) (js : List I)
    (log : Prog.Log (Query I)) : Option (Ticket I) := do
  let some ks ← Prog.verify (oracle t) (readyQ p r js) log | none
  let z ← draft t ks
  if validate t p r js log z then some z else none

end QSC
