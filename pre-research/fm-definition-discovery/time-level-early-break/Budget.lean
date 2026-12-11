import AfterBreak
namespace AfterBreak.Budget
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Level
variable {P : Type} [LinearOrder P]

inductive Watch (P : Type) [LinearOrder P] where
  | start | one (a : Bar P) | two (a b : Bar P) | live (core : Bar P) (left : Nat)
  deriving DecidableEq
inductive Result (α : Type) where | dead | hit | keep (x : α) deriving DecidableEq

def step (w : Watch P) (v : Bar P) : Result (Watch P) :=
  match w with
  | .start => .keep (.one v)
  | .one a => .keep (.two a v)
  | .two a b =>
    let lo := max (max a.lo b.lo) v.lo
    let hi := min (min a.hi b.hi) v.hi
    if h : lo ≤ hi then .keep (.live ⟨lo,hi,h⟩ 6) else .dead
  | .live c k =>
    if overlaps c v then match k with
      | 0 => .hit
      | k+1 => .keep (.live c k)
    else .dead

def detects (w : Watch P) : List (Bar P) → Bool
  | [] => false
  | v::vs => match step w v with
    | .dead => false | .hit => true | .keep w' => detects w' vs

/-- 一个起点的观察器，在该起点恰好取得第十片时才可命中。 -/
private theorem live_detect (c : Bar P) (vs : List (Seg P)) (k : Nat) :
    detects (.live c k) (vs.map Seg.range) =
      decide (k+1 ≤ (vs.takeWhile (fun s => decide (overlaps c s.range))).length) := by
  induction vs generalizing k with
  | nil => simp [detects]
  | cons v vs ih =>
    by_cases h : overlaps c v.range
    · cases k <;> simp [detects,step,h,List.takeWhile,ih]
    · simp [detects,step,h,List.takeWhile]

theorem start_detect (xs : List (Seg P)) :
    detects .start (xs.map Seg.range) = decide (10 ≤ extRun xs 0) := by
  cases xs with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => rfl
    | cons b t =>
      cases t with
      | nil => rfl
      | cons c t =>
        by_cases h : max (max a.range.lo b.range.lo) c.range.lo ≤ min (min a.range.hi b.range.hi) c.range.hi
        · simp [detects,step,h,extRun,Center.seedBounds,live_detect]; omega
        · simp [detects,step,h,extRun,Center.seedBounds]

def anyTen : List (Bar P) → Bool
  | [] => false
  | v::vs => detects .start (v::vs) || anyTen vs

private theorem ext_cons (a : Seg P) (xs : List (Seg P)) (i : Nat) :
    extRun (a::xs) (i+1) = extRun xs i := by simp [extRun]

theorem anyTen_iff (xs : List (Seg P)) : anyTen (xs.map Seg.range) = true ↔
    ∃ i, i < xs.length ∧ 10 ≤ extRun xs i := by
  induction xs with
  | nil => simp [anyTen]
  | cons a xs ih =>
    change (detects .start ((a::xs).map Seg.range) || anyTen (xs.map Seg.range)) = true ↔ _
    rw [Bool.or_eq_true,start_detect,decide_eq_true_eq,ih]
    constructor
    · rintro (hit | ⟨i,hi,hit⟩)
      · exact ⟨0,by simp,hit⟩
      · exact ⟨i+1,by simpa,by rwa [ext_cons]⟩
    · rintro ⟨i,hi,hit⟩
      cases i with
      | zero => exact Or.inl hit
      | succ i => exact Or.inr ⟨i,by simpa using hi,by rwa [ext_cons] at hit⟩

/-- 已有违规就永久置位；活动起点只留两片以内的开头，或核与剩余次数。 -/
abbrev State (P : Type) [LinearOrder P] := Option (List (Watch P))
def keepOn (r : Bar P) (w : Watch P) : Option (Watch P) :=
  match step w r with | .keep w' => some w' | _ => none
def hitsOn (r : Bar P) (w : Watch P) : Bool :=
  match step w r with | .hit => true | _ => false

def push (st : State P) (v : Bar P) : State P := do
  let ws ← st
  let active := .start :: ws
  if active.any (hitsOn v) then none else some (active.filterMap (keepOn v))

def future (st : State P) (vs : List (Bar P)) : Bool :=
  match st with
  | none => true
  | some ws => ws.any (fun w => detects w vs) || anyTen vs

private theorem advance_any (ws : List (Watch P)) (v : Bar P) (vs : List (Bar P)) :
    ws.any (fun w => detects w (v::vs)) =
    (ws.any (hitsOn v) || (ws.filterMap (keepOn v)).any (fun w => detects w vs)) := by
  induction ws with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.any_cons,List.filterMap_cons,ih]
    cases h : step a v <;> simp [keepOn,hitsOn,detects,h,Bool.or_left_comm]

theorem derivative (st : State P) (v : Bar P) (vs : List (Bar P)) :
    future (push st v) vs = future st (v::vs) := by
  cases st with
  | none => rfl
  | some ws =>
    have rhs : future (some ws) (v::vs) = ((Watch.start :: ws).any (fun w => detects w (v::vs)) || anyTen vs) := by
      simp [future,anyTen,Bool.or_left_comm,Bool.or_assoc]
    rw [rhs,advance_any]
    change future (if (Watch.start::ws).any (hitsOn v) then none else some ((Watch.start::ws).filterMap (keepOn v))) vs = _
    cases (Watch.start::ws).any (hitsOn v) <;> rfl

theorem fold_future (st : State P) (xs vs : List (Bar P)) :
    future (xs.foldl push st) vs = future st (xs++vs) := by
  induction xs generalizing st with
  | nil => rfl
  | cons v xs ih => rw [List.foldl_cons,ih,derivative,List.cons_append]

theorem budget_native (xs : List (Seg P)) :
    ((xs.map Seg.range).foldl push (some [])).isSome = blockExtWithin 9 xs := by
  have eq := fold_future (some []) (xs.map Seg.range) []
  have empty (ws : List (Watch P)) : future (some ws) [] = false := by simp [future,detects,anyTen]
  have bad : blockExtWithin 9 xs = false ↔ anyTen (xs.map Seg.range) = true := by
    rw [anyTen_iff]
    simp [blockExtWithin,List.all_eq_false, Nat.lt_iff_add_one_le]
  cases h : (xs.map Seg.range).foldl push (some []) with
  | none =>
    change false = _
    apply Eq.symm
    exact bad.mpr (by simpa [h,future] using eq.symm)
  | some ws =>
    change true = _
    symm
    apply Bool.eq_true_of_not_eq_false
    intro hn
    have contra := bad.mp hn
    rw [h,empty] at eq
    simp [future,contra] at eq
end AfterBreak.Budget
