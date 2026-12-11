module

public import ChanLab.Proved.Base.ClosedTicks
public import Mathlib.Algebra.Order.Ring.Rat

/-! # 报价前缀延长时已封摆不变；只重复末价时整个已封基底不变。 -/

@[expose] public section

namespace ChanLab.Signal.NT16Forward

open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Order

private abbrev Cell (P : Type) [LinearOrder P] := Bar P × Span

private def cell {P : Type} [LinearOrder P] (t : Tick P) : Cell P :=
  (⟨t.price,t.price,le_rfl⟩,⟨t.time,t.time,le_rfl⟩)

variable {P : Type} [LinearOrder P]

private abbrev al (d : Dir) (xs : List (Cell P)) := (alternateRanges d xs).val.items

private theorem alPre {xs ys : List (Cell P)} (h : xs <+: ys) (d : Dir) : al d xs <+: al d ys := by
  obtain ⟨zs,rfl⟩ := h
  induction xs generalizing d with
  | nil => exact List.nil_prefix
  | cons a xs ih =>
    rcases a with ⟨r,s⟩
    exact List.cons_prefix_cons.mpr ⟨rfl,ih d.flip⟩

private theorem alDrop (xs : List (Cell P)) (last : Cell P) (d : Dir) :
    (al d (xs ++ [last])).dropLast = al d xs := by
  induction xs generalizing d with
  | nil => cases last; rfl
  | cons a xs ih =>
    rcases a with ⟨r,s⟩
    have hn : al d.flip (xs ++ [last]) ≠ [] := by
      cases xs with
      | nil => cases last; simp [al,alternateRanges]
      | cons b => cases b; simp [al,alternateRanges]
    simp only [List.cons_append,al,alternateRanges,List.dropLast_cons_of_ne_nil hn]
    exact congrArg _ (ih d.flip)

private def finished (z : Option Dir × List (Cell P)) : List (Seg P) :=
  match z.1 with
  | none => []
  | some d => (al d z.2.reverse).dropLast

private theorem moreWalk (d : Dir) (p c : Cell P) (dir : Option Dir) (rev xs : List (Cell P)) :
    al d rev.reverse <+: finished (priceRuns.walk p c (some d) dir rev xs) := by
  induction xs generalizing p c dir rev with
  | nil => simp [finished,priceRuns.walk,alDrop]
  | cons x xs ih =>
    simp only [priceRuns.walk]
    split
    · apply ih
    · split
      · exact (alPre (by simp) d).trans (ih _ _ _ (c::rev))
      · apply ih

private theorem appendWalk (p c : Cell P) (first dir : Option Dir) (rev xs ys : List (Cell P)) :
    finished (priceRuns.walk p c first dir rev xs) <+:
      finished (priceRuns.walk p c first dir rev (xs ++ ys)) := by
  induction xs generalizing p c first dir rev with
  | nil =>
    cases first with
    | none => exact List.nil_prefix
    | some d => simpa [priceRuns.walk,finished,alDrop] using moreWalk d p c dir rev ys
  | cons x xs ih =>
    simp only [List.cons_append,priceRuns.walk]
    split
    · apply ih
    · split <;> apply ih

private theorem runsPre {xs ys : List (Cell P)} (hp : xs <+: ys) :
    (priceRuns xs).items.dropLast <+: (priceRuns ys).items.dropLast := by
  obtain ⟨zs,rfl⟩ := hp
  cases xs with
  | nil => exact List.nil_prefix
  | cons a xs =>
    have go (s : List (Cell P)) :
        (priceRuns (a::s)).items.dropLast = finished (priceRuns.walk a a none none [] s) := by
      simp only [priceRuns]
      cases h : priceRuns.walk a a none none [] s with
      | mk f list => cases f <;> rfl
    simpa only [List.cons_append,go] using appendWalk a a none none [] xs zs

/-- 追加严格递增时标的逐笔报价，保留完整的旧封摆，包括价格、来源与方向。 -/

theorem closedPrefix {ts us : (tickBase (P := P)).Input} (h : ts.val <+: us.val) :
    (ChanLab.Base.closedTickBase ts).items <+: (ChanLab.Base.closedTickBase us).items :=
  runsPre (h.map cell)

def stamps (ps : List ℚ) : List (Tick ℚ) := ps.zipIdx.map fun (v,i) => ⟨i,v⟩

theorem timeOrder (ps : List ℚ) : (stamps ps).IsChain (fun a b => a.time < b.time) := by
  apply List.isChain_iff_getElem.mpr
  intro i hi
  simp [stamps,List.getElem_zipIdx]

def extract (ps : List ℚ) := ChanLab.Base.closedTickBase ⟨stamps ps,timeOrder ps⟩

theorem extractPre {ps qs : List ℚ} (hp : ps <+: qs) : (extract ps).items <+: (extract qs).items := by
  apply closedPrefix (ts:=⟨stamps ps,timeOrder ps⟩) (us:=⟨stamps qs,timeOrder qs⟩)
  obtain ⟨rest,rfl⟩ := hp
  simp [stamps,List.zipIdx_append]

private theorem doneVal (p c : Cell ℚ) (f dir : Option Dir) (rev : List (Cell ℚ)) :
    finished (priceRuns.walk p c f dir rev []) = (f.map (fun d => al d rev.reverse)).getD [] := by
  cases f <;> simp [finished,priceRuns.walk,alDrop]

private theorem flatWalk (ys : List (Cell ℚ)) (p c : Cell ℚ) (f dir : Option Dir) (rev : List (Cell ℚ))
    (h : ∀ y ∈ ys, y.1 = p.1) :
    finished (priceRuns.walk p c f dir rev ys) = (f.map (fun d => al d rev.reverse)).getD [] := by
  induction ys generalizing p c with
  | nil => exact doneVal _ _ _ _ _
  | cons y ys ih =>
    have hy := h y List.mem_cons_self
    have quiet : rangeStep p.1 y.1 = none := by simp [rangeStep,hy,Bar.strictUp,Bar.strictDown]
    simp only [priceRuns.walk,quiet]
    exact ih _ _ (fun q hq => (h q (List.mem_cons_of_mem _ hq)).trans hy.symm)

private theorem afterLast (xs : List (Cell ℚ)) (last : Cell ℚ) (ys : List (Cell ℚ))
    (h : ∀ y ∈ ys, y.1 = last.1) (p c : Cell ℚ) (f dir : Option Dir) (rev : List (Cell ℚ)) :
    finished (priceRuns.walk p c f dir rev (xs ++ last :: ys)) =
      finished (priceRuns.walk p c f dir rev (xs ++ [last])) := by
  induction xs generalizing p c f dir rev with
  | nil =>
    simp only [List.nil_append]
    conv_lhs => rw [priceRuns.walk]
    conv_rhs => rw [priceRuns.walk]
    split <;> (try split) <;> rw [doneVal] <;> exact flatWalk _ _ _ _ _ _ h
  | cons q qs ih =>
    simp only [List.cons_append,priceRuns.walk]
    split <;> (try split) <;> apply ih

private theorem consRuns (a : Cell ℚ) (s : List (Cell ℚ)) :
    (priceRuns (a :: s)).items.dropLast = finished (priceRuns.walk a a none none [] s) := by
  simp only [priceRuns]; cases h : priceRuns.walk a a none none [] s with
  | mk f rest => cases f <;> rfl

private theorem quietRuns (xs : List (Cell ℚ)) (last : Cell ℚ) (ys : List (Cell ℚ))
    (h : ∀ y ∈ ys, y.1 = last.1) :
    (priceRuns (xs ++ last :: ys)).items.dropLast = (priceRuns (xs ++ [last])).items.dropLast := by
  cases xs with
  | nil => simpa only [List.nil_append,consRuns,doneVal] using flatWalk ys last last none none [] h
  | cons q qs => simpa only [List.cons_append,consRuns] using afterLast qs last ys h q q none none []

private def cells (ps : List ℚ) (start : Nat) := (ps.zipIdx start).map fun (v,i) => cell (⟨i,v⟩ : Tick ℚ)

private theorem cellsAppend (ps qs : List ℚ) (start : Nat) :
    cells (ps ++ qs) start = cells ps start ++ cells qs (start + ps.length) := by
  simp [cells,List.zipIdx_append]

theorem freeze (ps : List ℚ) (last : ℚ) (k : Nat) :
    extract ((ps ++ [last]) ++ List.replicate k last) = extract (ps ++ [last]) := by
  have ext {a b : AltSeq ℚ} (h : a.items = b.items) : a = b := by cases a; cases b; cases h; rfl
  apply ext
  change (priceRuns (((stamps _).map cell))).items.dropLast = (priceRuns (((stamps _).map cell))).items.dropLast
  have cv (v : List ℚ) : (stamps v).map cell = cells v 0 := by simp [stamps,cells,Function.comp_def]
  simp only [cv,List.append_assoc,cellsAppend,List.singleton_append,Nat.zero_add]
  change (priceRuns (cells ps 0 ++ cell ⟨ps.length,last⟩ :: cells (List.replicate k last) (ps.length+1))).items.dropLast =
    (priceRuns (cells ps 0 ++ [cell ⟨ps.length,last⟩])).items.dropLast
  apply quietRuns
  intro y hy
  obtain ⟨⟨v,i⟩,hm,rfl⟩ := List.mem_map.mp hy
  have hv : v ∈ List.replicate k last := by
    simpa using (List.mem_map_of_mem (f:=Prod.fst) hm)
  have eq : v = last := (List.mem_replicate.mp hv).2
  simp [eq,cell]

end ChanLab.Signal.NT16Forward
