import Program
import NDDepth

open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Limits Chan.Proofs.CanonicalTower
open Chan.Proofs.InterfaceLaws ChanLab.Tower
open R2.Whole
open R2.CanonDeep R2.StreamDepth R2.Nested R2.ND R2.Delayed R2.WholeDeep
namespace R2.LivePair

def hist (q : Nat) := prefixOf theTick q
abbrev row (t m h : Nat) := st (spine t) m h
abbrev coords (s : Stage ℚ) := R2.Whole.marks rule 0 s.items

theorem baseAt (m : Nat) : tape (m+2) = row 0 m 1 := by
  have eq := ticks_path (spine 0) (strict21 0) (seam21_ 0) m
  rw [←sameMarket] at eq
  unfold tape Stage.bottom row st
  congr 1
  rw [eq]
  apply List.ext_getElem (by simp [R2.CanonDeep.marks,items])
  intro i _ _; simp [R2.CanonDeep.marks]

theorem itemsPre (t h : Nat) {a b : Nat} (le : a ≤ b) :
    (row t a h).items <+: (row t b h).items := by
  unfold row st items
  dsimp only
  rw [show b=a+(b-a) by omega,vl_join]
  exact List.prefix_append _ _

/-- 默认子确认从不事后向左补界点：切去右边的段，恰留下不超过当前长度的确认界。 -/
theorem marksRestrict {xs ys : List (Seg ℚ)} (pre : xs <+: ys) :
    R2.Whole.marks rule 0 xs = (R2.Whole.marks rule 0 ys).filter (· ≤ xs.length) := by
  let ms := R2.Whole.marks rule 0 (P:=ℚ)
  have step (v : List (Seg ℚ)) (s : Seg ℚ) :
      ms (v++[s]) = ms v ∨ ms (v++[s]) = ms v ++ [v.length+1] := by
    let q := R2.RowZero.scan none v
    have eq (l : List (Seg ℚ)) : R2.RowZero.marksOf (R2.RowZero.scan none l) = ms l :=
      R2.RowZero.correct none _ (by intro L e; contradiction)
    rw [←eq,←eq]
    change R2.RowZero.marksOf ((v++[s]).foldl _ _) = _ ∨ _
    simp only [R2.RowZero.scan,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change R2.RowZero.marksOf (R2.RowZero.feed none q s) = R2.RowZero.marksOf q ∨
      R2.RowZero.marksOf (R2.RowZero.feed none q s) = R2.RowZero.marksOf q ++ [v.length+1]
    have valid : R2.RowZero.Valid v v q := by
      simpa [q,R2.RowZero.scan] using
        R2.RowZero.consume (used:=[]) v (K:=none) (by intro L e; contradiction) (by simp) (R2.RowZero.beginOK v)
    cases p:q.pending with
    | none => left; simp [R2.RowZero.feed,p]
    | some b =>
      obtain ⟨buf,seed⟩ := b
      obtain ⟨x,he,hoff,_⟩ : ∃ x,v=x++buf ∧ q.off=x.length ∧ _ := by simpa [p] using valid.2.2
      unfold R2.RowZero.feed
      simp only [p]
      split
      · right; simp [R2.RowZero.marksOf,hoff,he,Nat.add_assoc]
      · left; rfl
  obtain ⟨tail,rfl⟩ := pre
  change ms xs = (ms (xs++tail)).filter _
  induction tail using List.reverseRecOn with
  | nil =>
    simp only [List.append_nil]
    symm
    apply List.filter_eq_self.mpr
    intro a ha; simpa using (true_bounds rule 0 xs).2 a ha
  | append_singleton v a ih =>
    rw [←List.append_assoc]
    rcases step (xs++v) a with eq|eq
    · rwa [eq]
    · rw [eq,List.filter_append]
      simpa [show ¬xs.length+v.length+1≤xs.length by omega] using ih

theorem healthyRow (t m h : Nat) (hh : 0<h) :
    (result 0 (row t m h)).isSome = true := by
  obtain ⟨_,_,_,ok,_⟩ := (signedRow t (m+1) h 0 hh (by omega)).ledger
  apply possiblePast (itemsPre t h (by omega : m ≤ 21*(m+1)))
  rw [ok]; rfl

theorem healthyEveryQuote (q : Nat) : (result 0 (tape q)).isSome = true := by
  exact possiblePast (s':=tape (q+2)) (closedMono (prefixMono theTick (by omega : q ≤ q+2)))
    (baseAt q ▸ healthyRow 0 q 1 (by decide))

theorem midpoint (t h n : Nat) (hh : 0<h) :
    coords (row t (21*n+10) h) = vlist (2*n+2) cut := by
  have pre := itemsPre t h (by omega : 21*n+10 ≤ 21*(n+1))
  have eq := marksRestrict pre
  rw [conf21 t (n+1) h 0 hh] at eq
  unfold coords
  rw [eq]
  simp only [row,st,items,vl_len]
  unfold bounds
  rw [show 2*(n+1)+1=2*n+2+1 by omega,vl_end,List.filter_append]
  have all : (vlist (2*n+2) cut).filter (· ≤ 21*n+10) = vlist (2*n+2) cut := by
    apply List.filter_eq_self.mpr
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hx
    simp only [vl_len] at hj
    simp only [vl_get,decide_eq_true_eq,cut]
    split <;> omega
  rw [all,show 2*n+2=2*(n+1) by omega,evenCut]
  simp [show ¬21*(n+1)≤21*n+10 by omega]

end R2.LivePair
