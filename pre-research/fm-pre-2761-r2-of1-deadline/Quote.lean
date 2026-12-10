import Tower

open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Base
open R2.StreamDepth R2.CanonDeep
namespace FinOF1.Quote
set_option linter.unusedSimpArgs false
variable (f:ℕ ↪o ℕ)
def mo (a:Obs) : Obs := (a.1,Reclock.stamp f a.2)
def mstate (s:State) : State :=
  ⟨mo f s.prev,mo f s.cur,s.first,s.dir,s.rev.map (mo f)⟩
theorem mergeMap (a b:Obs) : mergeO (mo f a) (mo f b) = mo f (mergeO a b) := by
  unfold mergeO mo; simp [Tower.join]
theorem advanceMap (s:State) (a:Obs) : advance (mstate f s) (mo f a)=mstate f (advance s a) := by
  unfold advance
  cases hd:rangeStep s.prev.1 a.1 with
  | none=>simp [mstate,mo,hd,mergeO,Tower.join]
  | some d=>cases ho:s.dir with
    | none=>simp [mstate,mo,hd,ho,mergeO,Tower.join]
    | some o=>by_cases h:o=d <;> simp [mstate,mo,hd,ho,h,mergeO,Tower.join]
theorem foldMap (s:State) (as:List Obs) :
  (as.map (mo f)).foldl advance (mstate f s)=mstate f (as.foldl advance s) := by
  induction as generalizing s with
  | nil=>rfl
  | cons a as ih=>simp [advanceMap,ih]
theorem altMap (d:Dir) (as:List Obs) :
 (alternateRanges d (as.map (mo f))).val.items=(alternateRanges d as).val.items.map (Reclock.ms f) := by
 induction as generalizing d with
 | nil=>rfl
 | cons a as ih=>rcases a with ⟨bar,span⟩; simp [alternateRanges,mo,ih,Reclock.ms]
theorem closedMap (as:List Obs) :
 (closedObs (as.map (mo f))).items=(closedObs as).items.map (Reclock.ms f) := by
 cases as with
 | nil=>rfl
 | cons a as=>
   unfold closedObs
   simp only [List.map_cons]
   have hinit:initial (mo f a)=mstate f (initial a):=rfl
   rw [hinit,foldMap]
   generalize as.foldl advance (initial a)=s
   cases h:s.first <;> simp [mstate,h,←List.map_reverse,altMap]

def curve (A B:ℚ) (H n:Nat) : ℚ := A + (B-A)*(n:ℚ)/(H+1)
theorem curve0 (a b:ℚ) (H:Nat) : curve a b H 0 = a := by simp [curve]
theorem curveEnd (a b:ℚ) (H:Nat) : curve a b H (H+1) = b := by
  have hh:(H:ℚ)+1≠0 := by positivity
  simp [curve,hh]
theorem curveOrder (a b:ℚ) (H:Nat) (h:a≠b) :
 StrictMono (curve a b H) ∨ StrictAnti (curve a b H) := by
 have hh:(0:ℚ)<(H:ℚ)+1:=by positivity
 rcases lt_or_gt_of_ne h with e|e
 · left;intro i j hij
   exact add_lt_add_right (div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_left (by exact_mod_cast hij) (sub_pos.mpr e)) hh) _
 · right;intro i j hij
   exact add_lt_add_right (div_lt_div_of_pos_right
      (mul_lt_mul_of_neg_left (by exact_mod_cast hij) (sub_neg.mpr e)) hh) _

def way (q:Nat→ℚ) := if q 0 < q 1 then Dir.up else Dir.down
theorem dirAll {q:Nat→ℚ} (h:StrictMono q ∨ StrictAnti q) (i j ti tj:Nat) (ij:i<j) :
 rangeStep (point (q i) ti).1 (point (q j) tj).1=some (way q) := by
 rcases h with h|h
 · simp [way,h (by decide : 0<1),point,rangeStep,Bar.strictUp,Bar.strictDown,h ij]
 · simp [way,not_lt.mpr (h (by decide : 0<1)).le,point,rangeStep,Bar.strictUp,Bar.strictDown,
    h ij,not_lt.mpr (h ij).le]
theorem absorb {q:Nat→ℚ} (h:StrictMono q ∨ StrictAnti q) (n t:Nat) :
 mergeO (mergeO (point (q 0) t) (point (q n) (t+n))) (point (q (n+1)) (t+(n+1))) =
 mergeO (point (q 0) t) (point (q (n+1)) (t+(n+1))) := by
 rcases h with h|h
 · simp [mergeO,point,hullInterval,Span.join,
      min_eq_left (h.monotone (Nat.zero_le n)), max_eq_right (h.monotone (Nat.zero_le n)),
      min_eq_left (h.monotone (Nat.zero_le (n+1))), max_eq_right (h.monotone (Nat.zero_le (n+1))),
      max_eq_right (h.monotone (Nat.le_succ n)),Nat.min_eq_left,Nat.max_eq_right]
 · simp [mergeO,point,hullInterval,Span.join,
      min_eq_right (h.antitone (Nat.zero_le n)), max_eq_left (h.antitone (Nat.zero_le n)),
      min_eq_right (h.antitone (Nat.zero_le (n+1))), max_eq_left (h.antitone (Nat.zero_le (n+1))),
      min_eq_right (h.antitone (Nat.le_succ n)),Nat.min_eq_left,Nat.max_eq_right]

/-- 把一次严格反转后的新单调边细分；到达原端价时，扫描状态与只递交末笔完全相同。 -/
theorem splitRun (q:Nat→ℚ) (hq:StrictMono q ∨ StrictAnti q) (t n:Nat) (s:State)
 (prev:s.prev=point (q 0) t) (hd:s.dir.isSome=true) (hf:s.first.isSome=true) (rev:s.dir≠some (way q)) :
 (vlist (n+1) (fun i=>point (q (i+1)) (t+(i+1)))).foldl advance s =
 advance s (point (q (n+1)) (t+(n+1))) := by
 induction n with
 | zero=>rfl
 | succ n ih=>
   rw [vl_end,List.foldl_append,ih,List.foldl_cons,List.foldl_nil]
   simp [advance,prev,dirAll hq 0 (n+1) _ _ (by omega),
     dirAll hq 0 (n+2) _ _ (by omega),dirAll hq (n+1) (n+2) _ _ (by omega),hd,rev,absorb hq]
   cases he:s.first <;> simp_all
end FinOF1.Quote
