import ChanExplore.ByTime
namespace FM33.Stable
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
variable {P : Type _} [LinearOrder P]

theorem observe_wall (d : Dir) (kind : SegTermKind) (tip base : P) (i : Nat)
    (u v : List (FeatureElem P)) (a b : Bool) (xs ys : List (Pen P))
    (hit : ∃ p ∈ xs, advances d tip p.stop.pivot.extreme = true) :
    observeBreak d kind tip base i u v a b (xs++ys) =
      observeBreak d kind tip base i u v a b xs := by
  induction xs generalizing i u v a b with
  | nil => simp at hit
  | cons p ps ih =>
    by_cases h : advances d tip p.stop.pivot.extreme = true
    · simp [observeBreak,h]
    have h' : ∃ q ∈ ps, advances d tip q.stop.pivot.extreme = true := by
      simpa [List.mem_cons,or_and_right,exists_or,h] using hit
    rw [List.cons_append,observeBreak,observeBreak]
    simp only [Bool.eq_false_iff.mpr h, Bool.false_eq_true,ite_false]
    cases kind <;> dsimp only <;> rw [ih _ _ _ _ _ h']
#print axioms observe_wall

def cand (cfg : SegRuleConfig) (i : Nat) (d : Dir) (xs : List (Pen P)) (n : Nat) :=
  if cfg.pivot = .extremeVertex && !isExtremeVertex d (xs.take n) then none
  else match segmentBreak cfg d (xs.take n) (xs.drop n) with
    | none => none
    | reason@(some _) => segmentOfPens i reason (xs.take n)

theorem seg_facts (i : Nat) (r : Option SegTermKind) (xs : List (Pen P)) (s : Segment P)
    (h : segmentOfPens i r xs = some s) :
    xs = s.a :: s.b :: s.c :: s.more ∧ s.endedBy = r := by
  cases xs with | nil => contradiction | cons a xs =>
    cases xs with | nil => contradiction | cons b xs =>
      cases xs with | nil => contradiction | cons c xs =>
        simp only [segmentOfPens] at h
        split at h <;> cases h; simp
#print axioms seg_facts

theorem cand_facts (bc : BreakConfirmRule) (i : Nat) (d : Dir) (xs : List (Pen P))
    (n : Nat) (s : Segment P) (h : cand ⟨bc,.extremeVertex⟩ i d xs n = some s) :
    isExtremeVertex d (xs.take n) = true ∧
    (xs.take n).IsChain (fun x y => x.dir ≠ y.dir ∧ x.stop.pivot = y.start.pivot) ∧
    n+3 ≤ xs.length := by
  unfold cand at h
  split at h
  · contradiction
  rename_i he
  have hx : isExtremeVertex d (xs.take n) = true := by simpa using he
  split at h
  · contradiction
  rename_i reason hr
  have ⟨hw,_⟩ := seg_facts _ _ _ _ h
  refine ⟨hx,hw ▸ s.chain,?_⟩
  have hal : 3 ≤ (xs.drop n).length := by
    generalize xs.drop n = l at hr ⊢
    cases l with | nil => simp [segmentBreak] at hr | cons a l =>
      cases l with | nil => simp [segmentBreak] at hr | cons b l =>
        cases l <;> simp_all [segmentBreak]
  simp at hal; omega
#print axioms cand_facts

theorem newer_tip (d : Dir) (xs : List (Pen P)) (u v : Nat)
    (huv : u < v) (hv : v < xs.length)
    (he : isExtremeVertex d (xs.take (v+1)) = true) (hd : xs[u].dir = d) :
    advances d xs[u].stop.pivot.extreme xs[v].stop.pivot.extreme = true := by
  rw [List.take_succ_eq_append_getElem hv] at he
  unfold isExtremeVertex at he
  rw [List.reverse_append] at he
  simp only [List.reverse_singleton,List.cons_append,List.nil_append,List.all_eq_true,List.mem_reverse] at he
  have hm : xs[u] ∈ xs.take v := by
    have hi : u < (xs.take v).length := by simp; omega
    simpa using List.getElem_mem (l:=xs.take v) hi
  simpa [hd] using he _ hm
#print axioms newer_tip

theorem break_wall (cfg : SegRuleConfig) (d : Dir) (left : List (Pen P))
    (f a b : Pen P) (rest ys : List (Pen P))
    (h : f.dir = d ∨ ∃ p ∈ a::b::rest, advances d f.start.pivot.extreme p.stop.pivot.extreme = true) :
    segmentBreak cfg d left ((f::a::b::rest)++ys) = segmentBreak cfg d left (f::a::b::rest) := by
  cases hh : (stdFeatureSeq d (featureSeq d left)).getLast? with
  | none => simp [segmentBreak,hh]
  | some l =>
    simp only [List.cons_append,segmentBreak,hh]
    obtain hd | hit := h
    · simp [hd]
    · rw [show observeBreak d _ _ _ _ _ _ _ _ (a::b::(rest++ys)) = _ from
        observe_wall d _ _ _ _ _ _ _ _ (a::b::rest) ys hit]
#print axioms break_wall

theorem wall_after_f (cfg : SegRuleConfig) (d : Dir) (left : List (Pen P))
    (f a : Pen P) (rest ys : List (Pen P))
    (h : f.dir = d ∨ ∃ p ∈ a::rest, advances d f.start.pivot.extreme p.stop.pivot.extreme = true) :
    segmentBreak cfg d left ((f::a::rest)++ys) = segmentBreak cfg d left (f::a::rest) := by
  cases rest with
  | cons b bs => exact break_wall _ _ _ _ _ _ _ _ h
  | nil =>
    cases ys with
    | nil => simp
    | cons b bs =>
      cases hh : (stdFeatureSeq d (featureSeq d left)).getLast? with
      | none => simp [segmentBreak,hh]
      | some l =>
        simp only [List.mem_singleton,exists_eq_left] at h
        obtain hd | cross := h
        · simp [segmentBreak,hh,hd]
        · simp [segmentBreak,hh,observeBreak,cross]
#print axioms wall_after_f

/-- 较晚块的真极值和链已将较早候选锁死；无需假设前一个块本身有效。 -/
theorem freeze_at_vertex (bc : BreakConfirmRule) (i : Nat) (d : Dir) (xs ys : List (Pen P))
    (u v : Nat) (huv : u+1 < v) (hv : v < xs.length)
    (he : isExtremeVertex d (xs.take (v+1)) = true)
    (hc : (xs.take (v+1)).IsChain (fun x y => x.dir ≠ y.dir ∧ x.stop.pivot = y.start.pivot)) :
    cand ⟨bc,.extremeVertex⟩ i d (xs++ys) (u+1) =
      cand ⟨bc,.extremeVertex⟩ i d xs (u+1) := by
  have link := List.isChain_iff_getElem.mp hc u (by simp; omega)
  simp only [List.getElem_take] at link
  have h1 : u+1 < xs.length := by omega
  have h2 : u+2 < xs.length := by omega
  have hsuf : xs[v] ∈ xs.drop (u+2) := by
    have hi : v-(u+2) < (xs.drop (u+2)).length := by simp; omega
    have hh := List.getElem_mem (l:=xs.drop (u+2)) hi
    simpa [List.getElem_drop, Nat.add_sub_of_le (show u+2 ≤ v by omega)] using hh
  have wall : segmentBreak ⟨bc,.extremeVertex⟩ d (xs.take (u+1)) (xs.drop (u+1) ++ ys) =
      segmentBreak ⟨bc,.extremeVertex⟩ d (xs.take (u+1)) (xs.drop (u+1)) := by
    rw [List.drop_eq_getElem_cons h1]
    by_cases hd : xs[u+1].dir = d
    · rw [List.drop_eq_getElem_cons h2]
      exact wall_after_f _ _ _ _ _ _ _ (Or.inl hd)
    have hdq : xs[u].dir = d := by
      obtain ⟨ha,_⟩ := link
      cases e : xs[u].dir <;> cases f : xs[u+1].dir <;> cases d <;> simp_all
    have cross := newer_tip d xs u v (by omega) (by omega) he hdq
    rw [link.2] at cross
    have hit : ∃ p ∈ xs.drop (u+2), advances d xs[u+1].start.pivot.extreme p.stop.pivot.extreme = true := ⟨_,hsuf,cross⟩
    rw [List.drop_eq_getElem_cons h2] at hit ⊢
    exact wall_after_f _ _ _ _ _ _ _ (Or.inr hit)
  unfold cand
  rw [List.take_append_of_le_length h1.le,List.drop_append_of_le_length h1.le,wall]
#print axioms freeze_at_vertex

theorem extreme_freeze (bc : BreakConfirmRule) (i : Nat) (d : Dir) (xs ys : List (Pen P))
    (u v : Nat) (huv : u+1 < v) (s : Segment P)
    (winner : cand ⟨bc,.extremeVertex⟩ i d xs (v+1) = some s) :
    cand ⟨bc,.extremeVertex⟩ i d (xs++ys) (u+1) =
      cand ⟨bc,.extremeVertex⟩ i d xs (u+1) := by
  obtain ⟨he,hc,hlen⟩ := cand_facts _ _ _ _ _ _ winner
  exact freeze_at_vertex _ _ _ _ _ _ _ huv (by omega) he hc
#print axioms extreme_freeze
end FM33.Stable
