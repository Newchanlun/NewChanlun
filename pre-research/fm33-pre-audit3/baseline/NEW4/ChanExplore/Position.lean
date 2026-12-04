import ChanExplore.Extreme
namespace FM33.Stable
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
variable {P : Type _} [LinearOrder P]

theorem range_winner {A : Type _} (f : Nat → Option A) (m : Nat) (s : A) :
    (List.range m).findSome? f = some s ↔
      ∃ j < m, f j = some s ∧ ∀ l < j, f l = none := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ,List.findSome?_append]
    cases h : (List.range m).findSome? f with
    | none =>
      have hn := List.findSome?_eq_none_iff.mp h
      simp only [Option.none_or,List.findSome?_singleton]
      constructor
      · intro hs; exact ⟨m,by omega,hs,fun l hl => hn _ (List.mem_range.mpr hl)⟩
      · rintro ⟨j,hj,hf,_⟩
        by_cases hm : j < m
        · simp [hn _ (List.mem_range.mpr hm)] at hf
        · rwa [show m = j by omega]
    | some r =>
      simp only [Option.some_or]
      constructor
      · intro eq
        obtain ⟨j,hj,a,b⟩ := ih.mp (h.trans eq)
        exact ⟨j,by omega,a,b⟩
      · rintro ⟨j,hj,hf,hn⟩
        by_cases hm : j < m
        · exact h.symm.trans (ih.mpr ⟨_,hm,hf,hn⟩)
        · have hjm : j = m := by omega
          have : (List.range m).findSome? f = none := List.findSome?_eq_none_iff.mpr (fun x hx =>
            hn x (by have := List.mem_range.mp hx; omega))
          simp_all
#print axioms range_winner

abbrev width (j : Nat) := 3+2*j

theorem next_display (cfg : SegRuleConfig) (i : Nat) (p : Pen P) (ps : List (Pen P)) :
    nextSegment cfg i (p::ps) =
      ((List.range (((p::ps).length-1)/2)).findSome? (fun j => cand cfg i p.dir (p::ps) (width j))).orElse
        (fun _ => ((List.range (((p::ps).length-1)/2)).map width).reverse.findSome?
          (fun n => segmentOfPens i none ((p::ps).take n))) := by
  simp only [nextSegment,List.findSome?_map,Function.comp_def,cand,width]; rfl
#print axioms next_display

theorem find_of_next (cfg : SegRuleConfig) (i : Nat) (p : Pen P) (ps : List (Pen P)) (s : Segment P)
    (hs : s.endedBy.isSome) (hn : nextSegment cfg i (p::ps) = some s) :
    (List.range (((p::ps).length-1)/2)).findSome?
      (fun j => cand cfg i p.dir (p::ps) (width j)) = some s := by
  rw [next_display] at hn
  cases hf : (List.range _).findSome? (fun j => cand cfg i p.dir (p::ps) (width j)) with
  | some r => rw [hf] at hn; exact hn
  | none =>
    simp only [hf,Option.orElse_none] at hn
    obtain ⟨_,_,hz⟩ := List.exists_of_findSome?_eq_some hn
    have := (seg_facts _ _ _ _ hz).2
    simp_all
#print axioms find_of_next

theorem cand_append (cfg : SegRuleConfig) (i : Nat) (d : Dir) (xs ys : List (Pen P))
    (n : Nat) (hn : n ≤ xs.length) (s : Segment P) (h : cand cfg i d xs n = some s) :
    cand cfg i d (xs++ys) n = some s := by
  unfold cand at h ⊢
  rw [List.take_append_of_le_length hn,List.drop_append_of_le_length hn]
  split at h
  · contradiction
  rename_i gate
  simp only [gate,ite_false]
  split at h
  · contradiction
  rename_i r hit
  rw [FM33.segmentBreak_append _ _ _ _ ys _ hit]
  exact h
#print axioms cand_append

theorem next_extreme_persists (bc : BreakConfirmRule) (i : Nat) {xs ys : List (Pen P)}
    (hp : xs <+: ys) {s : Segment P} (hs : s.endedBy.isSome)
    (hx : nextSegment ⟨bc,.extremeVertex⟩ i xs = some s) :
    nextSegment ⟨bc,.extremeVertex⟩ i ys = some s := by
  obtain ⟨zs,rfl⟩ := hp
  cases xs with
  | nil => contradiction
  | cons p ps =>
    obtain ⟨j,hj,hf,hn⟩ := (range_winner _ _ _).mp (find_of_next _ _ _ _ _ hs hx)
    have keep := cand_append _ _ _ _ zs _ (by dsimp [width] at *; omega) s hf
    have scan := (range_winner (fun j => cand ⟨bc,.extremeVertex⟩ i p.dir ((p::ps)++zs) (width j))
      ((((p::ps)++zs).length-1)/2) s).mpr (by
      refine ⟨j,by simp only [List.length_append]; omega,keep,?_⟩
      intro l hl
      have eq := extreme_freeze bc i p.dir (p::ps) zs (2+2*l) (2+2*j) (by omega) s
        (by simpa only [width,show 2+2*j+1 = 3+2*j by omega] using hf)
      calc
        _ = cand ⟨bc,.extremeVertex⟩ i p.dir (p::ps) (width l) := by simpa only [width,show 2+2*l+1 = 3+2*l by omega] using eq
        _ = none := hn l hl)
    rw [List.cons_append,next_display]
    exact (show _ from by rw [List.cons_append] at scan; rw [scan]; rfl)
#print axioms next_extreme_persists

theorem original_walk (cfg : SegRuleConfig) (i : Nat) (xs : List (Pen P)) (f : Nat) :
    segmentTrace.walk cfg i xs f = walkWith (nextSegment cfg) i xs f := by
  induction f generalizing i xs with
  | zero => rfl
  | succ f ih =>
    rw [segmentTrace.walk,walkWith]
    cases nextSegment cfg i xs <;> simp only [ih]
#print axioms original_walk

theorem S2 (bc : BreakConfirmRule) (pens : List (Pen P)) (k start : Nat) :
    confirmed (segmentTrace ⟨bc,.extremeVertex⟩ (pens.take k) start) <+:
      confirmed (segmentTrace ⟨bc,.extremeVertex⟩ pens start) := by
  simp only [segmentTrace,original_walk]
  have hp := (List.take_prefix k pens).drop start
  exact walk_prefix _ (next_extreme_persists bc) _ _ _ hp hp.length_le
#print axioms S2
end FM33.Stable
