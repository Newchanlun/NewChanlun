import ChanExplore.Race
namespace FM33.Stable
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
variable {P : Type _} [LinearOrder P]

theorem cand_room (cfg : SegRuleConfig) (i : Nat) (d : Dir) (xs : List (Pen P))
    (n : Nat) (s : Segment P) (h : cand cfg i d xs n = some s) : n+3 ≤ xs.length := by
  unfold cand at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i r hr
  have hal : 3 ≤ (xs.drop n).length := by
    generalize xs.drop n = l at hr ⊢
    cases l with | nil => simp [segmentBreak] at hr | cons a l =>
      cases l with | nil => simp [segmentBreak] at hr | cons b l =>
        cases l <;> simp_all [segmentBreak]
  simp at hal; omega
#print axioms cand_room

theorem race_nine (cfg : SegRuleConfig) (i fuel : Nat) {xs ys : List (Pen P)}
    (hp : xs <+: ys) (race : racesAlong cfg i xs ys fuel) : 9 ≤ ys.length := by
  induction fuel generalizing i xs ys with
  | zero => contradiction
  | succ f ih =>
    simp only [racesAlong] at race
    cases hx : nextSegment cfg i xs with
    | none => simp [hx] at race
    | some s =>
      rw [hx] at race
      obtain ⟨hs,yes | tail⟩ := race
      · have ne : xs ≠ ys := by
          rintro rfl
          exact (step_race cfg i List.prefix_rfl s hs hx).mp hx yes
        have lt : xs.length < ys.length := by
          have := hp.length_le
          by_contra! no; exact ne (hp.eq_of_length (by omega))
        cases xs with
        | nil => contradiction
        | cons p ps =>
          obtain ⟨j,_,hf,_⟩ := (range_winner _ _ _).mp (find_of_next _ _ _ _ _ hs hx)
          have hlen := cand_room _ _ _ _ _ _ hf
          have wid := cand_length _ _ _ _ _ _ (by omega) hf
          obtain ⟨_,_,_,a,ha,_⟩ := yes
          dsimp [width] at *; omega
      · have := ih _ (hp.drop _) tail
        simp at this; omega
#print axioms race_nine

theorem S5_lower (cfg : SegRuleConfig) (pens : List (Pen P)) (k : Nat)
    (h : ¬ confirmed (segmentTrace cfg (pens.take k) 0) <+: confirmed (segmentTrace cfg pens 0)) :
    9 ≤ pens.length :=
  race_nine _ _ _ (List.take_prefix _ _) ((S3 _ _ _).mp h)
#print axioms S5_lower
end FM33.Stable
