import WholeBooks
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.TrendTypeBasics
namespace R2.Whole
variable {P : Type _} [LinearOrder P] {xs : List (Seg P)}
theorem unbroken_child {c p : Finished xs} (pre post : List (Center P))
    (eq : p.centers=pre++c.centers++post) (ne : c.centers≠[]) (typed : (classifyTrend p).isSome=true) :
    (classifyTrend c).isSome=true := by
  have pos := List.length_pos_iff.mpr ne
  by_cases one : c.centers.length=1
  · exact Option.isSome_iff_exists.mpr ⟨_,(classifyTrend_eq_consolidation_iff c).2 one⟩
  have two : 2≤c.centers.length := by omega
  obtain ⟨k,h⟩:=Option.isSome_iff_exists.mp typed
  cases k with
  | consolidation=>
    have len : p.centers.length=1 :=(classifyTrend_eq_consolidation_iff p).1 h
    simp [eq] at len;omega
  | uptrend=>
    have ch:=((classifyTrend_eq_uptrend_iff p).1 h).2
    rw [eq] at ch
    exact Option.isSome_iff_exists.mpr ⟨_,(classifyTrend_eq_uptrend_iff c).2
      ⟨two,(List.isChain_append.mp (List.isChain_append.mp ch).1).2.1⟩⟩
  | downtrend=>
    have ch:=((classifyTrend_eq_downtrend_iff p).1 h).2
    rw [eq] at ch
    exact Option.isSome_iff_exists.mpr ⟨_,(classifyTrend_eq_downtrend_iff c).2
      ⟨two,(List.isChain_append.mp (List.isChain_append.mp ch).1).2.1⟩⟩

/-- 已按原界首尾相接的子块列表，逐组保留完整账与外端点；每组至少一块。 -/
inductive FixedCover (xs : List (Seg P)) : List (Finished xs) → Prop where
| nil : FixedCover xs []
| group (c : Finished xs) (cs rest : List (Finished xs)) (p : Finished xs) :
    p.first=c.first → p.stop=((c::cs).getLast (by simp)).stop →
    p.centers=(c::cs).flatMap Finished.centers → (classifyTrend p).isSome=true →
    FixedCover xs rest → FixedCover xs ((c::cs)++rest)

theorem fixed_feasible_iff (fs : List (Finished xs)) (ne : ∀ c∈fs,c.centers≠[]) :
    FixedCover xs fs ↔ ∀ c∈fs,(classifyTrend c).isSome=true := by
  constructor
  · intro h
    induction h with
    | nil=>simp
    | group c cs rest p hf ht same typed remaining ih=>
      intro b hb;rcases List.mem_append.mp hb with inChunk|inRest
      · obtain ⟨ls,rs,parts⟩:=List.append_of_mem inChunk
        have nonempty:=ne b (List.mem_append_left _ inChunk)
        apply unbroken_child (p:=p) (ls.flatMap Finished.centers) (rs.flatMap Finished.centers) _ nonempty typed
        simp [same,parts,List.flatMap_append,List.append_assoc]
      · exact ih (fun x hx=>ne x (List.mem_append_right _ hx)) b inRest
  · intro all
    induction fs with
    | nil=>exact .nil
    | cons c cs ih=>
      exact .group c [] cs c rfl rfl (by simp) (all _ (by simp))
        (ih (fun x hx=>ne x (List.mem_cons_of_mem _ hx)) (fun x hx=>all x (List.mem_cons_of_mem _ hx)))

#print axioms fixed_feasible_iff
end R2.Whole
