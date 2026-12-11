module
public import NineDraft
public import Chan.Proofs.CleanSplitUpper
public import Chan.Proofs.CenterBasics
@[expose] public section
namespace Nine
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center Chan.Defs.Path Chan.Defs.Order
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws Chan.Proofs.CleanSplit Chan.Proofs.CenterBasics
open Scratch.WF1M9Rev
universe u
variable {P : Type u} [LinearOrder P]

private theorem onlyMap {α : Type*} (l : List Nat) (hl : l.Nodup) (e : Nat) (v : α) :
    l.filterMap (fun n => if n=e then some v else none) = if e ∈ l then [v] else [] := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have h := List.nodup_cons.mp hl
    by_cases hx : x=e
    · subst x; simp [ih h.2, h.1]
    · simp [hx, Ne.symm hx, ih h.2]

theorem onlyEnd (r : BlockRule.{u}) (xs : List (Seg P)) {k i e sc : Nat} {p : List Nat}
    (lt : i < e) (le : e ≤ xs.length)
    (h : ∀ j, r.rank k xs p i j = if j=e then some sc else none) :
    r.ends k xs p i = [(e,sc)] ∧ winners r k xs p i = [e] := by
  have ends : r.ends k xs p i = [(e,sc)] := by
    unfold BlockRule.ends
    have hf : (fun j => if i < j then (r.rank k xs p i j).map (fun t => (j,t)) else none) =
      fun j => if j=e then some (e,sc) else none := by
      funext j; by_cases hje : j=e
      · subst j; simp [h, lt]
      · simp [h, hje]
    rw [hf, onlyMap _ List.nodup_range]; simp [List.mem_range, show e < xs.length+1 by omega]
  refine ⟨ends, ?_⟩
  simp [winners, BlockRule.preferred, ends, h, lt, le]

def C : BlockRule.{u} := carryNineRule CarryNineParams.default

theorem firstOfSeed {xs : List (Seg P)} {i : Nat} (h : CanSeedCenter xs i = true) :
    firstSeedFrom xs i = some i := by
  have hw := (canSeedCenter_iff_window3 xs i).1 h
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hw
  have len := (window?_le_len hz).2
  have hl : xs.length-i = (xs.length-i-1)+1 := by omega
  unfold firstSeedFrom
  rw [hl, List.range_eq_range', List.range'_succ, List.map_cons, List.find?_cons]
  simp [hw]

/-- 真实首核上的九段窗排除抢先扩张和短块脱核，不限制右侧是否已继续延长。 -/
theorem carryClassOnly {xs : List (Seg P)} {s i : Nat}
    (seed : firstSeedFrom xs i = some s) (hn : nineAt xs s = true) (p : List Nat) (j : Nat) :
    carryClass CarryNineParams.default xs p i j = if j=s+9 then some 1 else none := by
  have h9 := (Bool.and_eq_true_iff.mp hn).1
  obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp h9
  have hlen := (window?_le_len hz).2
  have hs : carrySeed? CarryNineParams.default xs (carryStart CarryNineParams.default i) = some s := seed
  unfold carryClass
  rw [hs]
  simp only [Option.bind_eq_bind, Option.bind_some]
  by_cases hj : j = s+9
  · subst j
    simp [nineEnd?,hn,h9,show ¬(s+9>xs.length) by omega]
  · by_cases hjlt : j < s+9
    · have hp := earlyTimingPullback_false_of_window9 h9 hjlt
      split
      · simp
      · simp only [show ¬s+9≤j by omega, decide_false, Bool.false_and, Bool.false_eq_true, ite_false,
            hp]
        change (match Center.window? xs s j, xs[j]? with
                | some a, some v => if decide (¬ a.extendsWith v) then some 0 else none
                | _, _ => none) = none
        cases w : Center.window? xs s j with
        | none => rfl
        | some a =>
          cases hv : xs[j]? with
          | none => rfl
          | some v => simp only [before_longer w hz hjlt hv, not_true_eq_false, decide_false]; rfl
    · have gt : s+9≤j := by omega
      simp [hj,gt,h9]

theorem carryRankOnly {xs : List (Seg P)} {s i : Nat}
    (seed : firstSeedFrom xs i = some s) (hn : nineAt xs s = true) (p : List Nat) (k j : Nat) :
    C.rank k xs p i j = if j=s+9 then some 2 else none := by
  change carryScore _ _ _ _ _ = _
  simp only [carryScore, carryClassOnly seed hn]
  by_cases hj : j=s+9
  · subst j
    have hf : ((List.range (s+9)).any fun t => ((if t=s+9 then some 1 else none : Option Nat) == some 1)) = false := by
      apply Bool.eq_false_iff.mpr; intro hh
      obtain ⟨t,hm,ht⟩:=List.any_eq_true.mp hh
      have := List.mem_range.mp hm
      simp [show t≠s+9 by omega] at ht
    simp [hf]
  · simp [hj]

theorem carryWins {xs : List (Seg P)} {s i : Nat}
    (seed : firstSeedFrom xs i = some s) (hn : nineAt xs s = true) (p : List Nat) (k : Nat) :
    winners C k xs p i = [s+9] ∧ C.confirmed k xs p i (s+9) = true := by
  have h9 := (Bool.and_eq_true_iff.mp hn).1
  obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp h9
  have hi := (firstSeedFrom_info seed).1
  refine ⟨(onlyEnd C xs (by omega) (window?_le_len hz).2 (carryRankOnly seed hn p k)).2, ?_⟩
  have hh := carryRankOnly seed hn p k (s+9)
  change carryScore _ _ _ _ _ = _ at hh
  change ((_ == some 2) || _) = true
  simp [hh]
end Nine
