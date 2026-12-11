module
public import ClockFrame
public import Chan.Proofs.CanonicalTowerExistence
public import Chan.Proofs.CenterBasics
import Mathlib.Tactic
namespace FrozenReach
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center Chan.Defs.Order
open ChanLab.Signal Chan.Proofs.CenterBasics Chan.Proofs.CanonicalTower
@[expose] public section
abbrev R := FinClockFrame.rule
variable {P : Type} [LinearOrder P] {xs : List (Seg P)}

/-- 默认进位搜索与认证器的最大延伸账找到同一个最早三段核。 -/
theorem sameSeed {i s : Nat} (ok : firstSeedIn xs i xs.length = some s) :
    carrySeed? CarryNineParams.default xs (carryStart CarryNineParams.default i) = some s := by
  change firstSeedFrom xs i = some s
  obtain ⟨le,room,seed,early⟩ := firstSeedIn_some_info ok
  have yes := (canSeedCenter_iff_window3 xs s).mp seed
  cases e : firstSeedFrom xs i with
  | none =>
    unfold firstSeedFrom at e
    have m : s ∈ (List.range (xs.length-i)).map (i+·) :=
      List.mem_map.mpr ⟨s-i,List.mem_range.mpr (by omega),by omega⟩
    exact False.elim (List.find?_eq_none.mp e s m yes)
  | some t =>
    obtain ⟨it,good,before⟩ := Chan.Proofs.InterfaceLaws.firstSeedFrom_info e
    have equal : t=s := by
      by_contra ne
      rcases lt_or_gt_of_ne ne with lt|gt
      · have bad := early t it lt
        rw [(canSeedCenter_iff_window3 xs t).mpr good] at bad; contradiction
      · rw [before s le gt] at yes; contradiction
    rw [equal]

/-- 无合法候选意味着既无普通评分，也无升级评分。 -/
theorem unranked {past : List Nat} {i j cl : Nat}
    (done : R.ends 0 xs past i=[]) (lt : i<j) (hi : j≤xs.length)
    (v : cl=0 ∨ cl=1) : carryClass CarryNineParams.default xs past i j ≠ some cl := by
  intro h
  have ex : ∃ sc, R.rank 0 xs past i j = some sc := by
    change ∃ sc, carryScore CarryNineParams.default xs past i j = some sc
    rcases v with rfl|rfl <;> simp [carryScore,h]
  obtain ⟨sc,hs⟩ := ex
  have mem := ranked_mem R lt hi hs
  simp [done] at mem

/-- 未满九段时，固定核若第一次不能延伸，规则在该边界必有普通或升级评分。 -/
theorem keepsGrowing {past : List Nat} {i s j : Nat} {z : Center P} {b : Seg P}
    (done : R.ends 0 xs past i=[]) (seed : firstSeedIn xs i xs.length=some s)
    (win : Center.window? xs s j=some z) (next : xs[j]?=some b) (small : j<s+9) :
    (Center.window? xs s (j+1)).isSome=true := by
  apply (window?_succ_isSome_iff win next).mpr
  by_contra brk
  have ip := (firstSeedIn_some_info seed).1
  obtain ⟨_,_,_,sj,hj⟩ := win_fields_exact win
  have hs := sameSeed seed
  have bad : ¬(j > xs.length || j < s+3) = true := by simp [show j≤xs.length by omega,show s+3≤j by omega]
  have hclass : let c := carryClass CarryNineParams.default xs past i j
                c=some 0 ∨ c=some 1 := by
    dsimp only
    simp only [carryClass,hs,Bind.bind,Option.bind]
    by_cases early : earlyTimingPullback xs s j && blockExtWithin CarryNineParams.default.carryBound (xs.extract i j)
    all_goals simp [bad,show ¬ s+9≤j by omega,early,win,next,brk]
    exact Or.inl rfl
  rcases hclass with q|q
  · exact unranked done (by omega) hj (Or.inl rfl) q
  · exact unranked done (by omega) hj (Or.inr rfl) q

theorem noNine {past : List Nat} {i s : Nat}
    (done : R.ends 0 xs past i=[]) (seed : firstSeedIn xs i xs.length=some s)
    (win : (Center.window? xs s (s+9)).isSome=true) : False := by
  have ip := (firstSeedIn_some_info seed).1
  obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp win
  have bound := (win_fields_exact hz).2.2.2.2
  have hs := sameSeed seed
  have e : let c := carryClass CarryNineParams.default xs past i (s+9)
           c=some 0 ∨ c=some 1 := by
    dsimp only
    simp only [carryClass,hs,Bind.bind,Option.bind]
    by_cases nine : nineEnd? CarryNineParams.default xs s == some (s+9)
    all_goals simp [win,show ¬s+9 > xs.length by omega,nine]
    decide
  rcases e with q|q
  · exact unranked done (by omega) bound (Or.inl rfl) q
  · exact unranked done (by omega) bound (Or.inr rfl) q

/-- 末切点若已成核，则末端之前不可能脱核，也不可能坐满九段。 -/
theorem fullWindow {past : List Nat} {i s : Nat} (done : R.ends 0 xs past i=[])
    (seed : firstSeedIn xs i xs.length=some s) :
    xs.length<s+9 ∧ (Center.window? xs s xs.length).isSome=true := by
  obtain ⟨_,room,cs,_⟩ := firstSeedIn_some_info seed
  have all (j : Nat) (lo : s+3≤j) (len : j≤xs.length) (cap : j≤s+9) :
      (Center.window? xs s j).isSome=true := by
    induction j, lo using Nat.le_induction with
    | base => exact (canSeedCenter_iff_window3 xs s).mp cs
    | succ j lo ih =>
      obtain ⟨z,hw⟩ := Option.isSome_iff_exists.mp (ih (by omega) (by omega))
      exact keepsGrowing done seed hw (List.getElem?_eq_getElem (by omega)) (by omega)
  have short : xs.length<s+9 := by
    by_contra! enough
    exact noNine done seed (all (s+9) (by omega) enough (by omega))
  exact ⟨short,all _ room (by omega) (by omega)⟩

theorem coversRun {s : Nat} {z : Center P} (win : Center.window? xs s xs.length=some z) :
    xs.length≤s+extRun xs s := by
  obtain ⟨_,_,ex,_,_⟩ := win_fields_exact win
  have drop : xs.drop s=z.cover := by
    rw [List.extract,←List.length_drop,List.take_length] at ex; exact ex
  have dl := congrArg List.length drop
  simp only [List.length_drop,Center.cover,List.length_cons] at dl
  unfold extRun
  rw [drop]; simp only [Center.cover,z.seed,dite_true]
  have good : (z.more.takeWhile (fun b => decide (overlaps z.core b.range)))=z.more := by
    have takeAll {α : Type} (p : α → Bool) (l : List α) (hyp : ∀ x ∈ l, p x=true) :
        l.takeWhile p=l := by
      induction l with
      | nil => rfl
      | cons a t ih => simp [hyp a (by simp),ih (fun x hx => hyp x (by simp [hx]))]
    exact takeAll _ _ (fun a ha => decide_eq_true (z.extension a ha))
  change xs.length ≤ s + (3 + (z.more.takeWhile (fun b => decide (overlaps z.core b.range))).length)
  rw [good]; omega

theorem terminalLedger {past : List Nat} {i : Nat} (done : R.ends 0 xs past i=[]) :
    (greedyCenters .maxExt xs i xs.length).length≤1 := by
  rw [greedyCenters]
  split
  · simp
  · rename_i s seed
    have win := (fullWindow done seed).2
    obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp win
    have stop : centerStop .maxExt xs s xs.length=xs.length := min_eq_left (coversRun hz)
    simp only [stop,hz]
    have empty : greedyCenters .maxExt xs xs.length xs.length=[] := by
      have no : firstSeedIn xs xs.length xs.length=none := by simp [firstSeedIn,show ¬xs.length+3≤xs.length by omega]
      rw [greedyCenters]; split
      · rfl
      · rename_i u hit; rw [no] at hit; contradiction
    split <;> simp [empty]
end
end FrozenReach
