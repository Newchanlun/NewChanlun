import DirectionalRead
import Chan.Proofs.CleanSplitBase
import Chan.Proofs.CenterBasics
import ChanLab.Proved.Tower.BacktestNoRepaint

namespace R2.Directional
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Proofs.InterfaceLaws Chan.Proofs.CenterBasics Chan.Proofs.CleanSplit
open ChanLab.Signal ChanLab.Tower R2.Atomize
universe u
variable {P : Type u} [LinearOrder P]

/-- 把截段上的证书视为全段列上的同一份账。 -/
def extendBook {xs ys : List (Seg P)} (pre : xs <+: ys) (f : Finished xs) : Finished ys where
  first := f.first
  stop := f.stop
  bounded := ⟨f.bounded.1,f.bounded.2.trans pre.length_le⟩
  centers := f.centers
  ordered := f.ordered
  inside := by
    intro z hz; obtain ⟨lo,hi,e⟩ := f.inside z hz
    exact ⟨lo,hi,(extract_prefix pre (hi.trans f.bounded.2)).trans e⟩
  accounted := by
    intro i hi lo hi3 yes
    exact f.accounted i hi lo hi3 ((canSeedCenter_prefix pre (hi3.trans f.bounded.2)).symm ▸ yes)

/-- 截到块尾的搜索所回答的恰是整个行情上的存在性。不会因截断而误判无解。 -/
theorem clipped_search_iff (xs : List (Seg P)) (a b : Nat) (bound : b ≤ xs.length) (k : TrendKind) :
    (R2.Interval.search (xs.take b) a b k).isSome = true ↔
    ∃ f : Finished xs, f.first=a ∧ f.stop=b ∧ classifyTrend f=some k := by
  rw [R2.Interval.search_iff]; constructor
  · rintro ⟨f,ha,hb,hk⟩
    exact ⟨extendBook (List.take_prefix b xs) f,ha,hb,hk⟩
  · rintro ⟨f,ha,hb,hk⟩
    exact ⟨restrictPrefix f b (Nat.le_of_eq hb) bound,ha,hb,hk⟩

theorem seed_prefix {xs ys : List (Seg P)} (pre : xs <+: ys) (a b : Nat) (bound : b ≤ xs.length) :
    firstSeedIn xs a b = firstSeedIn ys a b := by
  cases hx : firstSeedIn xs a b with
  | none =>
    cases hy : firstSeedIn ys a b with
    | none => rfl
    | some t =>
      obtain ⟨la,ub,tr,_⟩ := firstSeedIn_some_info hy
      rw [canSeedCenter_prefix pre (by omega),firstSeedIn_none_iff _ _ _ hx _ la ub] at tr
      contradiction
  | some s =>
    obtain ⟨la,ub,tr,bef⟩ := firstSeedIn_some_info hx
    cases hy : firstSeedIn ys a b with
    | none =>
      have no := firstSeedIn_none_iff _ _ _ hy _ la ub
      rw [canSeedCenter_prefix pre (by omega),tr] at no
      contradiction
    | some t =>
      obtain ⟨lb,uc,truth,before⟩ := firstSeedIn_some_info hy
      have eqS := canSeedCenter_prefix pre (by omega : s+3≤xs.length)
      have eqT := canSeedCenter_prefix pre (by omega : t+3≤xs.length)
      rcases lt_trichotomy s t with h|e|h
      · have bad := before s la h; rw [eqS,tr] at bad; contradiction
      · rw [e]
      · have bad := bef t lb h; rw [eqT,bad] at truth; contradiction

theorem stop_prefix (pol : CenterPolicy) {xs ys : List (Seg P)} (pre : xs <+: ys) {s b : Nat}
    (bound : b ≤ xs.length) (yes : CanSeedCenter xs s = true) :
    centerStop pol xs s b = centerStop pol ys s b := by
  cases pol with
  | minSeed => rfl
  | maxExt =>
    change min b (s+extRun xs s) = min b (s+extRun ys s)
    by_cases ends : s+extRun xs s<b
    · rw [extRun_prefix_of_lt pre ((canSeedCenter_iff_window3 xs s).mp yes) (by omega)]
    · have mono := extRun_prefix_le pre s
      omega

/-- 截在块尾并非另选一册账；两个正式取枢口径在该界内与完整段列逐枢相等。 -/
theorem original_book (pol : CenterPolicy) {xs ys : List (Seg P)} (pre : xs <+: ys) (b : Nat)
    (bound : b ≤ xs.length) (a : Nat) :
    greedyCenters pol xs a b = greedyCenters pol ys a b := by
  rw [greedyCenters.eq_def,greedyCenters.eq_def (xs:=ys)]
  rw [←seed_prefix pre a b bound]
  cases e : firstSeedIn xs a b with
  | none => rfl
  | some s =>
    obtain ⟨lo,hi,seed,_⟩ := firstSeedIn_some_info e
    have st := stop_prefix pol pre bound seed
    have lim : centerStop pol xs s b ≤ b := by
      cases pol with | maxExt => exact min_le_left _ _ | minSeed => exact hi
    simp only [←st,window?_prefix pre (Nat.le_trans lim bound)]
    split
    · rfl
    · split
      · congr 1; apply original_book pol pre b bound
      · rfl
termination_by b-a
decreasing_by omega

/-- 默认规则块进入兜底时，所用的连片和内部补切来自完整输入的实选账。 -/
theorem original_fallback (pol : CenterPolicy) (xs : List (Seg P)) (a b : Nat)
    (bound : b ≤ xs.length) (q : Choice (xs.take b))
    (valid : Valid pol (xs.take b) a b q) (split : q.mode = .split) :
    Pieces a b (greedyCenters pol xs a b) q.parts := by
  unfold Valid at valid
  rw [split] at valid
  rw [←original_book pol (List.take_prefix b xs) b (by simp [List.length_take,bound]) a]
  exact valid.2.2
#print axioms clipped_search_iff
#print axioms original_book
#print axioms original_fallback
end R2.Directional
