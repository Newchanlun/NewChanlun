import Native
import Residual

namespace Reach
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws Chan.Proofs.CenterBasics ChanLab.Tower
open Cross (Q rule)
variable {P : Type} [LinearOrder P]

private theorem advance (k : Nat) {xs : List (Seg P)} {past : List Nat} {i j : Nat}
    (hw : winners rule k xs past i = [j]) (hc : rule.confirmed k xs past i j = true) :
    confirmedWalk rule k xs past i = j :: confirmedWalk rule k xs (i::past) j := by
  rw [confirmedWalk]
  split
  · rename_i a ha
    rw [hw] at ha
    simp only [List.cons.injEq,and_true] at ha
    subst ha
    simp only [hc,↓reduceIte]
  · rename_i no
    exact (no j hw).elim

/-- 默认规则确实不读层深；保留调用者的 k，不挪用另一项策略。 -/
theorem walk_depth (k : Nat) (xs : List (Seg P)) (past : List Nat) (i : Nat) :
    confirmedWalk rule k xs past i = confirmedWalk rule 0 xs past i := by
  generalize eqn : xs.length-i = n
  induction n using Nat.strong_induction_on generalizing past i with
  | ind n ih =>
    rcases confirmedWalk_cases rule k xs past i with h | ⟨j,hw,hc,hh⟩
    · rw [h]
      rcases confirmedWalk_cases rule 0 xs past i with h0 | ⟨j,hw,hc,_⟩
      · exact h0.symm
      · have contra := advance k hw hc
        rw [h] at contra
        contradiction
    · rw [hh,advance 0 hw hc]
      obtain ⟨_,hm⟩ := winner_mem rule k xs hw
      obtain ⟨hlt,hle,_⟩ := mem_ends rule k xs hm
      exact congrArg (j :: ·) (ih (xs.length-j) (by omega) (i::past) j rfl)

/-- 在线消费者在任意层的成功轨迹给精确发布事件；越域是退出，不是无发布。 -/
theorem stream_depth (k : Nat) {xs : List (Seg P)} {last : Residual.State P}
    {rows : List (Option (Residual.Event P))} (h : Residual.run (Residual.fresh 0) xs = some (last,rows)) :
    (rowBlockPairs 0 (confirmedRow rule k xs)).mapM (Residual.eventAt xs) = some (rows.filterMap id) := by
  simpa only [confirmedRow,walk_depth k] using (Residual.from_zero h)

theorem gap {xs : List (Seg P)} {u : Nat}
    (h : ∀ (hu : u+2 < xs.length), (xs[u]'(by omega)).range.hi < (xs[u+2]'hu).range.lo) :
    (Center.window? xs u (u+3)).isSome = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp hit
  have len := (window?_le_len hz).2
  have can := canSeedCenter_of_window3 hit
  simp only [Center.CanSeedCenter,List.getElem?_eq_getElem (by omega : u < xs.length),
    List.getElem?_eq_getElem (by omega : u+1 < xs.length),
    List.getElem?_eq_getElem (by omega : u+2 < xs.length),decide_eq_true_eq] at can
  exact (not_le_of_gt (h (by omega))) <| (le_max_right _ _).trans <|
    can.trans ((min_le_left _ _).trans (min_le_left _ _))

/-- 若窗口中所有子片都经过同一价格，则这个窗口从第三片起一定成立。 -/
theorem shared {xs : List (Seg P)} {s j : Nat} (lo : s+3 ≤ j) (hi : j ≤ xs.length) (p : P)
    (hp : ∀ (i : Nat) (_a : s ≤ i) (b : i < j),
      (xs[i]'(by omega)).range.lo ≤ p ∧ p ≤ (xs[i]'(by omega)).range.hi) :
    (Center.window? xs s j).isSome = true := by
  have all : ∀ v ∈ xs.extract s j, v.range.lo ≤ p ∧ p ≤ v.range.hi := by
    intro v hv
    obtain ⟨d,hd,eq⟩ := List.mem_iff_getElem.mp hv
    simp only [List.extract_eq_take_drop,List.length_take,List.length_drop] at hd
    subst v
    simpa only [List.extract_eq_take_drop,List.getElem_take,List.getElem_drop] using
      hp (s+d) (by omega) (by omega)
  have size : 3 ≤ (xs.extract s j).length := by
    simp [List.extract]; omega
  unfold Center.window?
  simp only [Nat.not_lt_of_ge hi,↓reduceIte]
  cases hs : xs.extract s j with
  | nil => simp [hs] at size
  | cons a rest =>
    cases rest with
    | nil => simp [hs] at size
    | cons b rest =>
      cases rest with
      | nil => simp [hs] at size
      | cons c rest =>
        rw [hs] at all
        have ha := all a (by simp)
        have hb := all b (by simp)
        have hc := all c (by simp)
        have l : (Center.seedBounds a b c).1 ≤ p := max_le (max_le ha.1 hb.1) hc.1
        have r : p ≤ (Center.seedBounds a b c).2 := le_min (le_min ha.2 hb.2) hc.2
        have se := l.trans r
        simp only [se,↓reduceDIte]
        have more : ∀ v ∈ rest, overlaps ⟨_,_,se⟩ v.range := by
          intro v hv
          have good := all v (by simp [hv])
          exact (max_le l good.1).trans (le_min r good.2)
        split
        · rfl
        · contradiction

def Separated (xs : List (Seg P)) (s : Nat) :=
  ∀ (u : Nat), u < s → ∀ (hu : u+2 < xs.length),
    (xs[u]'(by omega)).range.hi < (xs[u+2]'hu).range.lo

private theorem no_seed {xs : List (Seg P)} {s : Nat} (sep : Separated xs s) (sz : xs.length < s+3) :
    firstSeedFrom xs 0 = none := by
  cases hs : firstSeedFrom xs 0 with
  | none => rfl
  | some u =>
    obtain ⟨_,hit,_⟩ := firstSeedFrom_info hs
    obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp hit
    have hl := (window?_le_len hz).2
    rw [gap (sep u (by omega))] at hit
    contradiction

private theorem found {xs : List (Seg P)} {s : Nat} (sep : Separated xs s)
    (hit : (Center.window? xs s (s+3)).isSome = true) : firstSeedFrom xs 0 = some s := by
  obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp hit
  have len := (window?_le_len hz).2
  cases hs : firstSeedFrom xs 0 with
  | none =>
    have hm : s ∈ (List.range (xs.length-0)).map (0+·) := by simp; omega
    have no := List.find?_eq_none.mp hs s hm
    exact (no hit).elim
  | some u =>
    obtain ⟨_,hw,early⟩ := firstSeedFrom_info hs
    rcases lt_trichotomy u s with h|h|h
    · rw [gap (sep u h)] at hw; contradiction
    · rw [h]
    · rw [early s (by omega) h] at hit; contradiction

/-- 分离前缀不发；从 s 起的共同价窗不足九片仍不发；到第九片首次确认。
    不要求交替、几何共端或方向等于端点涨跌。 -/
theorem prefix_row (k : Nat) {xs : List (Seg P)} {s : Nat} (sep : Separated xs s)
    (p : P) (common : ∀ i, s ≤ i → ∀ (b : i < xs.length),
        (xs[i]'b).range.lo ≤ p ∧ p ≤ (xs[i]'b).range.hi)
    (limit : xs.length ≤ s+9) :
    confirmedRow rule k xs = if xs.length = s+9 then [s+9] else [] := by
  unfold confirmedRow
  rw [walk_depth]
  by_cases short : xs.length < s+3
  · have no := no_seed sep short
    have he : rule.ends 0 xs [] 0 = [] := by
      apply ends_nil_of_rank_none
      intro j
      have hd : carrySeed? CarryNineParams.default xs (carryStart CarryNineParams.default 0) = none := by
        simpa only [carrySeed?_default] using no
      simp [Cross.rule,carryNineRule,carryScore,carryClass,hd]
    rw [confirmedWalk]
    simp [winners,he,show xs.length ≠ s+9 by omega]
  · have hit := shared (j := s+3) (by omega) (by omega : s+3 ≤ xs.length) p
        (fun i a b => common i a (by omega))
    have hs := found sep hit
    have hw := shared (s := s) (j := xs.length) (by omega) (by omega) p common
    have ⟨z,hz⟩ := Option.isSome_iff_exists.mp hw
    by_cases cap : xs.length = s+9
    · have hw9 : (Center.window? xs s (s+9)).isSome = true := cap ▸ hw
      rw [Residual.cap_walk [] hs hw9]
      have stop := Residual.quiet (Residual.fresh_ok xs).2.2.2 [0]
      simp only [Residual.fresh] at stop
      rw [← cap,stop]; simp [cap]
    · have ok : Residual.PhaseOK xs 0 (.live s z.core) := ⟨hs,by omega,z,hz,rfl⟩
      simp [Residual.quiet ok [], cap]

end Reach
