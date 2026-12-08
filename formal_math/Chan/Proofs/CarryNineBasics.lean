module

public import Chan.Defs.Alt.Zigzag
public import Chan.Defs.Level.CarryNine
public import Chan.Proofs.LevelTowerBasics
import Chan.Proofs.CenterBasics
import Chan.Proofs.Fm10bExpandBranch
import Chan.Proofs.InterfaceLaws
import Chan.Proofs.OrderIntervals
import Chan.Proofs.ScanLoopTight

/-!
# 默认九段进位规则基础性质

本模块收关于默认九段进位规则的块内连续延伸界、扫描器与离开下标一致、途径二第三类事件与外缘扩展、标准上涨折线与塔的移位的若干定理。
各条的前提与结论见各自的陈述。
-/

namespace Chan.Proofs.CarryNineBasics

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Proofs.CanonicalTower Chan.Proofs.LevelTowerBasics

universe u

@[expose] public section

/-- 由相邻价位端点对构造单步段，方向按两端严格大小判定，值域与起止价均取该两端。 -/
def segFromPair {P : Type u} [LinearOrder P] (a b : P) (i : Nat) : Seg P :=
  Seg.ofBounds (if a < b then .up else .down)
    ⟨min a b, max a b, le_trans (min_le_left a b) (le_max_left a b)⟩
    ⟨i, i + 1, Nat.le_succ i⟩ a b
    ⟨min_le_left a b, le_max_left a b⟩
    ⟨min_le_right a b, le_max_right a b⟩

/-- 由有限价位表生成相邻端点相接的段列。 -/
def polySegs {P : Type u} [LinearOrder P] (ps : List P) : List (Seg P) :=
  (ps.zip ps.tail).zipIdx.map fun ((a, b), i) => segFromPair a b i

/-- 七段标准两枢上涨折线的价位序条件：七段方向严格交替为下、上、下、上、下、上、下，
前后三段各自成核，且前枢教义外缘上沿严格低于后枢教义外缘下沿。 -/
def StandardUpPrices {P : Type u} [LinearOrder P]
    (p0 p1 p2 p3 p4 p5 p6 p7 : P) : Prop :=
  p1 < p0 ∧ p1 < p2 ∧ p3 < p2 ∧ p3 < p4 ∧ p5 < p4 ∧ p5 < p6 ∧ p7 < p6 ∧
  p3 ≤ p0 ∧ p7 ≤ p4 ∧ max p0 p2 < min p5 p7

end

/-! ## 私有辅助引理：延伸界 -/

private theorem extRun_le_sub {P : Type u} [LinearOrder P] (blk : List (Seg P)) (m : Nat) :
    extRun blk m ≤ blk.length - m := by
  unfold extRun
  cases hd : blk.drop m with
  | nil => dsimp only; omega
  | cons a l1 =>
    cases l1 with
    | nil => dsimp only; omega
    | cons b l2 =>
      cases l2 with
      | nil => dsimp only; omega
      | cons c tail =>
        have hdl : 3 + tail.length = blk.length - m := by
          have := congrArg List.length hd
          simp only [List.length_drop, List.length_cons] at this
          omega
        dsimp only
        split
        · rename_i hbd
          have htw := (List.takeWhile_prefix (l := tail)
            (p := fun s : Seg P =>
              decide (overlaps (⟨(seedBounds a b c).1, (seedBounds a b c).2, hbd⟩ : Bar P) s.range))).length_le
          omega
        · omega

private theorem window3_isSome_of_extract {P : Type u} [LinearOrder P]
    {xs : List (Seg P)} {idx : Nat} {a b c : Seg P}
    (hlen : idx + 3 ≤ xs.length)
    (hex : xs.extract idx (idx + 3) = [a, b, c])
    (hseed : (seedBounds a b c).1 ≤ (seedBounds a b c).2) :
    (Center.window? xs idx (idx + 3)).isSome = true := by
  unfold Center.window?
  simp only [show ¬ (idx + 3 > xs.length) by omega, ↓reduceIte, hex]
  rw [dite_eq_left hseed]
  have hempty : ∀ s ∈ ([] : List (Seg P)),
      overlaps (⟨(seedBounds a b c).1, (seedBounds a b c).2, hseed⟩ : Bar P) s.range := by
    simp
  rw [dite_eq_left hempty]
  rfl

private theorem extRun_extract_eq_zero_of_no_seed {P : Type u} [LinearOrder P]
    {xs : List (Seg P)} {i j m : Nat}
    (hj : j ≤ xs.length)
    (hno : (Center.window? xs (i + m) (i + m + 3)).isSome = false) :
    extRun (xs.extract i j) m = 0 := by
  unfold extRun
  cases hd : (xs.extract i j).drop m with
  | nil => rfl
  | cons a l1 =>
    cases l1 with
    | nil => rfl
    | cons b l2 =>
      cases l2 with
      | nil => rfl
      | cons c tail =>
        dsimp only
        split
        · rename_i hseed
          exfalso
          have hdl : 3 + tail.length = (xs.extract i j).length - m := by
            have := congrArg List.length hd
            simp only [List.length_drop, List.length_cons] at this
            omega
          have hlen_ext : (xs.extract i j).length = j - i := by
            simp only [List.extract, List.length_take, List.length_drop]
            omega
          have hle3 : i + m + 3 ≤ j := by omega
          have hex3 : xs.extract (i + m) (i + m + 3) = [a, b, c] := by
            have htake3 : ((xs.extract i j).drop m).take 3 = [a, b, c] := by rw [hd]; rfl
            have h1 : xs.extract (i + m) (i + m + 3) = ((xs.extract i j).drop m).take 3 := by
              apply List.ext_getElem
              · simp [List.extract]; omega
              · intro idx _ _
                simp only [List.extract, List.getElem_take, List.getElem_drop]
                congr 1; omega
            rw [h1, htake3]
          have hw3 := window3_isSome_of_extract (by omega) hex3 hseed
          rw [hw3] at hno
          cases hno
        · rfl

private theorem extRun_extract_zero_le_three_of_no_seed_succ {P : Type u} [LinearOrder P]
    {xs : List (Seg P)} {i j : Nat}
    (hj : j ≤ xs.length)
    (hno : (Center.window? xs (i + 1) (i + 4)).isSome = false) :
    extRun (xs.extract i j) 0 ≤ 3 := by
  unfold extRun
  cases hd : (xs.extract i j).drop 0 with
  | nil => dsimp only; omega
  | cons a l1 =>
    cases l1 with
    | nil => dsimp only; omega
    | cons b l2 =>
      cases l2 with
      | nil => dsimp only; omega
      | cons c tail =>
        dsimp only
        split
        · rename_i hseed
          cases tail with
          | nil => simp
          | cons d rest =>
            simp only [List.takeWhile_cons]
            split
            · rename_i hov
              exfalso
              have hov' : max (seedBounds a b c).1 d.range.lo ≤ min (seedBounds a b c).2 d.range.hi :=
                of_decide_eq_true hov
              have hbcd : (seedBounds b c d).1 ≤ (seedBounds b c d).2 := by
                unfold seedBounds at hov' ⊢
                have hlo : max (max b.range.lo c.range.lo) d.range.lo ≤
                    max (max (max a.range.lo b.range.lo) c.range.lo) d.range.lo := by
                  apply max_le_max_right
                  exact max_le (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
                have hhi : min (min (min a.range.hi b.range.hi) c.range.hi) d.range.hi ≤
                    min (min b.range.hi c.range.hi) d.range.hi := by
                  apply min_le_min_right
                  exact le_min (le_trans (min_le_left _ _) (min_le_right _ _)) (min_le_right _ _)
                exact le_trans hlo (le_trans hov' hhi)
              have hlen_ext : (xs.extract i j).length = j - i := by
                simp only [List.extract, List.length_take, List.length_drop]
                omega
              have hdl : 4 + rest.length = (xs.extract i j).length := by
                have := congrArg List.length hd
                simp only [List.drop_zero, List.length_cons] at this
                omega
              have hle4 : i + 4 ≤ j := by omega
              have hex3 : xs.extract (i + 1) (i + 4) = [b, c, d] := by
                have htake3 : ((xs.extract i j).drop 1).take 3 = [b, c, d] := by
                  simp only [List.drop_zero] at hd
                  rw [hd]; rfl
                have h1 : xs.extract (i + 1) (i + 4) = ((xs.extract i j).drop 1).take 3 := by
                  apply List.ext_getElem
                  · simp [List.extract]; omega
                  · intro idx _ _
                    simp only [List.extract, List.getElem_take, List.getElem_drop]
                    congr 1; omega
                rw [h1, htake3]
              have hw3 := window3_isSome_of_extract (by omega) hex3 hbcd
              rw [hw3] at hno
              cases hno
            · simp
        · omega

private theorem blockExtWithin_of_le_seed_add_nine {P : Type u} [LinearOrder P]
    {p : CarryNineParams} {xs : List (Seg P)} {i j seed : Nat}
    (hseed : carrySeed? p xs (carryStart p i) = some seed)
    (hjlen : j ≤ xs.length) (hjle : j ≤ seed + 9) :
    blockExtWithin p.carryBound (xs.extract i j) = true := by
  have hlen_ext : (xs.extract i j).length = j - i := by
    simp only [List.extract, List.length_take, List.length_drop]
    omega
  unfold blockExtWithin
  apply List.all_eq_true.mpr
  intro m hm
  have hm_lt : m < j - i := by rw [← hlen_ext]; exact List.mem_range.mp hm
  apply decide_eq_true
  by_cases hge : seed ≤ i + m
  · have hsub := extRun_le_sub (xs.extract i j) m
    rw [hlen_ext] at hsub
    have hbound : 9 ≤ p.carryBound := by
      unfold CarryNineParams.carryBound
      cases p.entry <;> decide
    omega
  · have hlt : i + m < seed := by omega
    have hlead : ∀ t, carryStart p i ≤ t → t < seed →
        (Center.window? xs t (t + 3)).isSome = false := by
      intro t ht1 ht2
      unfold carrySeed? at hseed
      cases hsl : p.searchLead with
      | true =>
        simp only [hsl, ↓reduceIte] at hseed
        exact (Chan.Proofs.InterfaceLaws.firstSeedFrom_info hseed).2.2 t ht1 ht2
      | false =>
        simp only [hsl, Bool.false_eq_true, ↓reduceIte] at hseed
        split at hseed
        · cases hseed; omega
        · cases hseed
    cases hentry : p.entry with
    | mayIncludeFirst =>
      have hcs : carryStart p i = i := by simp [carryStart, hentry]
      rw [hcs] at hlead
      have h0 := extRun_extract_eq_zero_of_no_seed (i := i) (j := j) (m := m) hjlen
        (hlead (i + m) (by omega) hlt)
      omega
    | requireEntry =>
      have hcs : carryStart p i = i + 1 := by simp [carryStart, hentry]
      have hcb : p.carryBound = 10 := by simp [CarryNineParams.carryBound, hentry]
      rw [hcs] at hlead
      cases m with
      | zero =>
        by_cases hs1 : seed = i + 1
        · have hsub := extRun_le_sub (xs.extract i j) 0
          rw [hlen_ext] at hsub
          omega
        · have hinfo := Chan.Proofs.InterfaceLaws.carrySeed?_info hseed
          rw [hcs] at hinfo
          have hno1 := hlead (i + 1) (le_refl _) (by omega)
          have hle3 := extRun_extract_zero_le_three_of_no_seed_succ (i := i) (j := j) hjlen hno1
          omega
      | succ m' =>
        have h0 := extRun_extract_eq_zero_of_no_seed (i := i) (j := j) (m := m' + 1) hjlen
          (hlead (i + (m' + 1)) (by omega) hlt)
        omega

public section

/-! ## 第 2 项：块内连续延伸界 -/

/-- 对任意参数档 `p : CarryNineParams`，`carryNineRule p` 满足主干进位有界律
`CarryBoundedProp (carryNineRule p) p.carryBound`（可含首段档界为 9，独立进入段档界为 10）。 -/
theorem carryNine_carryBounded (p : CarryNineParams) :
    CarryBoundedProp (carryNineRule.{u} p) p.carryBound := by
  intro A _ k xs past i
  unfold CarryBounded
  apply List.all_eq_true.mpr
  intro e he
  obtain ⟨hij, hjlen, hrank⟩ := mem_ends (carryNineRule.{u} p) k xs he
  have hseeded := Chan.Proofs.InterfaceLaws.carryNine_seeded p k xs past i e.1
    (by simp [hrank])
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hseeded.1, ?_⟩
  change carryScore p xs past i e.1 = some e.2 at hrank
  have hcls : ∃ cls, carryClass p xs past i e.1 = some cls := by
    unfold carryScore at hrank
    cases hc : carryClass p xs past i e.1 with
    | none => simp [hc] at hrank
    | some cls => exact ⟨cls, rfl⟩
  obtain ⟨cls, hcls⟩ := hcls
  unfold carryClass at hcls
  cases hs : carrySeed? p xs (carryStart p i) with
  | none => simp [hs] at hcls
  | some seed =>
    simp only [hs, Option.bind_eq_bind, Option.bind_some] at hcls
    split at hcls
    · contradiction
    · split at hcls
      · split at hcls
        · contradiction
        · rename_i hne
          have hjeq : e.1 = seed + 9 := by simpa using hne
          exact blockExtWithin_of_le_seed_add_nine hs hjlen (by omega)
      · split at hcls
        · rename_i hpb
          exact (Bool.and_eq_true_iff.mp hpb).2
        · split at hcls
          · contradiction
          · rename_i hlt9
            exact blockExtWithin_of_le_seed_add_nine hs hjlen (by omega)

/-- 默认参数九段规则满足块内单核连续延伸界 9（`CarryBoundedProp (carryNineRule CarryNineParams.default) 9`）。 -/
theorem carryNine_default_carryBounded :
    CarryBoundedProp (carryNineRule.{u} CarryNineParams.default) 9 :=
  carryNine_carryBounded.{u} CarryNineParams.default

end

end Chan.Proofs.CarryNineBasics
