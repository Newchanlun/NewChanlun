module

public import Chan.Defs.Alt.Zigzag
public import Chan.Defs.Level.CarryNine
public import Chan.Proofs.LevelTowerBasics
import Chan.Proofs.AltBasics
import Chan.Proofs.CenterBasics
import Chan.Proofs.Fm10bExpandBranch
import Chan.Proofs.InterfaceLaws
import Chan.Proofs.OrderIntervals
import Chan.Proofs.ScanLoopTight

/-! # 九段进位规则基础性质

本模块收九段进位规则族 `carryNineRule p`（含默认参数档 `CarryNineParams.default`）的辅助构造与若干定理，涉及以下主题：块内单核连续延伸界、离线与在线扫描器及 `departureIndex?` 对照、途径二 `earlyTimingPullback` 与升级块分流、首段向下的七段 `StandardUpPrices` 上涨折线、以及规则层深移位与局部规范塔重起。
各条的前提与结论见各自的陈述。 -/

namespace Chan.Proofs.CarryNineBasics

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Proofs.CanonicalTower Chan.Proofs.LevelTowerBasics

universe u

@[expose] public section

/-- 由价位 `a`、`b` 与下标 `i` 构造单个 `Seg P`：`a < b` 时方向取 `.up`，否则（含 `a = b`）取 `.down`，
值域区间取 `[min a b, max a b]`，来源跨度取 `[i, i + 1]`，入口价取 `a`，出口价取 `b`。 -/
def segFromPair {P : Type u} [LinearOrder P] (a b : P) (i : Nat) : Seg P :=
  Seg.ofBounds (if a < b then .up else .down)
    ⟨min a b, max a b, le_trans (min_le_left a b) (le_max_left a b)⟩
    ⟨i, i + 1, Nat.le_succ i⟩ a b
    ⟨min_le_left a b, le_max_left a b⟩
    ⟨min_le_right a b, le_max_right a b⟩

/-- 对价位表 `ps` 的相邻价位对 `(a, b)` 及 0 起下标 `i` 依次调用 `segFromPair a b i` 生成段列（表长不足 2 时返回空列），
相邻两段的前段出口价等于后段入口价。 -/
def polySegs {P : Type u} [LinearOrder P] (ps : List P) : List (Seg P) :=
  (ps.zip ps.tail).zipIdx.map fun ((a, b), i) => segFromPair a b i

/-- 8 个价位 `p0` 至 `p7` 的序条件，用于经 `polySegs` 构造首段向下的七段折线：相邻 7 步严格交替为下、上、下、上、下、上、
下（`p1 < p0 ∧ p1 < p2 ∧ p3 < p2 ∧ p3 < p4 ∧ p5 < p4 ∧ p5 < p6 ∧ p7 < p6`），
满足 `p3 ≤ p0` 与 `p7 ≤ p4`（使前 3 段 `[0, 3)` 与后 3 段 `[4, 7)` 各自成核），
且 `max p0 p2 < min p5 p7`（使对应前枢 `[0, 4)` 的 `zZone` 上沿严格低于后枢 `[4, 7)` 的 `zZone` 下沿）。 -/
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

/-! ## 块内单核连续延伸界 -/

/-- 对任意参数档 `p : CarryNineParams`（覆盖全部 8 组参数组合），
`carryNineRule p` 满足进位有界律 `CarryBoundedProp (carryNineRule p) p.carryBound`（`p.entry = .mayIncludeFirst` 时界为 9，
`p.entry = .requireEntry` 时界为 10）。 -/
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

/-! ## 私有辅助引理：扫描器与离开下标 -/

private theorem takeWhile_getElem?_eq_false {α : Type _} (p : α → Bool) (l : List α) {x : α}
    (h : l[(l.takeWhile p).length]? = some x) : p x = false := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    cases hpa : p a with
    | false =>
      simp [hpa] at h
      cases h
      exact hpa
    | true =>
      simp [hpa] at h
      exact ih h

private theorem extRun_max_not_extends {P : Type u} [LinearOrder P]
    {xs : List (Seg P)} {seed : Nat} {z : Center P} {next : Seg P}
    (hw : Center.window? xs seed (seed + extRun xs seed) = some z)
    (hnext : xs[z.stop]? = some next) : ¬ z.extendsWith next := by
  have hcov := Chan.Proofs.CenterBasics.window?_cover hw
  have hlen_w := Chan.Proofs.InterfaceLaws.window?_le_len hw
  have hcov_len : z.cover.length = extRun xs seed := by
    rw [hcov.2]
    simp only [List.extract, List.length_take, List.length_drop]
    omega
  have hstop : z.stop = seed + extRun xs seed := by
    simp only [Center.stop, hcov.1, hcov_len]
  unfold extRun at hcov_len hstop hw
  cases hd : xs.drop seed with
  | nil =>
    rw [hd] at hcov_len
    simp only [Center.cover, List.length_cons] at hcov_len
    omega
  | cons a l1 =>
    cases l1 with
    | nil =>
      rw [hd] at hcov_len
      simp only [Center.cover, List.length_cons] at hcov_len
      omega
    | cons b l2 =>
      cases l2 with
      | nil =>
        rw [hd] at hcov_len
        simp only [Center.cover, List.length_cons] at hcov_len
        omega
      | cons c tail =>
        rw [hd] at hcov_len hstop
        dsimp only at hcov_len hstop
        split at hcov_len
        · rename_i hbd
          split at hstop
          · let p0 : Seg P → Bool := fun s =>
              decide (overlaps (⟨(seedBounds a b c).1, (seedBounds a b c).2, hbd⟩ : Bar P) s.range)
            have habc : z.a = a ∧ z.b = b ∧ z.c = c := by
              have h1 : z.cover = (a :: b :: c :: tail).take (3 + (tail.takeWhile p0).length) := by
                rw [hcov.2, List.extract, hd]
                have hsub : seed + extRun xs seed - seed = 3 + (tail.takeWhile p0).length := by
                  rw [Nat.add_sub_cancel_left]
                  unfold extRun
                  rw [hd]
                  dsimp only
                  rw [dite_eq_left hbd]
                rw [hsub]
              simp only [Center.cover] at h1
              have h2 : (a :: b :: c :: tail).take (3 + (tail.takeWhile p0).length) =
                  a :: b :: c :: tail.take (tail.takeWhile p0).length := by
                rw [show 3 + (tail.takeWhile p0).length = (tail.takeWhile p0).length + 3 by omega]
                rfl
              rw [h2] at h1
              simp only [List.cons.injEq] at h1
              exact ⟨h1.1, h1.2.1, h1.2.2.1⟩
            have hcore : z.core = ⟨(seedBounds a b c).1, (seedBounds a b c).2, hbd⟩ := by
              cases z; simp only [Center.core] at habc ⊢; obtain ⟨rfl, rfl, rfl⟩ := habc; rfl
            let p : Seg P → Bool := fun s => decide (overlaps z.core s.range)
            have htw_eq : tail[(tail.takeWhile p).length]? = some next := by
              have hdrop : (xs.drop seed)[3 + (tail.takeWhile p).length]? = some next := by
                rw [List.getElem?_drop]
                have hidx : seed + (3 + (tail.takeWhile p).length) = z.stop := by
                  rw [hstop]
                  simp only [p, hcore]
                rw [hidx]
                exact hnext
              rw [hd] at hdrop
              rw [show 3 + (tail.takeWhile p).length = (tail.takeWhile p).length + 3 by omega] at hdrop
              exact hdrop
            have hfalse := takeWhile_getElem?_eq_false p tail htw_eq
            exact of_decide_eq_false hfalse
          · contradiction
        · simp only [Center.cover, List.length_cons] at hcov_len
          omega

private theorem departureIndex?_none_of_stop_none {P : Type u} [LinearOrder P]
    {z : Center P} {xs : List (Seg P)} (h : xs[z.stop]? = none) :
    z.departureIndex? .up xs = none ∧ z.departureIndex? .down xs = none := by
  constructor
  · cases hu : z.departureIndex? .up xs with
    | none => rfl
    | some k =>
      obtain ⟨s, hs, _⟩ := Chan.Proofs.InterfaceLaws.departureIndex?_up_at_stop hu
      rw [h] at hs; cases hs
  · cases hd : z.departureIndex? .down xs with
    | none => rfl
    | some k =>
      obtain ⟨s, hs, _⟩ := Chan.Proofs.InterfaceLaws.departureIndex?_down_at_stop hd
      rw [h] at hs; cases hs

private theorem thirdAt_cutEnd_eq_stop {P : Type u} [LinearOrder P]
    {z : Center P} {xs : List (Seg P)} {k : Nat} {leave back : Seg P}
    (hl : xs[k]? = some leave) (hb : xs[k + 1]? = some back)
    (hth : z.thirdAt back.dir.flip xs k = true) :
    (if (match back.dir.flip with
        | .up => decide (z.leavesUp leave)
        | .down => decide (z.leavesDown leave)) then k else k + 1) = z.stop := by
  have hsh := Chan.Proofs.CenterBasics.thirdAt_imp_thirdShapeAt hth
  cases hdir : back.dir with
  | down =>
    rw [hdir] at hsh
    simp only [Dir.flip] at hsh ⊢
    obtain ⟨hcov, l', b', hl', hb', hpos, _⟩ :=
      (Chan.Proofs.CenterBasics.thirdShapeAt_up_iff z xs k).mp hsh
    rw [hl] at hl'; cases hl'
    rw [hb] at hb'; cases hb'
    rcases hpos with h1 | ⟨rfl, hlv⟩
    · have hmem : leave ∈ z.cover := by
        rw [← hcov]
        have hklt : k < xs.length := (List.getElem?_eq_some_iff.mp hl).1
        have hkeq : xs[k] = leave := (List.getElem?_eq_some_iff.mp hl).2
        have hge : z.start ≤ k := by
          have := Chan.Proofs.CenterBasics.thirdAt_imp_start_add_three_le hth
          omega
        have hlt_ext : k - z.start < (xs.extract z.start z.stop).length := by
          simp [List.extract]; omega
        have hget : (xs.extract z.start z.stop)[k - z.start]'hlt_ext = leave := by
          simp only [List.extract, List.getElem_take, List.getElem_drop]
          have : z.start + (k - z.start) = k := by omega
          simp [this, hkeq]
        rw [← hget]
        exact List.getElem_mem hlt_ext
      have hov : z.extendsWith leave := Chan.Proofs.CenterBasics.cover_overlaps_core z leave hmem
      have hnlv : ¬ z.leavesUp leave := fun hlu =>
        (Chan.Proofs.CenterBasics.not_extendsWith_iff z leave).mpr (Or.inl hlu) hov
      simp [hnlv, h1]
    · simp [hlv]
  | up =>
    rw [hdir] at hsh
    simp only [Dir.flip] at hsh ⊢
    obtain ⟨hcov, l', b', hl', hb', hpos, _⟩ :=
      (Chan.Proofs.CenterBasics.thirdShapeAt_down_iff z xs k).mp hsh
    rw [hl] at hl'; cases hl'
    rw [hb] at hb'; cases hb'
    rcases hpos with h1 | ⟨rfl, hlv⟩
    · have hmem : leave ∈ z.cover := by
        rw [← hcov]
        have hklt : k < xs.length := (List.getElem?_eq_some_iff.mp hl).1
        have hkeq : xs[k] = leave := (List.getElem?_eq_some_iff.mp hl).2
        have hge : z.start ≤ k := by
          have := Chan.Proofs.CenterBasics.thirdAt_imp_start_add_three_le hth
          omega
        have hlt_ext : k - z.start < (xs.extract z.start z.stop).length := by
          simp [List.extract]; omega
        have hget : (xs.extract z.start z.stop)[k - z.start]'hlt_ext = leave := by
          simp only [List.extract, List.getElem_take, List.getElem_drop]
          have : z.start + (k - z.start) = k := by omega
          simp [this, hkeq]
        rw [← hget]
        exact List.getElem_mem hlt_ext
      have hov : z.extendsWith leave := Chan.Proofs.CenterBasics.cover_overlaps_core z leave hmem
      have hnlv : ¬ z.leavesDown leave := fun hld =>
        (Chan.Proofs.CenterBasics.not_extendsWith_iff z leave).mpr (Or.inr hld) hov
      simp [hnlv, h1]
    · simp [hlv]

private theorem thirdAt_exists_segs {P : Type u} [LinearOrder P]
    {z : Center P} {d : Dir} {xs : List (Seg P)} {k : Nat}
    (h : z.thirdAt d xs k = true) :
    ∃ leave back, xs[k]? = some leave ∧ xs[k + 1]? = some back ∧ back.dir.flip = d := by
  have hsh := Chan.Proofs.CenterBasics.thirdAt_imp_thirdShapeAt h
  cases d with
  | up =>
    obtain ⟨_, leave, back, hl, hb, _, _, hbd, _⟩ :=
      (Chan.Proofs.CenterBasics.thirdShapeAt_up_iff z xs k).mp hsh
    exact ⟨leave, back, hl, hb, by simp [hbd, Dir.flip]⟩
  | down =>
    obtain ⟨_, leave, back, hl, hb, _, _, hbd, _⟩ :=
      (Chan.Proofs.CenterBasics.thirdShapeAt_down_iff z xs k).mp hsh
    exact ⟨leave, back, hl, hb, by simp [hbd, Dir.flip]⟩

public section

/-! ## 扫描器 `requireThird = true` 档与 `departureIndex?` 对照及折线上的档位一致 -/

/-- 对任意 `Type 0` 线性序价格载体、任意段列 `xs` 与任意起点 `seed`，
离线扫描器 `firstBreakOrExpand? xs seed true`（`requireThird = true` 档，
要求正式第三类事件）等于从 `seed` 起最大延伸枢 `Center.window? xs seed (seed + extRun xs seed)` 经 `z.departureIndex? .up xs <|> z.departureIndex? .down xs` 映射为 `(z.stop, hasExpansionAfter xs z k)` 的结果。 -/
theorem firstBreakOrExpand_true_eq_departureIndex {P : Type} [LinearOrder P]
    (xs : List (Seg P)) (seed : Nat) :
    firstBreakOrExpand? xs seed true =
      (Center.window? xs seed (seed + extRun xs seed)).bind fun z =>
        (z.departureIndex? .up xs <|> z.departureIndex? .down xs).map fun k =>
          (z.stop, hasExpansionAfter xs z k) := by
  rw [← Chan.Proofs.ScanLoopTight.firstBreakOrExpandTight?_eq_firstBreakOrExpand?]
  unfold Chan.Proofs.ScanLoopTight.firstBreakOrExpandTight?
  simp only [Bind.bind, Option.bind]
  cases hw : Center.window? xs seed (seed + extRun xs seed) with
  | none => rfl
  | some z =>
    dsimp only
    cases hnext : xs[z.stop]? with
    | none =>
      have ⟨hu, hd⟩ := departureIndex?_none_of_stop_none hnext
      simp [hu, hd, Option.orElse]
    | some next =>
      have hnoext := extRun_max_not_extends hw hnext
      simp only [hnoext, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hstep : ∀ k,
          (match xs[k]? with
           | none => none
           | some leave =>
             match xs[k + 1]? with
             | none => none
             | some back =>
               let gap := match back.dir.flip with
                 | .up => decide (z.leavesUp leave)
                 | .down => decide (z.leavesDown leave)
               if z.thirdAt back.dir.flip xs k = true then
                 some (if gap = true then k else k + 1, hasExpansionAfter xs z k)
               else none) =
          if z.thirdAt .up xs k || z.thirdAt .down xs k then
            some (z.stop, hasExpansionAfter xs z k)
          else none := by
        intro k
        by_cases hor : (z.thirdAt .up xs k || z.thirdAt .down xs k) = true
        · simp only [hor, ↓reduceIte]
          have hd : ∃ d, z.thirdAt d xs k = true := by
            rcases Bool.or_eq_true_iff.mp hor with hu | hd
            · exact ⟨.up, hu⟩
            · exact ⟨.down, hd⟩
          obtain ⟨d, htd⟩ := hd
          obtain ⟨leave, back, hl, hb, hflip⟩ := thirdAt_exists_segs htd
          simp only [hl, hb]
          have htb : z.thirdAt back.dir.flip xs k = true := by rwa [hflip]
          simp only [htb, ↓reduceIte]
          have hcut := thirdAt_cutEnd_eq_stop hl hb htb
          rw [hcut]
        · simp only [hor, Bool.false_eq_true, ↓reduceIte]
          have hnu : z.thirdAt .up xs k = false := by
            cases hu : z.thirdAt .up xs k with
            | false => rfl
            | true => simp [hu] at hor
          have hnd : z.thirdAt .down xs k = false := by
            cases hd : z.thirdAt .down xs k with
            | false => rfl
            | true => simp [hd] at hor
          cases hl : xs[k]? with
          | none => rfl
          | some leave =>
            cases hb : xs[k + 1]? with
            | none => rfl
            | some back =>
              have hnb : z.thirdAt back.dir.flip xs k = false := by
                cases back.dir <;> simp [Dir.flip, hnu, hnd]
              simp [hnb]
      trans ([z.stop - 1, z.stop].findSome? fun k =>
        if z.thirdAt .up xs k || z.thirdAt .down xs k then
          some (z.stop, hasExpansionAfter xs z k)
        else none)
      · apply Chan.Proofs.InterfaceLaws.findSome?_congr
        intro k _
        have hs := hstep k
        cases hl : xs[k]? with
        | none => simpa [hl] using hs
        | some leave =>
          cases hb : xs[k + 1]? with
          | none => simpa [hl, hb] using hs
          | some back =>
            cases hdir : back.dir <;> simpa [hl, hb, hdir, Dir.flip] using hs
      · cases hu : z.departureIndex? .up xs with
        | some ku =>
          have htu := (Chan.Proofs.CenterBasics.departureIndex?_eq_some_iff z .up xs ku).mp hu
          have hdn : ∀ m, z.thirdAt .down xs m = false := by
            intro m
            cases hm : z.thirdAt .down xs m with
            | false => rfl
            | true =>
              exact False.elim (Chan.Proofs.CenterBasics.thirdAt_up_down_exclusive z xs ku m ⟨htu, hm⟩)
          unfold Center.departureIndex? at hu
          simp only [List.findSome?_cons, List.findSome?_nil, hdn, Bool.or_false]
          simp only [List.find?_cons, List.find?_nil] at hu
          cases h1 : z.thirdAt .up xs (z.stop - 1) with
          | true =>
            rw [h1] at hu; cases hu; simp
          | false =>
            rw [h1] at hu
            cases h2 : z.thirdAt .up xs z.stop with
            | true =>
              rw [h2] at hu; cases hu; simp
            | false =>
              rw [h2] at hu; cases hu
        | none =>
          have hun : ∀ m, z.thirdAt .up xs m = false := by
            intro m
            cases hm : z.thirdAt .up xs m with
            | false => rfl
            | true =>
              have := (Chan.Proofs.CenterBasics.departureIndex?_eq_some_iff z .up xs m).mpr hm
              rw [hu] at this; cases this
          simp only [List.findSome?_cons, List.findSome?_nil, hun, Bool.false_or]
          cases hd : z.departureIndex? .down xs with
          | none =>
            have hdn : ∀ m, z.thirdAt .down xs m = false := by
              intro m
              cases hm : z.thirdAt .down xs m with
              | false => rfl
              | true =>
                have := (Chan.Proofs.CenterBasics.departureIndex?_eq_some_iff z .down xs m).mpr hm
                rw [hd] at this; cases this
            simp [hdn]
          | some kd =>
            unfold Center.departureIndex? at hd
            simp only [List.find?_cons, List.find?_nil] at hd
            cases h1 : z.thirdAt .down xs (z.stop - 1) with
            | true =>
              rw [h1] at hd; cases hd; simp
            | false =>
              rw [h1] at hd
              cases h2 : z.thirdAt .down xs z.stop with
              | true =>
                rw [h2] at hd; cases hd; simp
              | false =>
                rw [h2] at hd; cases hd

end

/-! ## 私有辅助引理：在线扫描器与前缀提升 -/

private theorem takeWhile_append_of_getElem?_false {α : Type _} (p : α → Bool)
    (l rest : List α) {s : α} (hget : l[(l.takeWhile p).length]? = some s) :
    (l ++ rest).takeWhile p = l.takeWhile p := by
  induction l with
  | nil => simp at hget
  | cons a t ih =>
    cases hpa : p a with
    | false => simp [hpa]
    | true =>
      simp [hpa] at hget ⊢
      exact ih hget

private theorem takeWhile_take_of_getElem?_false {α : Type _} (p : α → Bool)
    (l : List α) {m : Nat} {s : α} (hget : l[(l.takeWhile p).length]? = some s)
    (hm : (l.takeWhile p).length + 1 ≤ m) :
    (l.take m).takeWhile p = l.takeWhile p := by
  induction l generalizing m with
  | nil => simp at hget
  | cons a t ih =>
    cases hpa : p a with
    | false =>
      cases m with
      | zero => simp [hpa] at hm
      | succ m' => simp [hpa]
    | true =>
      cases m with
      | zero => simp [hpa] at hm
      | succ m' =>
        simp [hpa] at hget hm ⊢
        exact ih hget (by omega)

private theorem extRun_prefix_eq {P : Type u} [LinearOrder P]
    {ys xs : List (Seg P)} {seed : Nat} {z : Center P} {s : Seg P}
    (hpre : ys <+: xs)
    (hw : Center.window? ys seed (seed + extRun ys seed) = some z)
    (hs : ys[z.stop]? = some s) (hnoext : ¬ z.extendsWith s) :
    extRun xs seed = extRun ys seed := by
  have hcov := Chan.Proofs.CenterBasics.window?_cover hw
  have hlen_w := Chan.Proofs.InterfaceLaws.window?_le_len hw
  have hcov_len : z.cover.length = extRun ys seed := by
    rw [hcov.2]
    simp only [List.extract, List.length_take, List.length_drop]
    omega
  have hstop : z.stop = seed + extRun ys seed := by
    simp only [Center.stop, hcov.1, hcov_len]
  obtain ⟨rest, rfl⟩ := hpre
  have hseed_le : seed ≤ ys.length := by omega
  have hdrop_app : (ys ++ rest).drop seed = ys.drop seed ++ rest :=
    List.drop_append_of_le_length hseed_le
  unfold extRun at hcov_len hstop hw ⊢
  rw [hdrop_app]
  cases hd : ys.drop seed with
  | nil =>
    rw [hd] at hcov_len
    simp only [Center.cover, List.length_cons] at hcov_len
    omega
  | cons a l1 =>
    cases l1 with
    | nil =>
      rw [hd] at hcov_len
      simp only [Center.cover, List.length_cons] at hcov_len
      omega
    | cons b l2 =>
      cases l2 with
      | nil =>
        rw [hd] at hcov_len
        simp only [Center.cover, List.length_cons] at hcov_len
        omega
      | cons c tail =>
        rw [hd] at hcov_len hstop
        dsimp only at hcov_len hstop ⊢
        split at hcov_len
        · rename_i hbd
          rw [dite_eq_left hbd]
          split at hstop
          · let p0 : Seg P → Bool := fun seg =>
              decide (overlaps (⟨(seedBounds a b c).1, (seedBounds a b c).2, hbd⟩ : Bar P) seg.range)
            have habc : z.a = a ∧ z.b = b ∧ z.c = c := by
              have h1 : z.cover = (a :: b :: c :: tail).take (3 + (tail.takeWhile p0).length) := by
                rw [hcov.2, List.extract, hd]
                have hsub : seed + extRun ys seed - seed = 3 + (tail.takeWhile p0).length := by
                  rw [Nat.add_sub_cancel_left]
                  unfold extRun
                  rw [hd]; dsimp only; rw [dite_eq_left hbd]
                rw [hsub]
              simp only [Center.cover] at h1
              have h2 : (a :: b :: c :: tail).take (3 + (tail.takeWhile p0).length) =
                  a :: b :: c :: tail.take (tail.takeWhile p0).length := by
                rw [show 3 + (tail.takeWhile p0).length = (tail.takeWhile p0).length + 3 by omega]
                rfl
              rw [h2] at h1
              simp only [List.cons.injEq] at h1
              exact ⟨h1.1, h1.2.1, h1.2.2.1⟩
            have hcore : z.core = ⟨(seedBounds a b c).1, (seedBounds a b c).2, hbd⟩ := by
              cases z; simp only [Center.core] at habc ⊢; obtain ⟨rfl, rfl, rfl⟩ := habc; rfl
            have htw_eq : tail[(tail.takeWhile p0).length]? = some s := by
              have hdrop : (ys.drop seed)[3 + (tail.takeWhile p0).length]? = some s := by
                rw [List.getElem?_drop]
                have hidx : seed + (3 + (tail.takeWhile p0).length) = z.stop := by
                  rw [hstop]
                rw [hidx]
                exact hs
              rw [hd] at hdrop
              rw [show 3 + (tail.takeWhile p0).length = (tail.takeWhile p0).length + 3 by omega] at hdrop
              exact hdrop
            have htw_app := takeWhile_append_of_getElem?_false p0 tail rest htw_eq
            simp only [List.cons_append]
            rw [dite_eq_left hbd]
            change 3 + ((tail ++ rest).takeWhile p0).length = 3 + (tail.takeWhile p0).length
            rw [htw_app]
          · contradiction
        · simp only [Center.cover, List.length_cons] at hcov_len
          omega

private theorem extRun_take_eq {P : Type u} [LinearOrder P]
    {xs : List (Seg P)} {seed t : Nat} {z : Center P} {s : Seg P}
    (hw : Center.window? xs seed (seed + extRun xs seed) = some z)
    (hs : xs[z.stop]? = some s) (hnoext : ¬ z.extendsWith s) (ht : z.stop + 1 ≤ t) :
    extRun (xs.take t) seed = extRun xs seed := by
  have hcov := Chan.Proofs.CenterBasics.window?_cover hw
  have hlen_w := Chan.Proofs.InterfaceLaws.window?_le_len hw
  have hcov_len : z.cover.length = extRun xs seed := by
    rw [hcov.2]
    simp only [List.extract, List.length_take, List.length_drop]
    omega
  have hstop : z.stop = seed + extRun xs seed := by
    simp only [Center.stop, hcov.1, hcov_len]
  have hdrop_take : (xs.take t).drop seed = (xs.drop seed).take (t - seed) := by
    rw [List.drop_take]
  unfold extRun at hcov_len hstop hw ⊢
  rw [hdrop_take]
  cases hd : xs.drop seed with
  | nil =>
    rw [hd] at hcov_len
    simp only [Center.cover, List.length_cons] at hcov_len
    omega
  | cons a l1 =>
    cases l1 with
    | nil =>
      rw [hd] at hcov_len
      simp only [Center.cover, List.length_cons] at hcov_len
      omega
    | cons b l2 =>
      cases l2 with
      | nil =>
        rw [hd] at hcov_len
        simp only [Center.cover, List.length_cons] at hcov_len
        omega
      | cons c tail =>
        rw [hd] at hcov_len hstop
        dsimp only at hcov_len hstop ⊢
        split at hcov_len
        · rename_i hbd
          split at hstop
          · let p0 : Seg P → Bool := fun seg =>
              decide (overlaps (⟨(seedBounds a b c).1, (seedBounds a b c).2, hbd⟩ : Bar P) seg.range)
            have habc : z.a = a ∧ z.b = b ∧ z.c = c := by
              have h1 : z.cover = (a :: b :: c :: tail).take (3 + (tail.takeWhile p0).length) := by
                rw [hcov.2, List.extract, hd]
                have hsub : seed + extRun xs seed - seed = 3 + (tail.takeWhile p0).length := by
                  rw [Nat.add_sub_cancel_left]
                  unfold extRun
                  rw [hd]; dsimp only; rw [dite_eq_left hbd]
                rw [hsub]
              simp only [Center.cover] at h1
              have h2 : (a :: b :: c :: tail).take (3 + (tail.takeWhile p0).length) =
                  a :: b :: c :: tail.take (tail.takeWhile p0).length := by
                rw [show 3 + (tail.takeWhile p0).length = (tail.takeWhile p0).length + 3 by omega]
                rfl
              rw [h2] at h1
              simp only [List.cons.injEq] at h1
              exact ⟨h1.1, h1.2.1, h1.2.2.1⟩
            have hcore : z.core = ⟨(seedBounds a b c).1, (seedBounds a b c).2, hbd⟩ := by
              cases z; simp only [Center.core] at habc ⊢; obtain ⟨rfl, rfl, rfl⟩ := habc; rfl
            have htw_eq : tail[(tail.takeWhile p0).length]? = some s := by
              have hdrop : (xs.drop seed)[3 + (tail.takeWhile p0).length]? = some s := by
                rw [List.getElem?_drop]
                have hidx : seed + (3 + (tail.takeWhile p0).length) = z.stop := by
                  rw [hstop]
                rw [hidx]
                exact hs
              rw [hd] at hdrop
              rw [show 3 + (tail.takeWhile p0).length = (tail.takeWhile p0).length + 3 by omega] at hdrop
              exact hdrop
            have _ := hnoext
            have _ := hcore
            have hstop_p0 : z.stop = seed + (3 + (tail.takeWhile p0).length) := hstop
            have hts : t - seed = (t - seed - 3) + 3 := by omega
            rw [hts]
            change (if h : (seedBounds a b c).1 ≤ (seedBounds a b c).2 then
                3 + ((tail.take (t - seed - 3)).takeWhile
                  (fun seg => decide (overlaps (⟨(seedBounds a b c).1, (seedBounds a b c).2, h⟩ : Bar P) seg.range))).length
              else 0) =
              if h : (seedBounds a b c).1 ≤ (seedBounds a b c).2 then
                3 + (tail.takeWhile
                  (fun seg => decide (overlaps (⟨(seedBounds a b c).1, (seedBounds a b c).2, h⟩ : Bar P) seg.range))).length
              else 0
            rw [dite_eq_left hbd, dite_eq_left hbd]
            have htw_take := takeWhile_take_of_getElem?_false p0 tail (m := t - seed - 3) htw_eq (by omega)
            change 3 + ((tail.take (t - seed - 3)).takeWhile p0).length = 3 + (tail.takeWhile p0).length
            rw [htw_take]
          · contradiction
        · simp only [Center.cover, List.length_cons] at hcov_len
          omega

private theorem getElem?_prefix_eq {α : Type _} {ys xs : List α} (hpre : ys <+: xs)
    {idx : Nat} (hidx : idx < ys.length) : xs[idx]? = ys[idx]? := by
  obtain ⟨rest, rfl⟩ := hpre
  rw [List.getElem?_append_left hidx]

private theorem thirdShapeAt_prefix_eq {P : Type u} [LinearOrder P]
    {ys xs : List (Seg P)} (hpre : ys <+: xs) {z : Center P} {d : Dir} {m : Nat}
    (hstop : z.stop ≤ ys.length) (hm : m + 1 < ys.length) :
    z.thirdShapeAt d xs m = z.thirdShapeAt d ys m := by
  unfold Center.thirdShapeAt
  rw [Chan.Proofs.InterfaceLaws.extract_prefix hpre hstop,
    getElem?_prefix_eq hpre (by omega), getElem?_prefix_eq hpre hm]

private theorem thirdAt_prefix_eq {P : Type u} [LinearOrder P]
    {ys xs : List (Seg P)} (hpre : ys <+: xs) {z : Center P} {d : Dir} {k : Nat}
    (hstop : z.stop ≤ ys.length) (hk : k + 1 < ys.length) :
    z.thirdAt d xs k = z.thirdAt d ys k := by
  have hge3 : z.start + 3 ≤ z.stop := by
    simp only [Center.stop, Center.cover, List.length_cons]
    omega
  by_cases h1 : k = z.stop - 1
  · subst h1
    unfold Center.thirdAt Center.firstShapeIndex?
    simp only [List.find?_cons, List.find?_nil]
    rw [thirdShapeAt_prefix_eq hpre hstop hk]
    cases hsh : z.thirdShapeAt d ys (z.stop - 1) with
    | true => simp
    | false =>
      cases z.thirdShapeAt d xs z.stop <;> cases z.thirdShapeAt d ys z.stop <;>
        simp [show z.stop ≠ z.stop - 1 by omega]
  · by_cases h2 : k = z.stop
    · subst h2
      unfold Center.thirdAt Center.firstShapeIndex?
      simp only [List.find?_cons, List.find?_nil]
      rw [thirdShapeAt_prefix_eq hpre hstop (by omega),
        thirdShapeAt_prefix_eq hpre hstop hk]
    · have hf : ∀ zs : List (Seg P), z.thirdAt d zs k = false := by
        intro zs
        cases ht : z.thirdAt d zs k with
        | false => rfl
        | true =>
          have hpos := Chan.Proofs.CenterBasics.thirdShapeAt_position
            (Chan.Proofs.CenterBasics.thirdAt_imp_thirdShapeAt ht)
          omega
      rw [hf xs, hf ys]

private theorem hasExpansionAfter_take_eq_false {P : Type u} [LinearOrder P]
    (xs : List (Seg P)) (z : Center P) {k t : Nat} (ht : t ≤ k + 2) :
    hasExpansionAfter (xs.take t) z k = false := by
  unfold hasExpansionAfter
  cases hfs : firstSeedFrom (xs.take t) (k + 1) with
  | none => rfl
  | some n =>
    exfalso
    have hinfo := Chan.Proofs.InterfaceLaws.firstSeedFrom_info hfs
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hinfo.2.1
    have hlen := Chan.Proofs.InterfaceLaws.window?_le_len hw
    have htl : (xs.take t).length ≤ t := List.length_take_le t xs
    omega

private theorem findSome?_range_first {α : Type _} (n t0 : Nat) (f : Nat → Option α) {v : α}
    (ht0 : t0 < n) (hbefore : ∀ t < t0, f t = none) (hat : f t0 = some v) :
    (List.range n).findSome? f = some v := by
  have hsplit : List.range n = List.range t0 ++ t0 :: (List.range (n - t0 - 1)).map (t0 + 1 + ·) := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi _
      simp only [List.length_range] at hi
      rw [List.getElem_range]
      by_cases hlt : i < t0
      · rw [List.getElem_append_left (by simp; omega), List.getElem_range]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_range]
        by_cases heq : i = t0
        · subst heq; simp
        · obtain ⟨d, rfl⟩ : ∃ d, i = t0 + (d + 1) := ⟨i - t0 - 1, by omega⟩
          simp only [Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
          omega
  rw [hsplit]
  have hnone : ∀ l : List Nat, (∀ x ∈ l, f x = none) → ∀ rest, (l ++ rest).findSome? f = rest.findSome? f := by
    intro l hl rest
    induction l with
    | nil => rfl
    | cons a as ih =>
      simp only [List.cons_append, List.findSome?_cons, hl a List.mem_cons_self]
      exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
  rw [hnone (List.range t0) (fun x hx => hbefore x (List.mem_range.mp hx))]
  simp [hat]

public section

/-- 对任意 `Type 0` 线性序价格载体、任意段列 `xs` 与任意起点 `seed`，
在线扫描器 `firstOnlineBreakOrExpand? xs seed true`（`requireThird = true` 档，
要求正式第三类事件）等于从 `seed` 起最大延伸枢 `Center.window? xs seed (seed + extRun xs seed)` 经 `z.departureIndex? .up xs <|> z.departureIndex? .down xs` 映射为 `(z.stop, false)` 的结果。 -/
theorem firstOnlineBreakOrExpand_true_eq_departureIndex {P : Type} [LinearOrder P]
    (xs : List (Seg P)) (seed : Nat) :
    firstOnlineBreakOrExpand? xs seed true =
      (Center.window? xs seed (seed + extRun xs seed)).bind fun z =>
        (z.departureIndex? .up xs <|> z.departureIndex? .down xs).map fun _ =>
          (z.stop, false) := by
  have hprefix_hit : ∀ t ≤ xs.length, ∀ v,
      firstBreakOrExpand? (xs.take t) seed true = some v →
      ∃ z k,
        Center.window? xs seed (seed + extRun xs seed) = some z ∧
        (z.departureIndex? .up xs <|> z.departureIndex? .down xs) = some k ∧
        k + 2 ≤ t ∧ v = (z.stop, hasExpansionAfter (xs.take t) z k) := by
    intro t ht v hv
    rw [firstBreakOrExpand_true_eq_departureIndex] at hv
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hv
    obtain ⟨z, hw_t, k, hdep_t, rfl⟩ := hv
    have hpre : xs.take t <+: xs := List.take_prefix t xs
    have hlen_t : (xs.take t).length = t := by simp [ht]
    have hd_ex : ∃ d, z.thirdAt d (xs.take t) k = true := by
      cases hu : z.departureIndex? .up (xs.take t) with
      | some ku =>
        rw [hu] at hdep_t
        simp at hdep_t
        subst hdep_t
        exact ⟨.up, (Chan.Proofs.CenterBasics.departureIndex?_eq_some_iff z .up (xs.take t) ku).mp hu⟩
      | none =>
        rw [hu] at hdep_t
        simp at hdep_t
        exact ⟨.down, (Chan.Proofs.CenterBasics.departureIndex?_eq_some_iff z .down (xs.take t) k).mp hdep_t⟩
    obtain ⟨d, htd_t⟩ := hd_ex
    obtain ⟨leave, back, _, hb_t, _⟩ := thirdAt_exists_segs htd_t
    have hk2_le : k + 2 ≤ t := by
      have := (List.getElem?_eq_some_iff.mp hb_t).1
      omega
    have hstop_s : ∃ s, (xs.take t)[z.stop]? = some s ∧ ¬ z.extendsWith s := by
      cases d with
      | up =>
        have hu := (Chan.Proofs.CenterBasics.departureIndex?_eq_some_iff z .up (xs.take t) k).mpr htd_t
        obtain ⟨s, hs, hlu⟩ := Chan.Proofs.InterfaceLaws.departureIndex?_up_at_stop hu
        exact ⟨s, hs, (Chan.Proofs.CenterBasics.not_extendsWith_iff z s).mpr (Or.inl hlu)⟩
      | down =>
        have hd := (Chan.Proofs.CenterBasics.departureIndex?_eq_some_iff z .down (xs.take t) k).mpr htd_t
        obtain ⟨s, hs, hld⟩ := Chan.Proofs.InterfaceLaws.departureIndex?_down_at_stop hd
        exact ⟨s, hs, (Chan.Proofs.CenterBasics.not_extendsWith_iff z s).mpr (Or.inr hld)⟩
    obtain ⟨s, hs_t, hnoext⟩ := hstop_s
    have hext_eq : extRun xs seed = extRun (xs.take t) seed :=
      extRun_prefix_eq hpre hw_t hs_t hnoext
    have hw_len := Chan.Proofs.InterfaceLaws.window?_le_len hw_t
    have hw_xs : Center.window? xs seed (seed + extRun xs seed) = some z := by
      rw [hext_eq, Chan.Proofs.InterfaceLaws.window?_prefix hpre hw_len.2, hw_t]
    have hstop_le : z.stop ≤ (xs.take t).length := by
      have hcov := Chan.Proofs.CenterBasics.window?_cover hw_t
      have hcov_len : z.cover.length = extRun (xs.take t) seed := by
        rw [hcov.2]; simp [List.extract]; omega
      simp only [Center.stop, hcov.1, hcov_len]
      exact hw_len.2
    have htd_xs : z.thirdAt d xs k = true := by
      rw [thirdAt_prefix_eq hpre hstop_le (by omega)]
      exact htd_t
    have hdep_xs : (z.departureIndex? .up xs <|> z.departureIndex? .down xs) = some k := by
      cases d with
      | up =>
        have hu := (Chan.Proofs.CenterBasics.departureIndex?_eq_some_iff z .up xs k).mpr htd_xs
        simp [hu]
      | down =>
        have hd := (Chan.Proofs.CenterBasics.departureIndex?_eq_some_iff z .down xs k).mpr htd_xs
        have hu : z.departureIndex? .up xs = none := by
          cases hu' : z.departureIndex? .up xs with
          | none => rfl
          | some ku =>
            exfalso
            exact Chan.Proofs.CenterBasics.departureIndex?_up_down_exclusive z xs
              ⟨by simp [hu'], by simp [hd]⟩
        simp [hu, hd]
    exact ⟨z, k, hw_xs, hdep_xs, hk2_le, rfl⟩
  unfold firstOnlineBreakOrExpand?
  cases hw : Center.window? xs seed (seed + extRun xs seed) with
  | none =>
    simp only [Option.bind_none]
    have hall : ∀ t ∈ List.range (xs.length + 1), firstBreakOrExpand? (xs.take t) seed true = none := by
      intro t ht
      cases hft : firstBreakOrExpand? (xs.take t) seed true with
      | none => rfl
      | some v =>
        obtain ⟨z, _, hw', _, _, _⟩ := hprefix_hit t (by have := List.mem_range.mp ht; omega) v hft
        rw [hw] at hw'; cases hw'
    exact List.findSome?_eq_none_iff.mpr hall
  | some z =>
    simp only [Option.bind_some]
    cases hdep : z.departureIndex? .up xs <|> z.departureIndex? .down xs with
    | none =>
      simp only [Option.map_none]
      have hall : ∀ t ∈ List.range (xs.length + 1), firstBreakOrExpand? (xs.take t) seed true = none := by
        intro t ht
        cases hft : firstBreakOrExpand? (xs.take t) seed true with
        | none => rfl
        | some v =>
          obtain ⟨z', k', hw', hdep', _, _⟩ := hprefix_hit t (by have := List.mem_range.mp ht; omega) v hft
          rw [hw] at hw'; cases hw'
          rw [hdep] at hdep'; cases hdep'
      exact List.findSome?_eq_none_iff.mpr hall
    | some k =>
      simp only [Option.map_some]
      have hd_ex : ∃ d, z.thirdAt d xs k = true := by
        cases hu : z.departureIndex? .up xs with
        | some ku =>
          rw [hu] at hdep
          simp at hdep
          subst hdep
          exact ⟨.up, (Chan.Proofs.CenterBasics.departureIndex?_eq_some_iff z .up xs ku).mp hu⟩
        | none =>
          rw [hu] at hdep
          simp at hdep
          exact ⟨.down, (Chan.Proofs.CenterBasics.departureIndex?_eq_some_iff z .down xs k).mp hdep⟩
      obtain ⟨d, htd⟩ := hd_ex
      obtain ⟨leave, back, _, hb, _⟩ := thirdAt_exists_segs htd
      have hk2_le : k + 2 ≤ xs.length := by
        have := (List.getElem?_eq_some_iff.mp hb).1
        omega
      have hstop_s : ∃ s, xs[z.stop]? = some s ∧ ¬ z.extendsWith s := by
        cases d with
        | up =>
          have hu := (Chan.Proofs.CenterBasics.departureIndex?_eq_some_iff z .up xs k).mpr htd
          obtain ⟨s, hs, hlu⟩ := Chan.Proofs.InterfaceLaws.departureIndex?_up_at_stop hu
          exact ⟨s, hs, (Chan.Proofs.CenterBasics.not_extendsWith_iff z s).mpr (Or.inl hlu)⟩
        | down =>
          have hd := (Chan.Proofs.CenterBasics.departureIndex?_eq_some_iff z .down xs k).mpr htd
          obtain ⟨s, hs, hld⟩ := Chan.Proofs.InterfaceLaws.departureIndex?_down_at_stop hd
          exact ⟨s, hs, (Chan.Proofs.CenterBasics.not_extendsWith_iff z s).mpr (Or.inr hld)⟩
      obtain ⟨s, hs, hnoext⟩ := hstop_s
      have hpos := Chan.Proofs.CenterBasics.thirdShapeAt_position
        (Chan.Proofs.CenterBasics.thirdAt_imp_thirdShapeAt htd)
      have hstop_lt : z.stop + 1 ≤ k + 2 := by omega
      apply findSome?_range_first (xs.length + 1) (k + 2) _ (by omega)
      · intro t ht
        cases hft : firstBreakOrExpand? (xs.take t) seed true with
        | none => rfl
        | some v =>
          obtain ⟨z', k', hw', hdep', hk2', _⟩ := hprefix_hit t (by omega) v hft
          rw [hw] at hw'; cases hw'
          rw [hdep] at hdep'; cases hdep'
          omega
      · rw [firstBreakOrExpand_true_eq_departureIndex]
        have hext_t : extRun (xs.take (k + 2)) seed = extRun xs seed :=
          extRun_take_eq hw hs hnoext hstop_lt
        have hpre : xs.take (k + 2) <+: xs := List.take_prefix (k + 2) xs
        have hlen_t : (xs.take (k + 2)).length = k + 2 := by simp [hk2_le]
        have hcov := Chan.Proofs.CenterBasics.window?_cover hw
        have hcov_len : z.cover.length = extRun xs seed := by
          rw [hcov.2]; simp [List.extract]
          have := (Chan.Proofs.InterfaceLaws.window?_le_len hw).2
          omega
        have hstop_eq : z.stop = seed + extRun xs seed := by
          simp only [Center.stop, hcov.1, hcov_len]
        have hw_t : Center.window? (xs.take (k + 2)) seed (seed + extRun (xs.take (k + 2)) seed) = some z := by
          rw [hext_t, ← Chan.Proofs.InterfaceLaws.window?_prefix hpre (by omega : seed + extRun xs seed ≤ (xs.take (k + 2)).length), hw]
        have htd_t : z.thirdAt d (xs.take (k + 2)) k = true := by
          rw [← thirdAt_prefix_eq hpre (by omega) (by omega)]
          exact htd
        have hdep_t : (z.departureIndex? .up (xs.take (k + 2)) <|> z.departureIndex? .down (xs.take (k + 2))) = some k := by
          cases d with
          | up =>
            have hu := (Chan.Proofs.CenterBasics.departureIndex?_eq_some_iff z .up (xs.take (k + 2)) k).mpr htd_t
            simp [hu]
          | down =>
            have hd := (Chan.Proofs.CenterBasics.departureIndex?_eq_some_iff z .down (xs.take (k + 2)) k).mpr htd_t
            have hu : z.departureIndex? .up (xs.take (k + 2)) = none := by
              cases hu' : z.departureIndex? .up (xs.take (k + 2)) with
              | none => rfl
              | some ku =>
                exfalso
                exact Chan.Proofs.CenterBasics.departureIndex?_up_down_exclusive z (xs.take (k + 2))
                  ⟨by simp [hu'], by simp [hd]⟩
            simp [hu, hd]
        rw [hw_t, Option.bind_some, hdep_t, Option.map_some,
          hasExpansionAfter_take_eq_false xs z (le_refl _)]

end

/-! ## 私有辅助引理：`Zigzag` 折线与离线扫描器 `false`、`true` 档一致 -/

private theorem zigzag_alternating {P : Type u} [LinearOrder P] (z : Zigzag P) :
    Chan.Proofs.Fm10bExpandBranch.Alternating z.val.items := by
  intro n a b ha hb
  have hflip := Chan.Proofs.AltBasics.altSeq_adjacent_dir z.val ha hb
  cases ha_dir : a.dir <;> simp [ha_dir, Dir.flip] at hflip <;> simp [hflip]

private theorem zigzag_joined {P : Type u} [LinearOrder P] (z : Zigzag P) :
    Chan.Proofs.Fm10bExpandBranch.Joined z.val.items := by
  intro n a b ha hb
  obtain ⟨hn, ha'⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hn1, hb'⟩ := List.getElem?_eq_some_iff.mp hb
  have hmem : (a, b) ∈ z.val.items.zip z.val.items.tail := by
    have hlt : n < (z.val.items.zip z.val.items.tail).length := by
      simp [List.length_zip, List.length_tail]
      omega
    have hget : (z.val.items.zip z.val.items.tail)[n]'hlt = (a, b) := by
      simp only [List.getElem_zip, List.getElem_tail, ha', hb']
    rw [← hget]
    exact List.getElem_mem hlt
  exact z.property (a, b) hmem

private theorem scanStep_true_of_false_none {P : Type u} [LinearOrder P]
    {gate : Center P → Nat → Bool} {xs : List (Seg P)} {c : Center P} {k : Nat}
    (h : Chan.Proofs.Fm10bExpandBranch.scanStep gate xs c false k = none) :
    Chan.Proofs.Fm10bExpandBranch.scanStep gate xs c true k = none := by
  unfold Chan.Proofs.Fm10bExpandBranch.scanStep at h ⊢
  simp only [Bind.bind, Option.bind] at h ⊢
  cases hl : xs[k]? with
  | none => rfl
  | some leave =>
    rw [hl] at h; dsimp only at h ⊢
    cases hb : xs[k + 1]? with
    | none => rfl
    | some back =>
      rw [hb] at h; dsimp only at h ⊢
      cases hth : c.thirdAt back.dir.flip xs k with
      | true => simp [hth] at h
      | false => simp

private theorem scanStep_true_of_false_some_not_expand {P : Type u} [LinearOrder P]
    {gate : Center P → Nat → Bool} {xs : List (Seg P)} {c : Center P} {k : Nat}
    {hit : Chan.Proofs.Fm10bExpandBranch.ScanHit P}
    (h : Chan.Proofs.Fm10bExpandBranch.scanStep gate xs c false k = some hit)
    (hbr : hit.branch ≠ .viaExpand) :
    Chan.Proofs.Fm10bExpandBranch.scanStep gate xs c true k = some hit := by
  unfold Chan.Proofs.Fm10bExpandBranch.scanStep at h ⊢
  simp only [Bind.bind, Option.bind] at h ⊢
  cases hl : xs[k]? with
  | none => simp [hl] at h
  | some leave =>
    rw [hl] at h; dsimp only at h ⊢
    cases hb : xs[k + 1]? with
    | none => simp [hb] at h
    | some back =>
      rw [hb] at h; dsimp only at h ⊢
      cases hside : back.dir.flip <;> rw [hside] at h <;> dsimp only at h ⊢
      · cases hth : c.thirdAt .up xs k with
        | true => rw [hth] at h; simpa [hth] using h
        | false =>
          rw [hth] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          split at h
          · cases h; exact False.elim (hbr rfl)
          · cases h
      · cases hth : c.thirdAt .down xs k with
        | true => rw [hth] at h; simpa [hth] using h
        | false =>
          rw [hth] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          split at h
          · cases h; exact False.elim (hbr rfl)
          · cases h

private theorem findSome?_scanStep_false_eq_true_of_none {P : Type u} [LinearOrder P]
    {gate : Center P → Nat → Bool} {xs : List (Seg P)} {c : Center P} (l : List Nat)
    (h : l.findSome? (Chan.Proofs.Fm10bExpandBranch.scanStep gate xs c false) = none) :
    l.findSome? (Chan.Proofs.Fm10bExpandBranch.scanStep gate xs c true) = none := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.findSome?_cons] at h ⊢
    cases ha : Chan.Proofs.Fm10bExpandBranch.scanStep gate xs c false a with
    | some v => simp [ha] at h
    | none =>
      rw [ha] at h
      rw [scanStep_true_of_false_none ha]
      exact ih h

private theorem findSome?_scanStep_false_eq_true_of_some {P : Type u} [LinearOrder P]
    {gate : Center P → Nat → Bool} {xs : List (Seg P)} {c : Center P} (l : List Nat)
    {hit : Chan.Proofs.Fm10bExpandBranch.ScanHit P}
    (h : l.findSome? (Chan.Proofs.Fm10bExpandBranch.scanStep gate xs c false) = some hit)
    (hbr : hit.branch ≠ .viaExpand) :
    l.findSome? (Chan.Proofs.Fm10bExpandBranch.scanStep gate xs c true) = some hit := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    simp only [List.findSome?_cons] at h ⊢
    cases ha : Chan.Proofs.Fm10bExpandBranch.scanStep gate xs c false a with
    | some v =>
      rw [ha] at h
      cases h
      rw [scanStep_true_of_false_some_not_expand ha hbr]
    | none =>
      rw [ha] at h
      rw [scanStep_true_of_false_none ha]
      exact ih h

public section

/-- 对任意 `Type 0` 线性序价格载体上的共端交替折线 `z : Zigzag P` 与任意起点 `seed`，
离线扫描器 `firstBreakOrExpand? z.val.items seed false`（允许不经正式第三类事件而由越核扩展闭合）与 `firstBreakOrExpand? z.val.items seed true`（要求正式第三类事件）相等。 -/
theorem firstBreakOrExpand_false_eq_true_of_zigzag {P : Type} [LinearOrder P]
    (z : Zigzag P) (seed : Nat) :
    firstBreakOrExpand? z.val.items seed false =
      firstBreakOrExpand? z.val.items seed true := by
  rw [Chan.Proofs.Fm10bExpandBranch.firstBreakOrExpandB_eq_scanHitB,
    Chan.Proofs.Fm10bExpandBranch.firstBreakOrExpandB_eq_scanHitB]
  congr 1
  cases hf : Chan.Proofs.Fm10bExpandBranch.scanHitB? z.val.items seed false with
  | none =>
    symm
    unfold Chan.Proofs.Fm10bExpandBranch.scanHitB? Chan.Proofs.Fm10bExpandBranch.scanHitWith? at hf ⊢
    simp only [Bind.bind, Option.bind] at hf ⊢
    cases hw : Center.window? z.val.items seed (seed + extRun z.val.items seed) with
    | none => rfl
    | some c =>
      rw [hw] at hf; dsimp only at hf ⊢
      cases hn : z.val.items[c.stop]? with
      | none => rfl
      | some next =>
        rw [hn] at hf; dsimp only at hf ⊢
        by_cases hext : decide (c.extendsWith next) = true
        · simp only [hext, ↓reduceIte]
        · simp only [hext, Bool.false_eq_true, ↓reduceIte] at hf ⊢
          exact findSome?_scanStep_false_eq_true_of_none _ hf
  | some hit =>
    have hbr := Chan.Proofs.Fm10bExpandBranch.expandB_unreachable_on_zigzag
      (zigzag_alternating z) (zigzag_joined z) hf
    symm
    unfold Chan.Proofs.Fm10bExpandBranch.scanHitB? Chan.Proofs.Fm10bExpandBranch.scanHitWith? at hf ⊢
    simp only [Bind.bind, Option.bind] at hf ⊢
    cases hw : Center.window? z.val.items seed (seed + extRun z.val.items seed) with
    | none => simp [hw] at hf
    | some c =>
      rw [hw] at hf; dsimp only at hf ⊢
      cases hn : z.val.items[c.stop]? with
      | none => simp [hn] at hf
      | some next =>
        rw [hn] at hf; dsimp only at hf ⊢
        by_cases hext : decide (c.extendsWith next) = true
        · simp only [hext, ↓reduceIte] at hf; cases hf
        · simp only [hext, Bool.false_eq_true, ↓reduceIte] at hf ⊢
          exact findSome?_scanStep_false_eq_true_of_some _ hf hbr

/-! ## 途径二 `earlyTimingPullback` 与升级块分流 -/

/-- 当途径二判定 `earlyTimingPullback xs seed j = true` 时，必有 `j ≤ xs.length`，且存在方向 `d`、下标 `k` 与 `n`、
原段列 `xs` 上窗口 `[seed, z.stop)` 内覆盖段数不超过 9 的前枢 `z`（`Center.window? xs seed z.stop = some z`）与窗口 `[n, j)` 内覆盖段数不超过 9 的后枢 `next`（`Center.window? xs n j = some next`），
满足正式第三类事件 `z.thirdAt d xs k = true`、离开后首个成核点 `firstSeedFrom xs (k + 1) = some n`，
以及按 `zZone` 的扩展关系 `relPos z.zZone next.zZone = .expansionUp ∨ relPos z.zZone next.zZone = .expansionDown`。 -/
theorem earlyTimingPullback_implies_third_and_zZone_expansion {P : Type u} [LinearOrder P]
    {xs : List (Seg P)} {seed j : Nat}
    (h : earlyTimingPullback xs seed j = true) :
    j ≤ xs.length ∧
    ∃ (z next : Center P) (d : Dir) (k n : Nat),
      Center.window? xs seed z.stop = some z ∧
      z.cover.length ≤ 9 ∧
      z.thirdAt d xs k = true ∧
      firstSeedFrom xs (k + 1) = some n ∧
      Center.window? xs n j = some next ∧
      next.cover.length ≤ 9 ∧
      (relPos z.zZone next.zZone = .expansionUp ∨ relPos z.zZone next.zZone = .expansionDown) := by
  unfold earlyTimingPullback at h
  dsimp only at h
  obtain ⟨extra, hextra_mem, hextra⟩ := List.any_eq_true.mp h
  have hextra_lt : extra < 7 := List.mem_range.mp hextra_mem
  set ys := xs.take j
  have hpre : ys <+: xs := List.take_prefix j xs
  cases hwz : Center.window? ys seed (seed + 3 + extra) with
  | none => simp [hwz] at hextra
  | some z =>
    rw [hwz] at hextra
    dsimp only at hextra
    cases hbn : (z.departureIndex? .up ys <|> z.departureIndex? .down ys).bind
        (fun k => firstSeedFrom ys (k + 1)) with
    | none => rw [hbn] at hextra; simp at hextra
    | some n =>
      rw [hbn] at hextra
      simp only [Option.any_some] at hextra
      obtain ⟨k, hdep, hfs_ys⟩ := Option.bind_eq_some_iff.mp hbn
      cases hwn : Center.window? ys n j with
      | none => simp [hwn] at hextra
      | some next =>
        rw [hwn] at hextra
        simp only [Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at hextra
        obtain ⟨hnext_le9, hexp⟩ := hextra
        have hwn_len := Chan.Proofs.InterfaceLaws.window?_le_len hwn
        have hj_le_ys : j ≤ ys.length := hwn_len.2
        have hys_le_xs : ys.length ≤ xs.length := hpre.length_le
        have hj_le_xs : j ≤ xs.length := le_trans hj_le_ys hys_le_xs
        have hys_len : ys.length = j := by simp [ys, hj_le_xs]
        have hwz_cov := Chan.Proofs.CenterBasics.window?_cover hwz
        have hwz_len := Chan.Proofs.InterfaceLaws.window?_le_len hwz
        have hz_cov_len : z.cover.length = 3 + extra := by
          rw [hwz_cov.2]; simp [List.extract]; omega
        have hz_stop : z.stop = seed + 3 + extra := by
          simp only [Center.stop, hwz_cov.1, hz_cov_len]; omega
        have hz_le9 : z.cover.length ≤ 9 := by omega
        have hwz_xs : Center.window? xs seed z.stop = some z := by
          rw [hz_stop, Chan.Proofs.InterfaceLaws.window?_prefix hpre hwz_len.2, hwz]
        have hwn_xs : Center.window? xs n j = some next := by
          rw [Chan.Proofs.InterfaceLaws.window?_prefix hpre hj_le_ys, hwn]
        have hfs_xs : firstSeedFrom xs (k + 1) = some n :=
          Chan.Proofs.InterfaceLaws.firstSeedFrom_prefix hpre hfs_ys
        have hfs_info := Chan.Proofs.InterfaceLaws.firstSeedFrom_info hfs_ys
        have hd_ex : ∃ d, z.thirdAt d ys k = true := by
          cases hu : z.departureIndex? .up ys with
          | some ku =>
            rw [hu] at hdep; simp at hdep; subst hdep
            exact ⟨.up, (Chan.Proofs.CenterBasics.departureIndex?_eq_some_iff z .up ys ku).mp hu⟩
          | none =>
            rw [hu] at hdep; simp at hdep
            exact ⟨.down, (Chan.Proofs.CenterBasics.departureIndex?_eq_some_iff z .down ys k).mp hdep⟩
        obtain ⟨d, htd_ys⟩ := hd_ex
        have htd_xs : z.thirdAt d xs k = true := by
          rw [thirdAt_prefix_eq hpre (by omega) (by omega)]
          exact htd_ys
        have hrel : relPos z.zZone next.zZone = .expansionUp ∨
            relPos z.zZone next.zZone = .expansionDown := by
          unfold expandsWith at hexp
          cases hr : relPos z.zZone next.zZone <;> simp [hr] at hexp
          · exact Or.inl rfl
          · exact Or.inr rfl
        exact ⟨hj_le_xs, z, next, d, k, n, hwz_xs, hz_le9, htd_xs, hfs_xs, hwn_xs, hnext_le9, hrel⟩

/-- 对任意参数档 `p : CarryNineParams`（覆盖全部 8 组参数组合），若 `carryClass p xs past i j = some 1`，
则存在 `seed` 使 `carrySeed? p xs (carryStart p i) = some seed`，且至少满足以下两支之一：途径一九段进位（`j = seed + 9`、
`(Center.window? xs seed (seed + 9)).isSome = true` 且 `nineAt xs seed = true`），
或途径二回拉（`earlyTimingPullback xs seed j = true` 且块内延伸界 `blockExtWithin p.carryBound (xs.extract i j) = true`）。 -/
theorem carryNine_upgrade_cases {P : Type u} [LinearOrder P]
    (p : CarryNineParams) {xs : List (Seg P)} {past : List Nat} {i j : Nat}
    (h : carryClass p xs past i j = some 1) :
    ∃ seed, carrySeed? p xs (carryStart p i) = some seed ∧
      ((j = seed + 9 ∧ (Center.window? xs seed (seed + 9)).isSome = true ∧ nineAt xs seed = true) ∨
       (earlyTimingPullback xs seed j = true ∧ blockExtWithin p.carryBound (xs.extract i j) = true)) := by
  unfold carryClass at h
  cases hs : carrySeed? p xs (carryStart p i) with
  | none => simp [hs] at h
  | some seed =>
    simp only [hs, Option.bind_eq_bind, Option.bind_some] at h
    refine ⟨seed, rfl, ?_⟩
    split at h
    · cases h
    · split at h
      · rename_i hcap
        have hwin9 := (Bool.and_eq_true_iff.mp hcap).2
        split at h
        · cases h
        · rename_i hne
          have hjeq : j = seed + 9 := by simpa using hne
          split at h
          · rename_i hnine
            have hne' : nineEnd? p xs seed = some j := beq_iff_eq.mp hnine
            unfold nineEnd? at hne'
            cases hna : nineAt xs seed with
            | false => simp [hna] at hne'
            | true => exact Or.inl ⟨hjeq, hwin9, rfl⟩
          · split at h <;> cases h
      · split at h
        · rename_i hpb
          exact Or.inr (Bool.and_eq_true_iff.mp hpb)
        · split at h
          · cases h
          · cases htim : p.timing with
            | seeded =>
              simp only [htim] at h
              split at h <;> cases h
            | coreBroken =>
              simp only [htim] at h
              cases hw : Center.window? xs seed j with
              | none => simp [hw] at h
              | some z =>
                cases hl : xs[j]? with
                | none => simp [hw, hl] at h
                | some leave =>
                  simp only [hw, hl] at h
                  split at h <;> cases h

end

/-! ## 私有辅助引理：`StandardUpPrices` 首段向下七段上涨折线 -/

private theorem segFromPair_up {P : Type u} [LinearOrder P] {a b : P} (h : a < b) (i : Nat) :
    (segFromPair a b i).dir = .up ∧
    (segFromPair a b i).range.lo = a ∧
    (segFromPair a b i).range.hi = b := by
  simp [segFromPair, Seg.ofBounds, h, min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)]

private theorem segFromPair_down {P : Type u} [LinearOrder P] {a b : P} (h : b < a) (i : Nat) :
    (segFromPair a b i).dir = .down ∧
    (segFromPair a b i).range.lo = b ∧
    (segFromPair a b i).range.hi = a := by
  have hnot : ¬ a < b := not_lt_of_gt h
  simp [segFromPair, Seg.ofBounds, hnot, min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)]

private theorem standardUp_geometry {P : Type u} [LinearOrder P]
    {p0 p1 p2 p3 p4 p5 p6 p7 : P}
    (h : StandardUpPrices p0 p1 p2 p3 p4 p5 p6 p7) :
    let xs := polySegs [p0, p1, p2, p3, p4, p5, p6, p7]
    (∃ z0 : Center P, Center.window? xs 0 3 = some z0 ∧ z0.extendsWith (segFromPair p3 p4 3)) ∧
    (∃ z1 z2 : Center P,
      Center.window? xs 0 4 = some z1 ∧
      Center.window? xs 4 7 = some z2 ∧
      ¬ z1.extendsWith (segFromPair p4 p5 4) ∧
      relPos z1.zone z2.zone = .expansionUp ∧
      relPos z1.zZone z2.zZone = .separatedUp ∧
      expandsWith z1 z2 = false) ∧
    (∀ j, 5 ≤ j → Center.window? xs 0 j = none) := by
  obtain ⟨h10, h12, h32, h34, h54, h56, h76, h30, h74, hsep⟩ := h
  have hp0_lt_p5 : p0 < p5 :=
    lt_of_le_of_lt (le_max_left p0 p2) (lt_of_lt_of_le hsep (min_le_left p5 p7))
  have hp2_lt_p5 : p2 < p5 :=
    lt_of_le_of_lt (le_max_right p0 p2) (lt_of_lt_of_le hsep (min_le_left p5 p7))
  have hp0_lt_p4 : p0 < p4 := lt_trans hp0_lt_p5 h54
  have hp2_lt_p4 : p2 < p4 := lt_trans hp2_lt_p5 h54
  set s0 := segFromPair p0 p1 0
  set s1 := segFromPair p1 p2 1
  set s2 := segFromPair p2 p3 2
  set s3 := segFromPair p3 p4 3
  set s4 := segFromPair p4 p5 4
  set s5 := segFromPair p5 p6 5
  set s6 := segFromPair p6 p7 6
  have hxs : polySegs [p0, p1, p2, p3, p4, p5, p6, p7] = [s0, s1, s2, s3, s4, s5, s6] := rfl
  have hs0 : s0.dir = .down ∧ s0.range.lo = p1 ∧ s0.range.hi = p0 := segFromPair_down h10 0
  have hs1 : s1.dir = .up ∧ s1.range.lo = p1 ∧ s1.range.hi = p2 := segFromPair_up h12 1
  have hs2 : s2.dir = .down ∧ s2.range.lo = p3 ∧ s2.range.hi = p2 := segFromPair_down h32 2
  have hs3 : s3.dir = .up ∧ s3.range.lo = p3 ∧ s3.range.hi = p4 := segFromPair_up h34 3
  have hs4 : s4.dir = .down ∧ s4.range.lo = p5 ∧ s4.range.hi = p4 := segFromPair_down h54 4
  have hs5 : s5.dir = .up ∧ s5.range.lo = p5 ∧ s5.range.hi = p6 := segFromPair_up h56 5
  have hs6 : s6.dir = .down ∧ s6.range.lo = p7 ∧ s6.range.hi = p6 := segFromPair_down h76 6
  have hsb1_lo : (seedBounds s0 s1 s2).1 = max p1 p3 := by
    simp only [seedBounds, hs0.2.1, hs1.2.1, hs2.2.1, max_self]
  have hsb1_hi : (seedBounds s0 s1 s2).2 = min p0 p2 := by
    simp only [seedBounds, hs0.2.2, hs1.2.2, hs2.2.2]
    exact min_eq_left (min_le_right p0 p2)
  have hseed1 : (seedBounds s0 s1 s2).1 ≤ (seedBounds s0 s1 s2).2 := by
    rw [hsb1_lo, hsb1_hi]
    exact max_le (le_min (le_of_lt h10) (le_of_lt h12)) (le_min h30 (le_of_lt h32))
  have hs3_ov : overlaps ⟨(seedBounds s0 s1 s2).1, (seedBounds s0 s1 s2).2, hseed1⟩ s3.range := by
    change max (seedBounds s0 s1 s2).1 s3.range.lo ≤ min (seedBounds s0 s1 s2).2 s3.range.hi
    rw [hsb1_lo, hsb1_hi, hs3.2.1, hs3.2.2]
    have hlo : max (max p1 p3) p3 = max p1 p3 := max_eq_left (le_max_right p1 p3)
    have hhi : min (min p0 p2) p4 = min p0 p2 :=
      min_eq_left (le_trans (min_le_left p0 p2) (le_of_lt hp0_lt_p4))
    rw [hlo, hhi]
    exact max_le (le_min (le_of_lt h10) (le_of_lt h12)) (le_min h30 (le_of_lt h32))
  have hs4_not_ov : ¬ overlaps ⟨(seedBounds s0 s1 s2).1, (seedBounds s0 s1 s2).2, hseed1⟩ s4.range := by
    intro hov
    have hle : s4.range.lo ≤ (seedBounds s0 s1 s2).2 :=
      le_trans (le_max_right _ _) (le_trans hov (min_le_left _ _))
    rw [hs4.2.1, hsb1_hi] at hle
    exact not_lt_of_ge (le_trans hle (min_le_left p0 p2)) hp0_lt_p5
  have hsb2_lo : (seedBounds s4 s5 s6).1 = max p5 p7 := by
    simp only [seedBounds, hs4.2.1, hs5.2.1, hs6.2.1, max_self]
  have hsb2_hi : (seedBounds s4 s5 s6).2 = min p4 p6 := by
    simp only [seedBounds, hs4.2.2, hs5.2.2, hs6.2.2]
    exact min_eq_left (min_le_right p4 p6)
  have hseed2 : (seedBounds s4 s5 s6).1 ≤ (seedBounds s4 s5 s6).2 := by
    rw [hsb2_lo, hsb2_hi]
    exact max_le (le_min (le_of_lt h54) (le_of_lt h56)) (le_min h74 (le_of_lt h76))
  let z0 : Center P := ⟨0, s0, s1, s2, [], hseed1, by simp⟩
  let z1 : Center P := ⟨0, s0, s1, s2, [s3], hseed1, by simpa using hs3_ov⟩
  let z2 : Center P := ⟨4, s4, s5, s6, [], hseed2, by simp⟩
  have hw0 : Center.window? (polySegs [p0, p1, p2, p3, p4, p5, p6, p7]) 0 3 = some z0 := by
    rw [hxs]
    unfold Center.window?
    simp only [List.length_cons, List.length_nil, show ¬ (3 > 7) by omega, ↓reduceIte]
    have hex : ([s0, s1, s2, s3, s4, s5, s6] : List (Seg P)).extract 0 3 = [s0, s1, s2] := rfl
    rw [hex]; dsimp only
    rw [dite_eq_left hseed1]
    have he : ∀ s ∈ ([] : List (Seg P)), overlaps ⟨_, _, hseed1⟩ s.range := by simp
    rw [dite_eq_left he]
  have hw1 : Center.window? (polySegs [p0, p1, p2, p3, p4, p5, p6, p7]) 0 4 = some z1 := by
    rw [hxs]
    unfold Center.window?
    simp only [List.length_cons, List.length_nil, show ¬ (4 > 7) by omega, ↓reduceIte]
    have hex : ([s0, s1, s2, s3, s4, s5, s6] : List (Seg P)).extract 0 4 = [s0, s1, s2, s3] := rfl
    rw [hex]; dsimp only
    rw [dite_eq_left hseed1]
    have he : ∀ s ∈ ([s3] : List (Seg P)), overlaps ⟨_, _, hseed1⟩ s.range := by simpa using hs3_ov
    rw [dite_eq_left he]
  have hw2 : Center.window? (polySegs [p0, p1, p2, p3, p4, p5, p6, p7]) 4 7 = some z2 := by
    rw [hxs]
    unfold Center.window?
    simp only [List.length_cons, List.length_nil, show ¬ (7 > 7) by omega, ↓reduceIte]
    have hex : ([s0, s1, s2, s3, s4, s5, s6] : List (Seg P)).extract 4 7 = [s4, s5, s6] := rfl
    rw [hex]; dsimp only
    rw [dite_eq_left hseed2]
    have he : ∀ s ∈ ([] : List (Seg P)), overlaps ⟨_, _, hseed2⟩ s.range := by simp
    rw [dite_eq_left he]
  have hz1_zSegs : z1.zSegs = [s0, s2] := by
    simp [Center.zSegs, Center.cover, z1, hs0.1, hs1.1, hs2.1, hs3.1]
  have hz2_zSegs : z2.zSegs = [s4, s6] := by
    simp [Center.zSegs, Center.cover, z2, hs4.1, hs5.1, hs6.1]
  have hz1_core_hi : z1.core.hi = min p0 p2 := hsb1_hi
  have hz2_core_lo : z2.core.lo = max p5 p7 := hsb2_lo
  have hcore_gap : gapUp z1.core z2.core := by
    change z1.core.hi < z2.core.lo
    rw [hz1_core_hi, hz2_core_lo]
    exact lt_of_le_of_lt (le_trans (min_le_left p0 p2) (le_max_left p0 p2))
      (lt_of_lt_of_le hsep (le_trans (min_le_left p5 p7) (le_max_left p5 p7)))
  have hz1_zZone_hi_le : z1.zZone.hull.hi ≤ max p0 p2 := by
    have hle : (⟨min p1 p3, max p0 p2,
        le_trans (min_le_left p1 p3) (le_trans (le_of_lt h10) (le_max_left p0 p2))⟩ : Bar P).contains
        z1.zZone.hull := by
      apply Chan.Proofs.CenterBasics.zZone_hull_minimal z1
      intro s hs
      rw [hz1_zSegs] at hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact ⟨by rw [hs0.2.1]; exact min_le_left p1 p3, by rw [hs0.2.2]; exact le_max_left p0 p2⟩
      · exact ⟨by rw [hs2.2.1]; exact min_le_right p1 p3, by rw [hs2.2.2]; exact le_max_right p0 p2⟩
    exact hle.2
  have hz2_zZone_lo_ge : min p5 p7 ≤ z2.zZone.hull.lo := by
    have hle : (⟨min p5 p7, max p4 p6,
        le_trans (min_le_left p5 p7) (le_trans (le_of_lt h54) (le_max_left p4 p6))⟩ : Bar P).contains
        z2.zZone.hull := by
      apply Chan.Proofs.CenterBasics.zZone_hull_minimal z2
      intro s hs
      rw [hz2_zSegs] at hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact ⟨by rw [hs4.2.1]; exact min_le_left p5 p7, by rw [hs4.2.2]; exact le_max_left p4 p6⟩
      · exact ⟨by rw [hs6.2.1]; exact min_le_right p5 p7, by rw [hs6.2.2]; exact le_max_right p4 p6⟩
    exact hle.1
  have hzZone_gap : gapUp z1.zZone.hull z2.zZone.hull :=
    lt_of_le_of_lt hz1_zZone_hi_le (lt_of_lt_of_le hsep hz2_zZone_lo_ge)
  have hrel_zZone : relPos z1.zZone z2.zZone = .separatedUp := by
    unfold relPos
    simp [hzZone_gap]
  have hexp_false : expandsWith z1 z2 = false := by
    simp [expandsWith, hrel_zZone]
  have hz1_zone_hi_ge : p4 ≤ z1.zone.hull.hi := by
    have hmem : s3 ∈ z1.cover := by simp [Center.cover, z1]
    have hc := (Chan.Proofs.CenterBasics.zone_hull_contains_cover z1 s3 hmem).2
    rw [hs3.2.2] at hc
    exact hc
  have hz2_zone_lo_le : z2.zone.hull.lo ≤ p5 := by
    have hmem : s4 ∈ z2.cover := by simp [Center.cover, z2]
    have hc := (Chan.Proofs.CenterBasics.zone_hull_contains_cover z2 s4 hmem).1
    rw [hs4.2.1] at hc
    exact hc
  have hzone_not_gapUp : ¬ gapUp z1.zone.hull z2.zone.hull := by
    intro hg
    exact not_lt_of_ge (le_trans hz2_zone_lo_le (le_trans (le_of_lt h54) hz1_zone_hi_ge)) hg
  have hzone_not_gapDown : ¬ gapDown z1.zone.hull z2.zone.hull := by
    intro hg
    have hc1 := (Chan.Proofs.CenterBasics.zone_hull_contains_cover z1 s0 (by simp [Center.cover, z1])).1
    have hc2 := (Chan.Proofs.CenterBasics.zone_hull_contains_cover z2 s4 (by simp [Center.cover, z2])).2
    have h1 : z1.zone.hull.lo ≤ p1 := by rw [hs0.2.1] at hc1; exact hc1
    have h2 : p4 ≤ z2.zone.hull.hi := by rw [hs4.2.2] at hc2; exact hc2
    have hlt : p1 < p4 := lt_trans h10 hp0_lt_p4
    exact not_lt_of_ge (le_trans h1 (le_trans (le_of_lt hlt) h2)) hg
  have hrel_zone : relPos z1.zone z2.zone = .expansionUp := by
    unfold relPos
    simp only [hzone_not_gapUp, hzone_not_gapDown, ↓reduceIte,
      Chan.Proofs.CenterBasics.zone_core z1, Chan.Proofs.CenterBasics.zone_core z2, hcore_gap]
  have hno_ge5 : ∀ j, 5 ≤ j → Center.window? (polySegs [p0, p1, p2, p3, p4, p5, p6, p7]) 0 j = none := by
    intro j hj
    cases hwj : Center.window? (polySegs [p0, p1, p2, p3, p4, p5, p6, p7]) 0 j with
    | none => rfl
    | some z =>
      exfalso
      have hlen := Chan.Proofs.InterfaceLaws.window?_le_len hwj
      have hcov := Chan.Proofs.CenterBasics.window?_cover hwj
      have hxs_len : (polySegs [p0, p1, p2, p3, p4, p5, p6, p7]).length = 7 := by rw [hxs]; rfl
      have hcases : j = 5 ∨ j = 6 ∨ j = 7 := by omega
      have hex_eq : z.a = s0 ∧ z.b = s1 ∧ z.c = s2 ∧ s4 ∈ z.more := by
        rcases hcases with rfl | rfl | rfl
        · have he : (polySegs [p0, p1, p2, p3, p4, p5, p6, p7]).extract 0 5 = [s0, s1, s2, s3, s4] := by
            rw [hxs]; rfl
          rw [he] at hcov
          simp only [Center.cover, List.cons.injEq] at hcov
          obtain ⟨ha, hb, hc, hm⟩ := hcov.2
          exact ⟨ha, hb, hc, by rw [hm]; simp⟩
        · have he : (polySegs [p0, p1, p2, p3, p4, p5, p6, p7]).extract 0 6 = [s0, s1, s2, s3, s4, s5] := by
            rw [hxs]; rfl
          rw [he] at hcov
          simp only [Center.cover, List.cons.injEq] at hcov
          obtain ⟨ha, hb, hc, hm⟩ := hcov.2
          exact ⟨ha, hb, hc, by rw [hm]; simp⟩
        · have he : (polySegs [p0, p1, p2, p3, p4, p5, p6, p7]).extract 0 7 = [s0, s1, s2, s3, s4, s5, s6] := by
            rw [hxs]; rfl
          rw [he] at hcov
          simp only [Center.cover, List.cons.injEq] at hcov
          obtain ⟨ha, hb, hc, hm⟩ := hcov.2
          exact ⟨ha, hb, hc, by rw [hm]; simp⟩
      obtain ⟨ha, hb, hc, hs4m⟩ := hex_eq
      have hov := z.extension s4 hs4m
      cases z
      simp only at ha hb hc hov
      subst ha hb hc
      exact hs4_not_ov hov
  exact ⟨⟨z0, hw0, hs3_ov⟩, ⟨z1, z2, hw1, hw2, hs4_not_ov, hrel_zone, hrel_zZone, hexp_false⟩, hno_ge5⟩

public section

/-! ## `StandardUpPrices` 首段向下七段上涨折线的不升级与普通块性质 -/

/-- 对任意线性序价格载体上满足 `StandardUpPrices p0 p1 p2 p3 p4 p5 p6 p7` 的首段向下七段折线 `xs := polySegs [p0, p1, p2, p3, p4, p5, p6, p7]`，
对任意参数档 `p : CarryNineParams`（全部 8 组）、任意历史 `past` 与任意 `j`，
起点 0 的途径二判定 `earlyTimingPullback xs 0 j = false`，且 `carryClass p xs past 0 j ≠ some 1`。 -/
theorem standardUp_not_upgrade {P : Type u} [LinearOrder P]
    {p0 p1 p2 p3 p4 p5 p6 p7 : P}
    (h : StandardUpPrices p0 p1 p2 p3 p4 p5 p6 p7)
    (p : CarryNineParams) (past : List Nat) (j : Nat) :
    let xs := polySegs [p0, p1, p2, p3, p4, p5, p6, p7]
    earlyTimingPullback xs 0 j = false ∧
    carryClass p xs past 0 j ≠ some 1 := by
  intro xs
  obtain ⟨⟨z0, hw0, hz0_ext⟩, ⟨z1, z2, hw1, hw2, _, _, hrel_zZone, _⟩, hno_ge5⟩ :=
    standardUp_geometry h
  have hxs_len : xs.length = 7 := rfl
  have hpb0 : earlyTimingPullback xs 0 j = false := by
    cases hpb : earlyTimingPullback xs 0 j with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨hj_le, z, next, d, k, n, hwz, _, htd, hfs, hwn, _, hrel⟩ :=
        earlyTimingPullback_implies_third_and_zZone_expansion hpb
      have hwz_cov := Chan.Proofs.CenterBasics.window?_cover hwz
      have hwz_len := Chan.Proofs.InterfaceLaws.window?_le_len hwz
      have hwn_len := Chan.Proofs.InterfaceLaws.window?_le_len hwn
      have hfs_info := Chan.Proofs.InterfaceLaws.firstSeedFrom_info hfs
      have hk_ge : 3 ≤ k := by
        have := Chan.Proofs.CenterBasics.thirdAt_imp_start_add_three_le htd
        omega
      have hkn : k = 3 ∧ n = 4 ∧ j = 7 := by omega
      obtain ⟨rfl, rfl, rfl⟩ := hkn
      have hnext_eq : next = z2 := Option.some.inj (hwn.symm.trans hw2)
      subst hnext_eq
      have hz_stop_le4 : z.stop ≤ 4 := by
        by_contra hgt
        have hnone := hno_ge5 z.stop (by omega)
        rw [hnone] at hwz; cases hwz
      have hz_stop_cases : z.stop = 3 ∨ z.stop = 4 := by omega
      rcases hz_stop_cases with h3 | h4
      · rw [h3] at hwz
        have hz_eq : z = z0 := Option.some.inj (hwz.symm.trans hw0)
        subst hz_eq
        have hxs3 : xs[3]? = some (segFromPair p3 p4 3) := rfl
        cases d with
        | up =>
          have hdep := (Chan.Proofs.CenterBasics.departureIndex?_eq_some_iff z .up xs 3).mpr htd
          obtain ⟨s, hs, hlu⟩ := Chan.Proofs.InterfaceLaws.departureIndex?_up_at_stop hdep
          rw [h3] at hs
          rw [hxs3] at hs; cases hs
          exact (Chan.Proofs.CenterBasics.not_extendsWith_iff z _).mpr (Or.inl hlu) hz0_ext
        | down =>
          have hdep := (Chan.Proofs.CenterBasics.departureIndex?_eq_some_iff z .down xs 3).mpr htd
          obtain ⟨s, hs, hld⟩ := Chan.Proofs.InterfaceLaws.departureIndex?_down_at_stop hdep
          rw [h3] at hs
          rw [hxs3] at hs; cases hs
          exact (Chan.Proofs.CenterBasics.not_extendsWith_iff z _).mpr (Or.inr hld) hz0_ext
      · rw [h4] at hwz
        have hz_eq : z = z1 := Option.some.inj (hwz.symm.trans hw1)
        subst hz_eq
        rw [hrel_zZone] at hrel
        rcases hrel with h1 | h2
        · cases h1
        · cases h2
  refine ⟨hpb0, ?_⟩
  intro hcls1
  obtain ⟨seed, _, hcases⟩ := carryNine_upgrade_cases p hcls1
  rcases hcases with ⟨_, hwin9, _⟩ | ⟨hpb_seed, _⟩
  · obtain ⟨w, hw9⟩ := Option.isSome_iff_exists.mp hwin9
    have hlen9 := Chan.Proofs.InterfaceLaws.window?_le_len hw9
    omega
  · cases seed with
    | zero => rw [hpb0] at hpb_seed; cases hpb_seed
    | succ s =>
      obtain ⟨hj_le, z, next, d, k, n, hwz, _, htd, hfs, hwn, _, _⟩ :=
        earlyTimingPullback_implies_third_and_zZone_expansion hpb_seed
      have hwz_cov := Chan.Proofs.CenterBasics.window?_cover hwz
      have hwn_len := Chan.Proofs.InterfaceLaws.window?_le_len hwn
      have hfs_info := Chan.Proofs.InterfaceLaws.firstSeedFrom_info hfs
      have hk_ge := Chan.Proofs.CenterBasics.thirdAt_imp_start_add_three_le htd
      omega

/-- 对任意线性序价格载体上满足 `StandardUpPrices p0 p1 p2 p3 p4 p5 p6 p7` 的首段向下七段折线 `xs := polySegs [p0, p1, p2, p3, p4, p5, p6, p7]` 与任意历史 `past`，
存在前枢 `z1`（`Center.window? xs 0 4 = some z1`）与后枢 `z2`（`Center.window? xs 4 7 = some z2`），
满足 `relPos z1.zone z2.zone = .expansionUp`、
`relPos z1.zZone z2.zZone = .separatedUp` 与 `expandsWith z1 z2 = false`；
且在默认参数档 `CarryNineParams.default` 下，对任意 `j`，
`carryClass CarryNineParams.default xs past 0 j` 于 `j = 4` 返回 `some 0`，其余 `j` 返回 `none`。 -/
theorem standardUp_zZone_separated_and_default_ordinary {P : Type u} [LinearOrder P]
    {p0 p1 p2 p3 p4 p5 p6 p7 : P}
    (h : StandardUpPrices p0 p1 p2 p3 p4 p5 p6 p7) (past : List Nat) :
    let xs := polySegs [p0, p1, p2, p3, p4, p5, p6, p7]
    (∃ z1 z2 : Center P,
      Center.window? xs 0 4 = some z1 ∧
      Center.window? xs 4 7 = some z2 ∧
      relPos z1.zone z2.zone = .expansionUp ∧
      relPos z1.zZone z2.zZone = .separatedUp ∧
      expandsWith z1 z2 = false) ∧
    (∀ j, carryClass CarryNineParams.default xs past 0 j = if j == 4 then some 0 else none) := by
  intro xs
  obtain ⟨⟨z0, hw0, hz0_ext⟩, ⟨z1, z2, hw1, hw2, hz1_noext, hrel_zone, hrel_zZone, hexp_false⟩, hno_ge5⟩ :=
    standardUp_geometry h
  change Center.window? xs 0 3 = some z0 at hw0
  change Center.window? xs 0 4 = some z1 at hw1
  change ∀ j, 5 ≤ j → Center.window? xs 0 j = none at hno_ge5
  refine ⟨⟨z1, z2, hw1, hw2, hrel_zone, hrel_zZone, hexp_false⟩, ?_⟩
  intro j
  have hxs_len : xs.length = 7 := rfl
  have hseed : carrySeed? CarryNineParams.default xs (carryStart CarryNineParams.default 0) = some 0 := by
    change firstSeedFrom xs 0 = some 0
    unfold firstSeedFrom
    rw [hxs_len]
    change ([0, 1, 2, 3, 4, 5, 6].find? fun n => (Center.window? xs n (n + 3)).isSome) = some 0
    simp [hw0]
  have hpb0 : earlyTimingPullback xs 0 j = false :=
    (standardUp_not_upgrade h CarryNineParams.default past j).1
  unfold carryClass
  simp only [hseed, Option.bind_eq_bind, Option.bind_some, hxs_len]
  by_cases hrange : j > 7 ∨ j < 3
  · have hor : (decide (j > 7) || decide (j < 0 + 3)) = true := by
      rcases hrange with h1 | h2
      · simp [h1]
      · simp [h2]
    have hne4 : (j == 4) = false := by
      apply beq_false_of_ne; omega
    simp [hor, hne4]
  · have hcases : j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    have hor : (decide (j > 7) || decide (j < 0 + 3)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      omega
    have hcap_lt : ¬ (0 + 9 ≤ j) := by omega
    simp only [hor, Bool.false_eq_true, ↓reduceIte, hcap_lt, decide_false, Bool.false_and,
      hpb0, CarryNineParams.default]
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · have hxs3 : xs[3]? = some (segFromPair p3 p4 3) := rfl
      rw [hw0, hxs3]
      simp [hz0_ext]
    · have hxs4 : xs[4]? = some (segFromPair p4 p5 4) := rfl
      rw [hw1, hxs4]
      simp [hz1_noext]
    · rw [hno_ge5 5 (by omega)]; rfl
    · rw [hno_ge5 6 (by omega)]; rfl
    · rw [hno_ge5 7 (by omega)]; rfl

/-! ## 塔的移位（层深一致与重起） -/

/-- 对任意参数档 `p : CarryNineParams`（覆盖全部 8 组参数组合）与任意层深平移量 `k`，
`carryNineRule p` 满足 `DepthShiftAgreement (carryNineRule p) (carryNineRule p) k`（`rank` 与 `confirmed` 在层深 `j` 与 `k + j` 处逐点相等）。 -/
theorem carryNine_depthShiftAgreement (p : CarryNineParams) (k : Nat) :
    DepthShiftAgreement (carryNineRule.{u} p) (carryNineRule.{u} p) k := by
  intro A _ j xs past i stop
  exact ⟨rfl, rfl⟩

/-- 对任意参数档 `p : CarryNineParams`（覆盖全部 8 组参数组合）与任意层深平移量 `k`，
`carryNineRule p` 满足 `DepthShiftRank (carryNineRule p) (carryNineRule p) k`。 -/
theorem carryNine_depthShiftRank (p : CarryNineParams) (k : Nat) :
    DepthShiftRank (carryNineRule.{u} p) (carryNineRule.{u} p) k := by
  intro A _ j xs past i stop
  rfl

/-- 对任意参数档 `p : CarryNineParams`（覆盖全部 8 组参数组合）、任意粗化方向策略 `dir`、
基底 `base : AltSeq P` 与满足 `IsLocalCanonical t = true` 的塔 `t : LevelTower (carryNineRule p) dir base`，
若 `k ≤ t.cuts.length` 且 `realize dir (Stage.bottom base) (t.cuts.take k) = some (lower, st)`，
则对任意 `rows`，`Run (carryNineRule p) dir 0 st rows` 当且仅当 `rows = t.cuts.drop k`。 -/
theorem carryNine_local_canonical_restart_cuts_iff {P : Type u} [LinearOrder P]
    (p : CarryNineParams) {dir : CoarseDirPolicy} {base : AltSeq P}
    (t : LevelTower (carryNineRule.{u} p) dir base) (hc : IsLocalCanonical t = true)
    {k : Nat} {lower : List (Stage P × List Nat)} {st : Stage P}
    (hprefix : realize dir (Stage.bottom base) (t.cuts.take k) = some (lower, st))
    (hk : k ≤ t.cuts.length) (rows : List (List Nat)) :
    Run (carryNineRule.{u} p) dir 0 st rows ↔ rows = t.cuts.drop k :=
  local_canonical_restart_cuts_iff t hc hprefix hk (carryNine_depthShiftRank.{u} p k) rows

end

end Chan.Proofs.CarryNineBasics
