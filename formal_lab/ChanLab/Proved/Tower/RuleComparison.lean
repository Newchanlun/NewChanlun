module

public import Chan.Defs.Level.CarryNine
public import Chan.Defs.Level.NoCap
public import Chan.Defs.Level.CleanSplit
public import Chan.Defs.Level.SameLevel
public import Chan.Proofs.CleanSplitRelations
public import ChanLab.Proved.Tower.Evaluator
public import ChanLab.Proved.Tower.Prefix
public import ChanLab.Proved.Tower.RewriteDynamics
public import ChanLab.Proved.Tower.DepartureAuto
public import ChanLab.Proved.Tower.BlockLengthBounds
import Chan.Proofs.CarryNineBasics
import Chan.Proofs.CleanSplitBase
import Chan.Proofs.CleanSplitLaws
import Chan.Proofs.InterfaceLaws
import Chan.Proofs.CanonicalTowerBase
import Chan.Proofs.CanonicalTowerExistence
import Chan.Proofs.CenterBasics

/-!
# 跨规则比较：一致条件、分歧先后、终局延迟、改写次数与共识切点（#2634 猜想第二批丁）

本模块围绕默认九段规则 `R := carryNineRule CarryNineParams.default` 与主线另外三条规则
`noCapRule`、`cleanSplitRule`、`sameLevelRule 0 sub`（特别含 `sameLevelRule 0 noCapRule`），
在规范行 `walkRow` 层面上证明以下五组定理：

1. **(a) 一致的精确充要条件**：
   - `R` 与 `noCapRule`（`Zigzag`）：当且仅当 `R` 走出的每一块 `[p, j)` 首核延伸段数在 `4..9`、
     在序列内已脱核且未触发途径二合并；
   - `R` 与 `cleanSplitRule`（一般段列，无需 `Zigzag`）：当且仅当 `R` 走出的每一块起点均不触发
     `isCleanNineUpgradeAt`；
   - `R` 与 `sameLevelRule 0 sub`（`Zigzag`）：当且仅当 `sameLevelRule 0` 走出的每一块都是
     首三段成核且第 4 段即脱核的 3 段块，且其停止位置之后不触发任何 `R` 块；
2. **(b) 不一致时的精确三分律（`R` vs `noCapRule`）**：
   - `noCapRule` 绝不会单方面比 `R` 多出切点；
   - 两边都有切点时，`R < noCapRule` 当且仅当延伸 `≥ 10` 段后脱核，`noCapRule < R` 当且仅当
     延伸 `4..8` 段后触发途径二合并；
3. **(c)(d) 终局延迟与改写次数**：
   - `noCapRule` 与 `sameLevelRule 0 sub` 在一般段列上整行前缀单调，故已切出切点的终局延迟
     `N = 0`、改写次数为 `0`；
   - `cleanSplitRule` 在 `Zigzag` 上由 `expandCleanNineSplits` 归约到 `R`，满足非末块冻结、
     终局延迟上界 `N = 10`（`N = 9` 另在已否证区以 14 段反例否证）且同下标至多改写 `1` 次；
4. **(e) 共识切点结构定理**：
   - `R` 独有的同起点切点（含首块）在任意延长下均已终局永不改写；
   - 逆否：任何会被 `R` 改写的块尾必同时是 `noCapRule` 的同起点共识切点（且前枢延伸 4 到 8 段）；
   - 共识切点在非末块、延迟满 10 段或九段恰好脱核时对两规则同时终局。
-/

namespace ChanLab.Tower

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.CanonicalTower Chan.Proofs.CarryNineBasics Chan.Proofs.CleanSplit
open Chan.Proofs.InterfaceLaws Chan.Proofs.CenterBasics

universe u

@[expose] public section

/-- 沿切点行枚举所有 `(块首, 块尾)` 对。 -/
def rowBlockPairs (i : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | j :: rest => (i, j) :: rowBlockPairs j rest

/-- (a1) `R` 与 `noCapRule` 两行一致的可判定充要条件（沿 `R` 走出的每一块检查）：
每块 `[p, j)` 的首核 `s = firstSeedFrom xs p` 延伸长度 `e = extRun xs s` 均满足
`4 ≤ e ≤ 9`、在段列内已脱核（`s + e < xs.length`），且无途径二合并（即 `j = s + e`）。 -/
def carryEqNoCapCond {P : Type u} [LinearOrder P] (k : Nat) (xs : List (Seg P))
    (past : List Nat) (i : Nat) : Bool :=
  (rowBlockPairs i (walkRow (carryNineRule CarryNineParams.default) k xs past i)).all fun pj =>
    match firstSeedFrom xs pj.1 with
    | none => false
    | some s =>
      let e := extRun xs s
      decide (4 ≤ e ∧ e ≤ 9 ∧ s + e < xs.length ∧ pj.2 = s + e)

/-- (a2) `R` 与 `cleanSplitRule` 两行一致的可判定充要条件：
`R` 走出的每一块起点 `p` 均不触发洁净九段三分（`isCleanNineUpgradeAt xs p = false`）。 -/
def carryEqCleanSplitCond {P : Type u} [LinearOrder P] (k : Nat) (xs : List (Seg P))
    (past : List Nat) (i : Nat) : Bool :=
  ((i :: walkRow (carryNineRule CarryNineParams.default) k xs past i).dropLast).all fun p =>
    !isCleanNineUpgradeAt xs p

/-- (a3) `R` 与 `sameLevelRule 0 sub` 两行一致的可判定充要条件（`Zigzag` 几何形式）：
`sameLevelRule 0` 走出的每一块起点 `p` 均满足首三段成核且第 4 段即脱核（`extRun xs p = 3 ∧ p + 3 < xs.length`），
且停止位置 `last` 之后剩余不足 4 段，或带 1 段前导段成核后未满 9 段且未脱核。 -/
def carryEqSameLevelCond {P : Type u} [LinearOrder P] (sub : BlockRule.{u})
    (xs : List (Seg P)) (past : List Nat) (i : Nat) : Bool :=
  let sl := walkRow (sameLevelRule 0 sub) 0 xs past i
  let blocksOk := ((i :: sl).dropLast).all fun p =>
    decide (extRun xs p = 3 ∧ p + 3 < xs.length)
  let last := sl.getLastD i
  let tailOk :=
    if last + 4 > xs.length then true
    else
      let e := extRun xs (last + 1)
      decide (last + 1 + e = xs.length ∧ e < 9)
  blocksOk && tailOk

end

public section

/-! ## 内部辅助引理 -/

theorem walkRow_nil_of_winners_nil {P : Type u} [LinearOrder P]
    (r : BlockRule.{u}) (k : Nat) (xs : List (Seg P)) (past : List Nat) (i : Nat)
    (hw : winners r k xs past i = []) :
    walkRow r k xs past i = [] := by
  rw [walkRow]
  split
  · rename_i j h
    rw [hw] at h; cases h
  · rfl

theorem ends_nil_of_rank_none {P : Type u} [LinearOrder P]
    (r : BlockRule.{u}) (k : Nat) (xs : List (Seg P)) (past : List Nat) (i : Nat)
    (h : ∀ j, r.rank k xs past i j = none) :
    r.ends k xs past i = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro ⟨j, sc⟩ hmem
  have ⟨_, _, hr⟩ := mem_ends r k xs hmem
  rw [h j] at hr
  cases hr

theorem length_takeWhile_le {α : Type _} (p : α → Bool) :
    ∀ l : List α, (l.takeWhile p).length ≤ l.length
  | [] => by simp
  | x :: xs => by
    simp only [List.takeWhile_cons, List.length_cons]
    split
    · have := length_takeWhile_le p xs; simp; omega
    · simp

theorem dropLast_append_singleton {α : Type _} (l : List α) (a : α) :
    (l ++ [a]).dropLast = l := by
  induction l with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.cons_append, List.dropLast_cons_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)), ih]

theorem mem_takeWhile_imp {α : Type _} {p : α → Bool} :
    ∀ {l : List α} {x : α}, x ∈ l.takeWhile p → p x = true
  | [], _, h => by simp at h
  | a :: rest, x, h => by
    simp only [List.takeWhile_cons] at h
    split at h
    · rename_i ha
      rcases List.mem_cons.mp h with rfl | ht
      · exact ha
      · exact mem_takeWhile_imp ht
    · simp at h

theorem takeWhile_eq_self {α : Type _} {p : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p x = true) → l.takeWhile p = l
  | [], _ => rfl
  | a :: rest, hall => by
    have ha : p a = true := hall a List.mem_cons_self
    simp only [List.takeWhile_cons, ha, ↓reduceIte, List.cons.injEq, true_and]
    exact takeWhile_eq_self fun x hx => hall x (List.mem_cons_of_mem a hx)

theorem extRun_le_len_sub {P : Type u} [LinearOrder P]
    (xs : List (Seg P)) (s : Nat) :
    extRun xs s ≤ xs.length - s := by
  unfold extRun
  cases h : xs.drop s with
  | nil => simp
  | cons a r1 =>
    cases r1 with
    | nil => simp
    | cons b r2 =>
      cases r2 with
      | nil => simp
      | cons c tail =>
        dsimp only
        split
        · have hlen := congrArg List.length h
          simp only [List.length_drop, List.length_cons] at hlen
          have htw : (List.takeWhile (fun seg : Seg P => decide (overlaps ⟨(seedBounds a b c).1, (seedBounds a b c).2, ‹_›⟩ seg.range)) tail).length ≤ tail.length := length_takeWhile_le _ tail
          omega
        · simp

theorem same_start_core_eq {P : Type u} [LinearOrder P]
    {xs : List (Seg P)} {s j1 j2 : Nat} {z1 z2 : Center P}
    (h1 : Center.window? xs s j1 = some z1)
    (h2 : Center.window? xs s j2 = some z2) :
    z1.core = z2.core := by
  have hi1 := window?_info h1
  have hi2 := window?_info h2
  have ha1 : (xs.extract s j1)[0]? = some z1.a := by rw [hi1.2.2.2.2]; rfl
  have hb1 : (xs.extract s j1)[1]? = some z1.b := by rw [hi1.2.2.2.2]; rfl
  have hc1 : (xs.extract s j1)[2]? = some z1.c := by rw [hi1.2.2.2.2]; rfl
  have ha2 : (xs.extract s j2)[0]? = some z2.a := by rw [hi2.2.2.2.2]; rfl
  have hb2 : (xs.extract s j2)[1]? = some z2.b := by rw [hi2.2.2.2.2]; rfl
  have hc2 : (xs.extract s j2)[2]? = some z2.c := by rw [hi2.2.2.2.2]; rfl
  simp only [List.extract_eq_take_drop,
    List.getElem?_take_of_lt (by omega : 0 < j1 - s),
    List.getElem?_take_of_lt (by omega : 1 < j1 - s),
    List.getElem?_take_of_lt (by omega : 2 < j1 - s),
    List.getElem?_take_of_lt (by omega : 0 < j2 - s),
    List.getElem?_take_of_lt (by omega : 1 < j2 - s),
    List.getElem?_take_of_lt (by omega : 2 < j2 - s)] at ha1 hb1 hc1 ha2 hb2 hc2
  have ha_eq : z1.a = z2.a := Option.some.inj (ha1.symm.trans ha2)
  have hb_eq : z1.b = z2.b := Option.some.inj (hb1.symm.trans hb2)
  have hc_eq : z1.c = z2.c := Option.some.inj (hc1.symm.trans hc2)
  cases z1 with
  | mk _ a1 b1 c1 _ _ _ =>
    cases z2 with
    | mk _ a2 b2 c2 _ _ _ =>
      dsimp only at ha_eq hb_eq hc_eq
      subst ha_eq; subst hb_eq; subst hc_eq
      rfl

theorem extRun_eq_window_break {P : Type u} [LinearOrder P]
    {xs : List (Seg P)} {s j : Nat} {z : Center P}
    (hw : Center.window? xs s j = some z)
    (hbreak : ∀ leave, xs[j]? = some leave → ¬ z.extendsWith leave) :
    extRun xs s = j - s := by
  obtain ⟨_, _, hge3, _, _⟩ := window?_info hw
  have hge := window?_eq_some_of_extRun hw
  have hle_ext : extRun xs s ≤ j - s := by
    by_contra hgt
    push Not at hgt
    obtain ⟨zMax, hzMax⟩ := Option.isSome_iff_exists.mp (window?_extRun_isSome hw)
    obtain ⟨seg, hget, _, hov⟩ := window?_getElem?_overlaps hzMax (by omega) (by omega : j < s + extRun xs s)
    rw [same_start_core_eq hzMax hw] at hov
    exact hbreak seg hget hov
  omega

theorem window?_extRun_max_break {P : Type u} [LinearOrder P]
    {xs : List (Seg P)} {s : Nat}
    (hseed : (Center.window? xs s (s + 3)).isSome = true) :
    ∃ z : Center P,
      Center.window? xs s (s + extRun xs s) = some z ∧
      3 ≤ extRun xs s ∧
      s + extRun xs s ≤ xs.length ∧
      (∀ leave, xs[s + extRun xs s]? = some leave → ¬ z.extendsWith leave) := by
  obtain ⟨z3, hz3⟩ := Option.isSome_iff_exists.mp hseed
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp (window?_extRun_isSome hz3)
  have hinfo := window?_info hz
  refine ⟨z, hz, by omega, hinfo.2.2.2.1, ?_⟩
  intro leave hlv hext
  have hjlt : s + extRun xs s < xs.length := (List.getElem?_eq_some_iff.mp hlv).1
  have hsplit : xs.extract s (s + extRun xs s + 1) = z.a :: z.b :: z.c :: (z.more ++ [leave]) := by
    have hex_z : xs.extract s (s + extRun xs s) = z.a :: z.b :: z.c :: z.more := hinfo.2.2.2.2
    have hlen_d : extRun xs s < (xs.drop s).length := by simp; omega
    have hget_d : (xs.drop s)[extRun xs s]'hlen_d = leave := by
      have := List.getElem?_eq_getElem hlen_d
      rw [List.getElem?_drop, hlv] at this
      exact Option.some.inj this.symm
    have htake : (xs.drop s).take (extRun xs s + 1) =
        (xs.drop s).take (extRun xs s) ++ [(xs.drop s)[extRun xs s]'hlen_d] :=
      List.take_succ_eq_append_getElem hlen_d
    have h1 : xs.extract s (s + extRun xs s + 1) = xs.extract s (s + extRun xs s) ++ [leave] := by
      simp only [List.extract_eq_take_drop, Nat.add_sub_cancel_left]
      have : s + extRun xs s + 1 - s = extRun xs s + 1 := by omega
      rw [this, htake, hget_d]
    rw [h1, hex_z]; rfl
  have hall : ∀ t ∈ z.more ++ [leave], overlaps ⟨(Center.seedBounds z.a z.b z.c).1,
      (Center.seedBounds z.a z.b z.c).2, z.seed⟩ t.range := by
    intro t ht
    rcases List.mem_append.mp ht with hm | hl
    · exact z.extension t hm
    · rw [List.mem_singleton.mp hl]; exact hext
  have hw_next : Center.window? xs s (s + extRun xs s + 1) =
      some ⟨s, z.a, z.b, z.c, z.more ++ [leave], z.seed, hall⟩ := by
    unfold Center.window?
    simp only [show ¬ (s + extRun xs s + 1 > xs.length) by omega, ↓reduceIte, hsplit]
    simp only [z.seed, ↓reduceDIte]; rw [dite_eq_left_of_eq_true (eq_true hall)]
  have hge := window?_eq_some_of_extRun hw_next
  omega

theorem window?_of_le_extRun {P : Type u} [LinearOrder P]
    {xs : List (Seg P)} {s j : Nat}
    (hseed : (Center.window? xs s (s + 3)).isSome = true)
    (h3 : s + 3 ≤ j) (hle : j ≤ s + extRun xs s) :
    (Center.window? xs s j).isSome = true := by
  obtain ⟨z, hz, _, hlen, _⟩ := window?_extRun_max_break hseed
  have hinfo := window?_info hz
  have hpre_cov : xs.extract s j = (z.a :: z.b :: z.c :: z.more).take (j - s) := by
    change xs.extract s j = z.cover.take (j - s)
    rw [← hinfo.2.2.2.2, List.extract_eq_take_drop, List.extract_eq_take_drop, List.take_take]
    congr 1; omega
  have hsub : xs.extract s j = z.a :: z.b :: z.c :: z.more.take (j - s - 3) := by
    rw [hpre_cov]
    have hk : j - s = (j - s - 3) + 3 := by omega
    rw [hk]
    simp [List.take_succ_cons]
  have hall : ∀ t ∈ z.more.take (j - s - 3), overlaps ⟨(Center.seedBounds z.a z.b z.c).1,
      (Center.seedBounds z.a z.b z.c).2, z.seed⟩ t.range := fun t ht =>
    z.extension t (List.mem_of_mem_take ht)
  have hwj : Center.window? xs s j =
      some ⟨s, z.a, z.b, z.c, z.more.take (j - s - 3), z.seed, hall⟩ := by
    unfold Center.window?
    simp only [show ¬ (j > xs.length) by omega, ↓reduceIte, hsub]
    simp only [z.seed, ↓reduceDIte]; rw [dite_eq_left_of_eq_true (eq_true hall)]
  simp [hwj]

theorem cleanNineAt_eq_of_prefix {P : Type u} [LinearOrder P]
    {xs ys : List (Seg P)} (hpre : xs <+: ys) {s : Nat}
    (hlen : s + 9 ≤ xs.length) :
    cleanNineAt ys s = cleanNineAt xs s :=
  cleanNineAt_prefix hpre hlen

/-! ## 一、`noCapRule` 与 `sameLevelRule 0 sub` 的零延迟与零改写 -/

/-- (c)(d) `noCapRule` 在任意段列前缀延长下整行前缀单调（终局延迟 `N = 0`、改写次数 `0`）。 -/
theorem walkRow_nocap_prefix_stable {P : Type} [LinearOrder P] (k : Nat)
    {xs ys : List (Seg P)} (hpre : xs <+: ys) (past : List Nat) (i : Nat) :
    walkRow noCapRule k xs past i <+: walkRow noCapRule k ys past i := by
  have htot : ∀ p a b, (noCapRule.rank k xs p a b).isSome = true →
      noCapRule.confirmed k xs p a b = true := by
    intro p a b h
    simp only [noCapRule] at h ⊢
    split at h <;> simp_all
  rw [← confirmedWalk_eq_walkRow k xs htot past i]
  exact (confirmedWalk_stable nocap_interfaceLaws nocap_det k hpre past i).1

/-- (d) `noCapRule` 任意下标切点在前缀延长下永不改写（改写次数为 `0`）。 -/
theorem walkRow_nocap_zero_rewrites {P : Type} [LinearOrder P] (k : Nat)
    {xs ys : List (Seg P)} (hpre : xs <+: ys) (past : List Nat) (i m c : Nat)
    (hx : (walkRow noCapRule k xs past i)[m]? = some c) :
    (walkRow noCapRule k ys past i)[m]? = some c := by
  have hlt : m < (walkRow noCapRule k xs past i).length := (List.getElem?_eq_some_iff.mp hx).1
  rw [← getElem?_of_prefix (walkRow_nocap_prefix_stable k hpre past i) hlt, hx]

/-- `sameLevelRule 0 sub` 在第 0 层的单步精确刻画（任意段列、任意委托子规则 `sub`）。 -/
theorem winners_sameLevel_zero_eq {P : Type u} [LinearOrder P] (sub : BlockRule.{u})
    (xs : List (Seg P)) (past : List Nat) (i : Nat) :
    winners (sameLevelRule 0 sub) 0 xs past i =
      if Center.CanSeedCenter xs i then [i + 3] else [] := by
  by_cases hcs : Center.CanSeedCenter xs i = true
  · simp only [hcs, ↓reduceIte]
    have hw3 : (Center.window? xs i (i + 3)).isSome = true := by
      rw [window3_isSome_iff_canSeed]; exact hcs
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hw3
    have hle : i + 3 ≤ xs.length := (window?_info hz).2.2.2.1
    have hrank : (sameLevelRule 0 sub).rank 0 xs past i (i + 3) = some 0 := by
      simp [sameLevelRule, hw3]
    have hmem : (i + 3, 0) ∈ (sameLevelRule 0 sub).ends 0 xs past i :=
      ranked_mem (sameLevelRule 0 sub) (by omega) hle hrank
    have hne : (sameLevelRule 0 sub).ends 0 xs past i ≠ [] := List.ne_nil_of_mem hmem
    have hlen : (winners (sameLevelRule 0 sub) 0 xs past i).length = 1 := by
      simpa [winners] using sameLevel_zero_det sub 0 xs past i hne
    obtain ⟨j, hj⟩ := List.length_eq_one_iff.mp hlen
    obtain ⟨sc, hmj⟩ := winner_mem (sameLevelRule 0 sub) 0 xs hj
    obtain ⟨_, _, hrj⟩ := mem_ends (sameLevelRule 0 sub) 0 xs hmj
    simp only [sameLevelRule, Nat.not_lt_zero, ↓reduceIte, beq_self_eq_true, Bool.true_and] at hrj
    split at hrj
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rw [← hcond.1]
      exact hj
    · cases hrj
  · have hcf : Center.CanSeedCenter xs i = false := Bool.eq_false_iff.mpr hcs
    simp only [hcf, Bool.false_eq_true, ↓reduceIte]
    have hw3 : (Center.window? xs i (i + 3)).isSome = false := by
      rw [window3_isSome_iff_canSeed]; exact hcf
    have hends : (sameLevelRule 0 sub).ends 0 xs past i = [] := by
      apply ends_nil_of_rank_none
      intro j
      simp only [sameLevelRule, Nat.not_lt_zero, ↓reduceIte, beq_self_eq_true, Bool.true_and]
      by_cases hj : j = i + 3
      · subst hj; simp [hw3]
      · simp [beq_false_of_ne hj]
    simp [winners, hends]

/-- (c)(d) `sameLevelRule 0 sub` 在任意段列前缀延长下整行前缀单调（终局延迟 `N = 0`、改写次数 `0`）。 -/
theorem walkRow_sameLevel_zero_prefix_stable {P : Type u} [LinearOrder P]
    (sub : BlockRule.{u}) {xs ys : List (Seg P)} (hpre : xs <+: ys)
    (past : List Nat) (i : Nat) :
    walkRow (sameLevelRule 0 sub) 0 xs past i <+:
      walkRow (sameLevelRule 0 sub) 0 ys past i := by
  have htot : ∀ p a b, ((sameLevelRule 0 sub).rank 0 xs p a b).isSome = true →
      (sameLevelRule 0 sub).confirmed 0 xs p a b = true := by
    intro p a b h
    simp only [sameLevelRule, Nat.not_lt_zero, ↓reduceIte, beq_self_eq_true, Bool.true_and] at h ⊢
    split at h
    · assumption
    · simp at h
  rw [← confirmedWalk_eq_walkRow 0 xs htot past i]
  exact (confirmedWalk_stable (sameLevel_zero_interfaceLaws sub) (sameLevel_zero_det sub)
    0 hpre past i).1

/-- (d) `sameLevelRule 0 sub` 任意下标切点在前缀延长下永不改写（改写次数为 `0`）。 -/
theorem walkRow_sameLevel_zero_zero_rewrites {P : Type u} [LinearOrder P]
    (sub : BlockRule.{u}) {xs ys : List (Seg P)} (hpre : xs <+: ys)
    (past : List Nat) (i m c : Nat)
    (hx : (walkRow (sameLevelRule 0 sub) 0 xs past i)[m]? = some c) :
    (walkRow (sameLevelRule 0 sub) 0 ys past i)[m]? = some c := by
  have hlt : m < (walkRow (sameLevelRule 0 sub) 0 xs past i).length :=
    (List.getElem?_eq_some_iff.mp hx).1
  rw [← getElem?_of_prefix (walkRow_sameLevel_zero_prefix_stable sub hpre past i) hlt, hx]

/-! ## 二、`Zigzag` 上 `noCapRule` 的单步精确刻画 -/

theorem firstOnlineBreakOrExpand?_false_eq_true_zigzag {P : Type} [LinearOrder P]
    (zz : Zigzag P) (s : Nat) :
    firstOnlineBreakOrExpand? zz.toAltSeq.items s false =
      firstOnlineBreakOrExpand? zz.toAltSeq.items s true := by
  unfold firstOnlineBreakOrExpand?
  congr 1
  funext t
  exact firstBreakOrExpand_false_eq_true_of_zigzag (zigzagTake zz t) s

/-- `Zigzag` 上 `noCapRule` 的单步精确刻画：
从 `i` 起恰有唯一占优块尾 `[s + extRun xs s]` 当且仅当存在首核 `s = firstSeedFrom xs i`、
延伸段数 `4 ≤ extRun xs s` 且已在序列内脱核（`s + extRun xs s < xs.length`）；否则为 `[]`。 -/
theorem winners_nocap_zigzag_eq {P : Type} [LinearOrder P] (zz : Zigzag P)
    (k : Nat) (past : List Nat) (i : Nat) :
    winners noCapRule k zz.toAltSeq.items past i =
      match firstSeedFrom zz.toAltSeq.items i with
      | none => []
      | some s =>
        let e := extRun zz.toAltSeq.items s
        if 4 ≤ e ∧ s + e < zz.toAltSeq.items.length then [s + e] else [] := by
  set xs := zz.toAltSeq.items
  cases hs : firstSeedFrom xs i with
  | none =>
    simp only
    have hends : noCapRule.ends k xs past i = [] := by
      apply ends_nil_of_rank_none
      intro j
      simp [noCapRule, completesUncapped, hs]
    simp [winners, hends]
  | some s =>
    dsimp only
    have hprops := firstSeedFrom_props hs
    have hseed3 : (Center.window? xs s (s + 3)).isSome = true := hprops.2.2.1
    obtain ⟨z, hz, he3, hlen, hbreak⟩ := window?_extRun_max_break hseed3
    have hstop : z.stop = s + extRun xs s := (window?_info hz).2.1
    have honline : firstOnlineBreakOrExpand? xs s false =
        (z.departureIndex? .up xs <|> z.departureIndex? .down xs).map fun _ => (s + extRun xs s, false) := by
      rw [firstOnlineBreakOrExpand?_false_eq_true_zigzag zz s,
        firstOnlineBreakOrExpand_true_eq_departureIndex xs s, hz]
      simp [Option.bind, hstop]
    by_cases hcond : 4 ≤ extRun xs s ∧ s + extRun xs s < xs.length
    · simp only [hcond]
      have hlv : xs[s + extRun xs s]? = some (xs[s + extRun xs s]'hcond.2) :=
        List.getElem?_eq_getElem hcond.2
      have hnot := hbreak _ hlv
      have hdep := zigzag_departureIndex?_or_eq_some_of_ge_four zz hz hlv hnot (by omega)
      have hon : firstOnlineBreakOrExpand? xs s false = some (s + extRun xs s, false) := by
        rw [honline, hdep]; rfl
      have hcomp : ∀ j, completesUncapped xs i j = (j == s + extRun xs s) := by
        intro j
        simp [completesUncapped, hs, hon, eq_comm]
      have hmem : (s + extRun xs s, 0) ∈ noCapRule.ends k xs past i := by
        apply ranked_mem noCapRule (by omega) (by omega)
        simp [noCapRule, hcomp]
      have hne : noCapRule.ends k xs past i ≠ [] := List.ne_nil_of_mem hmem
      have hl1 : (winners noCapRule k xs past i).length = 1 := by
        simpa [winners] using nocap_det k xs past i hne
      obtain ⟨j, hj⟩ := List.length_eq_one_iff.mp hl1
      obtain ⟨_, hmj⟩ := winner_mem noCapRule k xs hj
      obtain ⟨_, _, hrj⟩ := mem_ends noCapRule k xs hmj
      simp only [noCapRule, hcomp] at hrj
      split at hrj
      · rename_i heqj
        have : j = s + extRun xs s := beq_iff_eq.mp heqj
        rw [← this]; exact hj
      · cases hrj
    · simp only [hcond]
      have hdep_none : (z.departureIndex? .up xs <|> z.departureIndex? .down xs) = none := by
        by_cases hlt : s + extRun xs s < xs.length
        · have heq3 : extRun xs s = 3 := by omega
          have hlv : xs[s + 3]? = some (xs[s + 3]'(by omega)) :=
            List.getElem?_eq_getElem (by omega)
          have hz3 : Center.window? xs s (s + 3) = some z := by simpa [heq3] using hz
          have hnot : ¬ z.extendsWith (xs[s + 3]'(by omega)) := by
            apply hbreak; simp [heq3]
          exact zigzag_departureIndex?_or_eq_none_of_eq_three zz hz3 hlv hnot
        · have hnone_lv : xs[z.stop]? = none := List.getElem?_eq_none (by omega)
          have hu : z.departureIndex? .up xs = none := by
            rw [Option.eq_none_iff_forall_not_mem]
            intro d hd
            have ht := (departureIndex?_eq_some_iff z .up xs d).mp hd
            have hsh := thirdAt_imp_thirdShapeAt ht
            rw [thirdShapeAt_up_iff] at hsh
            obtain ⟨_, lv, bk, hlv, hbk, hpos, _⟩ := hsh
            rcases hpos with h1 | ⟨h2, _⟩
            · have : d + 1 = z.stop := h1
              rw [this, hnone_lv] at hbk; cases hbk
            · rw [h2, hnone_lv] at hlv; cases hlv
          have hd' : z.departureIndex? .down xs = none := by
            rw [Option.eq_none_iff_forall_not_mem]
            intro d hd
            have ht := (departureIndex?_eq_some_iff z .down xs d).mp hd
            have hsh := thirdAt_imp_thirdShapeAt ht
            rw [thirdShapeAt_down_iff] at hsh
            obtain ⟨_, lv, bk, hlv, hbk, hpos, _⟩ := hsh
            rcases hpos with h1 | ⟨h2, _⟩
            · have : d + 1 = z.stop := h1
              rw [this, hnone_lv] at hbk; cases hbk
            · rw [h2, hnone_lv] at hlv; cases hlv
          simp [hu, hd']
      have hon : firstOnlineBreakOrExpand? xs s false = none := by
        rw [honline, hdep_none]; rfl
      have hends : noCapRule.ends k xs past i = [] := by
        apply ends_nil_of_rank_none
        intro j
        simp [noCapRule, completesUncapped, hs, hon]
      simp [winners, hends]

/-! ## 三、`Zigzag` 上 `R` 单步刻画与 `R` vs `noCapRule` 精确三分律 -/

theorem carry_winner_of_window9 {P : Type u} [LinearOrder P]
    {xs : List (Seg P)} {k i s : Nat} {past : List Nat}
    (hseed : firstSeedFrom xs i = some s)
    (hw9 : (Center.window? xs s (s + 9)).isSome = true) :
    winners (carryNineRule CarryNineParams.default) k xs past i = [s + 9] :=
  carryNine_unique_winner_of_window9 k xs past hseed hw9

theorem carryClass_default_at_seed {P : Type u} [LinearOrder P]
    {xs : List (Seg P)} {past : List Nat} {i s j : Nat}
    (hseed : firstSeedFrom xs i = some s) :
    carryClass CarryNineParams.default xs past i j =
      if j > xs.length || j < s + 3 then none
      else if s + 9 ≤ j && (Center.window? xs s (s + 9)).isSome then
        if j != s + 9 then none
        else if nineEnd? CarryNineParams.default xs s == some j then some 1
        else some 0
      else if earlyTimingPullback xs s j && blockExtWithin 9 (xs.extract i j) then some 1
      else if s + 9 ≤ j then none
      else match Center.window? xs s j, xs[j]? with
        | some z, some leave => if decide (¬ z.extendsWith leave) then some 0 else none
        | _, _ => none := by
  unfold carryClass
  have hcb : CarryNineParams.default.carryBound = 9 := rfl
  have hsd : carrySeed? CarryNineParams.default xs (carryStart CarryNineParams.default i) = some s := by
    rw [carrySeed?_default, hseed]
  rw [hsd, hcb]
  rfl

theorem carry_winner_of_ordinary_or_pullback {P : Type u} [LinearOrder P]
    {xs : List (Seg P)} {k i s : Nat} {past : List Nat}
    (hseed : firstSeedFrom xs i = some s)
    (he_lt9 : extRun xs s < 9)
    (hbrk : s + extRun xs s < xs.length) :
    ∃ j, winners (carryNineRule CarryNineParams.default) k xs past i = [j] ∧
      (j = s + extRun xs s ∨
        (s + extRun xs s < j ∧
          earlyTimingPullback xs s j = true ∧
          blockExtWithin 9 (xs.extract i j) = true ∧
          carryScore CarryNineParams.default xs past i j = some 2)) := by
  have hprops := firstSeedFrom_props hseed
  obtain ⟨z, hz, he3, _, hbreak⟩ := window?_extRun_max_break hprops.2.2.1
  have hlv : xs[s + extRun xs s]? = some (xs[s + extRun xs s]'hbrk) :=
    List.getElem?_eq_getElem hbrk
  have hnot := hbreak _ hlv
  have hw9_none : (Center.window? xs s (s + 9)).isSome = false := by
    cases h9 : Center.window? xs s (s + 9) with
    | none => rfl
    | some z9 =>
      have := window?_eq_some_of_extRun h9
      omega
  have hcls0_cases : carryClass CarryNineParams.default xs past i (s + extRun xs s) = some 0 ∨
      carryClass CarryNineParams.default xs past i (s + extRun xs s) = some 1 := by
    rw [carryClass_default_at_seed hseed]
    have hbad : (s + extRun xs s > xs.length || s + extRun xs s < s + 3) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    have hcap : (s + 9 ≤ s + extRun xs s && (Center.window? xs s (s + 9)).isSome) = false := by
      simp [hw9_none]
    simp only [hbad, hcap, Bool.false_eq_true, ↓reduceIte]
    by_cases hpb : (earlyTimingPullback xs s (s + extRun xs s) &&
        blockExtWithin 9 (xs.extract i (s + extRun xs s))) = true
    · right; simp [hpb]
    · left
      simp only [show (earlyTimingPullback xs s (s + extRun xs s) &&
        blockExtWithin 9 (xs.extract i (s + extRun xs s))) = false from Bool.eq_false_iff.mpr hpb,
        Bool.false_eq_true, ↓reduceIte, show ¬ (s + 9 ≤ s + extRun xs s) by omega, hz, hlv,
        decide_eq_true hnot]
  have hr0_isSome : ((carryNineRule CarryNineParams.default).rank k xs past i (s + extRun xs s)).isSome = true := by
    change (carryScore CarryNineParams.default xs past i (s + extRun xs s)).isSome = true
    rcases hcls0_cases with hc0 | hc1
    · simp [carryScore, hc0]
    · simp [carryScore, hc1]
  obtain ⟨sc0, hsc0⟩ := Option.isSome_iff_exists.mp hr0_isSome
  have hmem0 : (s + extRun xs s, sc0) ∈ (carryNineRule CarryNineParams.default).ends k xs past i :=
    ranked_mem (carryNineRule CarryNineParams.default) (by omega) (by omega) hsc0
  have hne : (carryNineRule CarryNineParams.default).ends k xs past i ≠ [] := List.ne_nil_of_mem hmem0
  have hl1 : (winners (carryNineRule CarryNineParams.default) k xs past i).length = 1 := by
    simpa [winners] using carry_det k xs past i hne
  obtain ⟨j, hj⟩ := List.length_eq_one_iff.mp hl1
  refine ⟨j, hj, ?_⟩
  obtain ⟨scj, hmj⟩ := winner_mem (carryNineRule CarryNineParams.default) k xs hj
  obtain ⟨_, hjlen, hrj⟩ := mem_ends (carryNineRule CarryNineParams.default) k xs hmj
  change carryScore CarryNineParams.default xs past i j = some scj at hrj
  rcases carryScore_default_cases hrj with ⟨hc0, rfl⟩ | ⟨hc1, hsc12⟩
  · obtain ⟨s', hs', hcases⟩ := carryClass_default_eq_zero_cases hc0
    rw [hseed] at hs'; cases hs'
    rcases hcases with ⟨rfl, hw9'⟩ | ⟨_, _, z', lv', hw', hlv', hnot'⟩
    · simp [hw9'] at hw9_none
    · left
      have heq := extRun_eq_window_break hw' (by
        intro lv hlv2; rw [hlv'] at hlv2; cases hlv2; exact hnot')
      have := (window?_info hw').2.2.1
      omega
  · have hscore2 : carryScore CarryNineParams.default xs past i j = some 2 := by
      have hpref : (carryNineRule CarryNineParams.default).preferred k xs past i j = true := by
        have hjm : j ∈ winners (carryNineRule CarryNineParams.default) k xs past i := by simp [hj]
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hjm
        exact (List.mem_filter.mp hp).2
      obtain ⟨sc', hsc', _, _, hmax⟩ := pref_info _ hpref
      change carryScore CarryNineParams.default xs past i j = some sc' at hsc'
      rw [hrj] at hsc'; injection hsc' with hsc_eq; subst hsc_eq
      obtain ⟨u, _, _, hu2, _⟩ := exists_min_upgrade_score_two hc1
      have ⟨hiu, hulen⟩ := carryNine_contracts CarryNineParams.default k xs past i u
        (by simp [carryNineRule, hu2])
      have hmu : (u, 2) ∈ (carryNineRule CarryNineParams.default).ends k xs past i :=
        ranked_mem _ hiu hulen hu2
      have hge2 := hmax _ hmu
      rcases hsc12 with rfl | ⟨rfl, _⟩
      · omega
      · exact hrj
    have hpb : earlyTimingPullback xs s j = true ∧ blockExtWithin 9 (xs.extract i j) = true := by
      rw [carryClass_default_at_seed hseed] at hc1
      split at hc1
      · cases hc1
      · have hcap_f : (s + 9 ≤ j && (Center.window? xs s (s + 9)).isSome) = false := by
          simp [hw9_none]
        simp only [hcap_f, Bool.false_eq_true, ↓reduceIte] at hc1
        split at hc1
        · rename_i hp; exact Bool.and_eq_true _ _ |>.mp hp
        · split at hc1
          · cases hc1
          · split at hc1
            · split at hc1 <;> cases hc1
            · cases hc1
    have hlt_j : s + extRun xs s < j := by
      obtain ⟨_, z1, next1, d1, k1, n1, hwz1, _, hth1, hfs1, hwn1, _, _⟩ :=
        earlyTimingPullback_implies_third_and_zZone_expansion hpb.1
      have hinfo1 := window?_info hwz1
      have hinfon := window?_info hwn1
      have hne_ge : k1 + 1 ≤ n1 := (firstSeedFrom_props hfs1).1
      have hsh1 := thirdAt_imp_thirdShapeAt hth1
      have hpos1 := thirdShapeAt_position hsh1
      have hnot_bk : ∃ bk, xs[k1 + 1]? = some bk ∧ ¬ z1.extendsWith bk := by
        cases d1 with
        | up =>
          rw [thirdShapeAt_up_iff] at hsh1
          obtain ⟨_, _, bk, _, hbk, _, _, _, hup⟩ := hsh1
          exact ⟨bk, hbk, (not_extendsWith_iff_leaves z1 bk).mpr (Or.inl hup)⟩
        | down =>
          rw [thirdShapeAt_down_iff] at hsh1
          obtain ⟨_, _, bk, _, hbk, _, _, _, hdn⟩ := hsh1
          exact ⟨bk, hbk, (not_extendsWith_iff_leaves z1 bk).mpr (Or.inr hdn)⟩
      obtain ⟨bk, hbk, hnot_ext1⟩ := hnot_bk
      have he_le : s + extRun xs s ≤ k1 + 1 := by
        by_contra hgt
        push Not at hgt
        obtain ⟨seg, hget_s, _, hov⟩ := window?_getElem?_overlaps hz (by omega) hgt
        rw [hbk] at hget_s; cases hget_s
        rw [same_start_core_eq hz hwz1] at hov
        exact hnot_ext1 hov
      omega
    exact Or.inr ⟨hlt_j, hpb.1, hpb.2, hscore2⟩

theorem carry_winners_nil_of_unbroken_lt9 {P : Type u} [LinearOrder P]
    {xs : List (Seg P)} {k i s : Nat} {past : List Nat}
    (hseed : firstSeedFrom xs i = some s)
    (he_lt9 : extRun xs s < 9)
    (hunbrk : s + extRun xs s = xs.length) :
    winners (carryNineRule CarryNineParams.default) k xs past i = [] := by
  have hprops := firstSeedFrom_props hseed
  obtain ⟨z, hz, he3, _, _⟩ := window?_extRun_max_break hprops.2.2.1
  have hends : (carryNineRule CarryNineParams.default).ends k xs past i = [] := by
    apply ends_nil_of_rank_none
    intro j
    change carryScore CarryNineParams.default xs past i j = none
    suffices hc : carryClass CarryNineParams.default xs past i j = none by
      simp [carryScore, hc]
    rw [carryClass_default_at_seed hseed]
    by_cases hbad : j > xs.length ∨ j < s + 3
    · have hbt : (j > xs.length || j < s + 3) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hbad
      simp [hbt]
    · push Not at hbad
      have hbf : (j > xs.length || j < s + 3) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      have hcap_f : (s + 9 ≤ j && (Center.window? xs s (s + 9)).isSome) = false := by
        have : ¬ (s + 9 ≤ j) := by omega
        simp [this]
      simp only [hcap_f, Bool.false_eq_true, ↓reduceIte]
      have hpb_f : earlyTimingPullback xs s j = false := by
        cases hp : earlyTimingPullback xs s j with
        | false => rfl
        | true =>
          exfalso
          obtain ⟨_, z1, _, d1, k1, _, hwz1, _, hth1, _, _, _, _⟩ :=
            earlyTimingPullback_implies_third_and_zZone_expansion hp
          have hinfo1 := window?_info hwz1
          have hsh1 := thirdAt_imp_thirdShapeAt hth1
          have hnot_bk : ∃ bk, xs[k1 + 1]? = some bk ∧ ¬ z1.extendsWith bk := by
            cases d1 with
            | up =>
              rw [thirdShapeAt_up_iff] at hsh1
              obtain ⟨_, _, bk, _, hbk, _, _, _, hup⟩ := hsh1
              exact ⟨bk, hbk, (not_extendsWith_iff_leaves z1 bk).mpr (Or.inl hup)⟩
            | down =>
              rw [thirdShapeAt_down_iff] at hsh1
              obtain ⟨_, _, bk, _, hbk, _, _, _, hdn⟩ := hsh1
              exact ⟨bk, hbk, (not_extendsWith_iff_leaves z1 bk).mpr (Or.inr hdn)⟩
          obtain ⟨bk, hbk, hnot_ext1⟩ := hnot_bk
          have hk1_lt : k1 + 1 < xs.length := (List.getElem?_eq_some_iff.mp hbk).1
          have hpos1 := thirdShapeAt_position hsh1
          have hk1_ge : s ≤ k1 + 1 := by rcases hpos1 with h1 | h2 <;> omega
          obtain ⟨seg, hget_s, _, hov⟩ := window?_getElem?_overlaps hz hk1_ge (by omega)
          rw [hbk] at hget_s; cases hget_s
          rw [same_start_core_eq hz hwz1] at hov
          exact hnot_ext1 hov
      simp only [hpb_f, Bool.false_and, Bool.false_eq_true, ↓reduceIte, show ¬ (s + 9 ≤ j) by omega]
      cases hwj : Center.window? xs s j with
      | none => rfl
      | some zj =>
        cases hlv : xs[j]? with
        | none => rfl
        | some lv =>
          have hjlt : j < xs.length := (List.getElem?_eq_some_iff.mp hlv).1
          have hj_ge : s ≤ j := by omega
          have hj_lt_ext : j < s + extRun xs s := by omega
          obtain ⟨seg, hget_s, _, hov⟩ := window?_getElem?_overlaps hz hj_ge hj_lt_ext
          rw [hlv] at hget_s; cases hget_s
          rw [same_start_core_eq hz hwj] at hov
          have hnot_f : decide (¬ zj.extendsWith lv) = false := decide_eq_false (not_not.mpr hov)
          simp only [hnot_f, Bool.false_eq_true, ↓reduceIte]
  simp [winners, hends]

/-- (b) 单步存在性单调：`Zigzag` 上只要 `noCapRule` 在起点 `i` 切出块尾，
则默认九段规则 `R` 也必定切出块尾（绝不出现 `noCapRule` 切而 `R` 停的情形）。 -/
theorem nocap_winner_implies_carry_winner_zigzag {P : Type} [LinearOrder P]
    (zz : Zigzag P) {k i jNC : Nat} {past : List Nat}
    (hnc : winners noCapRule k zz.toAltSeq.items past i = [jNC]) :
    ∃ jR, winners (carryNineRule CarryNineParams.default) k zz.toAltSeq.items past i = [jR] := by
  rw [winners_nocap_zigzag_eq] at hnc
  cases hs : firstSeedFrom zz.toAltSeq.items i with
  | none => simp [hs] at hnc
  | some s =>
    simp only [hs] at hnc
    split at hnc
    · rename_i hcond
      by_cases h9 : 9 ≤ extRun zz.toAltSeq.items s
      · have hw9 := window?_of_le_extRun (j := s + 9) (firstSeedFrom_props hs).2.2.1 (by omega) (by omega)
        exact ⟨s + 9, carry_winner_of_window9 hs hw9⟩
      · obtain ⟨jR, hjR, _⟩ := carry_winner_of_ordinary_or_pullback hs (by omega) hcond.2
        exact ⟨jR, hjR⟩
    · cases hnc

/-- (b) 单步精确三分律（`Zigzag` 上 `R` 与 `noCapRule`）：
在任意起点 `i`、层深 `k` 与历史 `past` 上，两者的单步占优块尾满足四种互斥且穷尽的情形：
1. 相等（同为空，或同为 `[s + e]` 且 `4 ≤ e ≤ 9 ∧ s + e < len`）；
2. `R` 切 `jR` 而 `noCapRule` 停：必有 `e = 3 ∧ s + 3 < len ∧ jR = s + 3` 或 `9 ≤ e ∧ s + e = len ∧ jR = s + 9`；
3. 两者皆切且 `jR < jNC`：必有 `10 ≤ e ∧ s + e < len ∧ jR = s + 9 ∧ jNC = s + e`；
4. 两者皆切且 `jNC < jR`：必有 `4 ≤ e ≤ 8 ∧ s + e < len ∧ jNC = s + e` 且 `jR` 为途径二升级块。 -/
theorem winners_carry_nocap_trichotomy_zigzag {P : Type} [LinearOrder P]
    (zz : Zigzag P) (k : Nat) (past : List Nat) (i : Nat) :
    let xs := zz.toAltSeq.items
    let wR := winners (carryNineRule CarryNineParams.default) k xs past i
    let wNC := winners noCapRule k xs past i
    (wR = wNC ∧
      (wR = [] ∨ ∃ s j, firstSeedFrom xs i = some s ∧
        4 ≤ extRun xs s ∧ extRun xs s ≤ 9 ∧ s + extRun xs s < xs.length ∧
        j = s + extRun xs s ∧ wR = [j])) ∨
    (∃ s jR, firstSeedFrom xs i = some s ∧ wR = [jR] ∧ wNC = [] ∧
      ((extRun xs s = 3 ∧ s + 3 < xs.length ∧ jR = s + 3) ∨
       (9 ≤ extRun xs s ∧ s + extRun xs s = xs.length ∧ jR = s + 9))) ∨
    (∃ s jR jNC, firstSeedFrom xs i = some s ∧ wR = [jR] ∧ wNC = [jNC] ∧ jR < jNC ∧
      10 ≤ extRun xs s ∧ s + extRun xs s < xs.length ∧ jR = s + 9 ∧ jNC = s + extRun xs s) ∨
    (∃ s jR jNC, firstSeedFrom xs i = some s ∧ wR = [jR] ∧ wNC = [jNC] ∧ jNC < jR ∧
      4 ≤ extRun xs s ∧ extRun xs s ≤ 8 ∧ s + extRun xs s < xs.length ∧ jNC = s + extRun xs s ∧
      earlyTimingPullback xs s jR = true ∧ blockExtWithin 9 (xs.extract i jR) = true ∧
      carryScore CarryNineParams.default xs past i jR = some 2) := by
  dsimp only
  set xs := zz.toAltSeq.items
  have hnc_eq : winners noCapRule k xs past i =
      match firstSeedFrom xs i with
      | none => []
      | some s =>
        let e := extRun xs s
        if 4 ≤ e ∧ s + e < xs.length then [s + e] else [] := winners_nocap_zigzag_eq zz k past i
  cases hs : firstSeedFrom xs i with
  | none =>
    have hR : winners (carryNineRule CarryNineParams.default) k xs past i = [] := by
      have hends : (carryNineRule CarryNineParams.default).ends k xs past i = [] := by
        apply ends_nil_of_rank_none
        intro j; simp [carryNineRule, carryScore, carryClass, carrySeed?_default, hs]
      simp [winners, hends]
    have hNC : winners noCapRule k xs past i = [] := by rw [hnc_eq, hs]
    exact Or.inl ⟨by rw [hR, hNC], Or.inl hR⟩
  | some s =>
    have hprops := firstSeedFrom_props hs
    obtain ⟨z, hz, he3, hlen, hbreak⟩ := window?_extRun_max_break hprops.2.2.1
    rw [hs] at hnc_eq
    dsimp only at hnc_eq
    by_cases h9 : 9 ≤ extRun xs s
    · have hw9 := window?_of_le_extRun (j := s + 9) hprops.2.2.1 (by omega) (by omega)
      have hR := carry_winner_of_window9 (k := k) (past := past) hs hw9
      by_cases hlt : s + extRun xs s < xs.length
      · have hNC : winners noCapRule k xs past i = [s + extRun xs s] := by
          simpa [show 4 ≤ extRun xs s ∧ s + extRun xs s < xs.length by omega] using hnc_eq
        by_cases he9 : extRun xs s = 9
        · left
          refine ⟨by rw [hR, hNC, he9], Or.inr ⟨s, s + 9, rfl, by omega, by omega, by omega, by omega, hR⟩⟩
        · right; right; left
          exact ⟨s, s + 9, s + extRun xs s, rfl, hR, hNC, by omega, by omega, hlt, rfl, rfl⟩
      · have hNC : winners noCapRule k xs past i = [] := by
          simpa [show ¬ (4 ≤ extRun xs s ∧ s + extRun xs s < xs.length) by omega] using hnc_eq
        right; left
        exact ⟨s, s + 9, rfl, hR, hNC, Or.inr ⟨h9, by omega, rfl⟩⟩
    · by_cases hlt : s + extRun xs s < xs.length
      · obtain ⟨jR, hR, hcase⟩ := carry_winner_of_ordinary_or_pullback (k := k) (past := past) hs (by omega) hlt
        by_cases he4 : 4 ≤ extRun xs s
        · have hNC : winners noCapRule k xs past i = [s + extRun xs s] := by
            simpa [show 4 ≤ extRun xs s ∧ s + extRun xs s < xs.length from ⟨he4, hlt⟩] using hnc_eq
          rcases hcase with rfl | ⟨hgt, hpb, hbext, hsc2⟩
          · left
            refine ⟨by rw [hR, hNC], Or.inr ⟨s, s + extRun xs s, rfl, he4, by omega, hlt, rfl, hR⟩⟩
          · right; right; right
            exact ⟨s, jR, s + extRun xs s, rfl, hR, hNC, hgt, he4, by omega, hlt, rfl, hpb, hbext, hsc2⟩
        · have he3_eq : extRun xs s = 3 := by omega
          have hNC : winners noCapRule k xs past i = [] := by
            simpa [show ¬ (4 ≤ extRun xs s ∧ s + extRun xs s < xs.length) by omega] using hnc_eq
          rcases hcase with rfl | ⟨_, hpb, _, _⟩
          · right; left
            exact ⟨s, s + 3, rfl, by simpa [he3_eq] using hR, hNC, Or.inl ⟨he3_eq, by omega, rfl⟩⟩
          · exfalso
            have hz3 : Center.window? xs s (s + 3) = some z := by simpa [he3_eq] using hz
            have hlv : xs[s + 3]? = some (xs[s + 3]'(by omega)) := List.getElem?_eq_getElem (by omega)
            have hnot : ¬ z.extendsWith (xs[s + 3]'(by omega)) := by
              apply hbreak; simp [he3_eq]
            have hfalse := earlyTimingPullback_false_of_short3 hz3 hlv hnot (zigzag_localJoinAltAt zz s) jR
            rw [hfalse] at hpb; cases hpb
      · have hunbrk : s + extRun xs s = xs.length := by omega
        have hR := carry_winners_nil_of_unbroken_lt9 (k := k) (past := past) hs (by omega) hunbrk
        have hNC : winners noCapRule k xs past i = [] := by
          simpa [show ¬ (4 ≤ extRun xs s ∧ s + extRun xs s < xs.length) by omega] using hnc_eq
        exact Or.inl ⟨by rw [hR, hNC], Or.inl hR⟩

/-- (a1) 主定理（`R` 与 `noCapRule` 两行一致的精确充要条件，`Zigzag`）：
对任意共端交替段列 `zz : Zigzag P`、层深 `k`、历史 `past` 与起点 `i`，
`walkRow R k xs past i = walkRow noCapRule k xs past i` 当且仅当可判定条件
`carryEqNoCapCond k xs past i = true`。 -/
theorem walkRow_carry_eq_nocap_iff_zigzag {P : Type} [LinearOrder P]
    (zz : Zigzag P) (k : Nat) (past : List Nat) (i : Nat) :
    walkRow (carryNineRule CarryNineParams.default) k zz.toAltSeq.items past i =
        walkRow noCapRule k zz.toAltSeq.items past i ↔
      carryEqNoCapCond k zz.toAltSeq.items past i = true := by
  have htri := winners_carry_nocap_trichotomy_zigzag zz k past i
  dsimp only at htri
  rcases htri with ⟨heq, hcase⟩ | ⟨s, jR, hs, hR, hNC, hdisj⟩ |
    ⟨s, jR, jNC, hs, hR, hNC, hlt, he10, hbrk, rfl, rfl⟩ |
    ⟨s, jR, jNC, hs, hR, hNC, hlt, he4, he8, hbrk, rfl, _, _, _⟩
  · rcases hcase with hnil | ⟨s, j, hs, he4, he9, hbrk, rfl, hR⟩
    · have hNC : winners noCapRule k zz.toAltSeq.items past i = [] := heq.symm.trans hnil
      have h1 := walkRow_nil_of_winners_nil _ _ _ _ _ hnil
      have h2 := walkRow_nil_of_winners_nil _ _ _ _ _ hNC
      simp [carryEqNoCapCond, h1, h2, rowBlockPairs]
    · have hNC : winners noCapRule k zz.toAltSeq.items past i = [s + extRun zz.toAltSeq.items s] := heq.symm.trans hR
      obtain ⟨_, hm⟩ := winner_mem _ k zz.toAltSeq.items hR
      obtain ⟨hij, hjlen, _⟩ := mem_ends _ k zz.toAltSeq.items hm
      have h1 := walkRow_cons _ k zz.toAltSeq.items hR
      have h2 := walkRow_cons _ k zz.toAltSeq.items hNC
      rw [h1, h2]
      have ih := walkRow_carry_eq_nocap_iff_zigzag zz k (i :: past) (s + extRun zz.toAltSeq.items s)
      simp only [carryEqNoCapCond, h1, rowBlockPairs, List.all_cons,
        hs, he4, he9, hbrk, and_self, decide_true, Bool.true_and, List.cons.injEq, true_and]
      exact ih
  · have h1 := walkRow_cons _ k zz.toAltSeq.items hR
    have h2 := walkRow_nil_of_winners_nil _ _ _ _ _ hNC
    rw [h1, h2]
    simp only [carryEqNoCapCond, h1, rowBlockPairs, List.all_cons, hs,
      Bool.and_eq_true, decide_eq_true_eq, reduceCtorEq, false_iff, not_and]
    intro hbad _
    rcases hdisj with ⟨he3, _, _⟩ | ⟨_, hunbrk, _⟩ <;> omega
  · have h1 := walkRow_cons _ k zz.toAltSeq.items hR
    have h2 := walkRow_cons _ k zz.toAltSeq.items hNC
    rw [h1, h2]
    simp only [carryEqNoCapCond, h1, rowBlockPairs, List.all_cons, hs,
      Bool.and_eq_true, decide_eq_true_eq, List.cons.injEq]
    constructor
    · intro ⟨h, _⟩; omega
    · intro ⟨h, _⟩; omega
  · have h1 := walkRow_cons _ k zz.toAltSeq.items hR
    have h2 := walkRow_cons _ k zz.toAltSeq.items hNC
    rw [h1, h2]
    simp only [carryEqNoCapCond, h1, rowBlockPairs, List.all_cons, hs,
      Bool.and_eq_true, decide_eq_true_eq, List.cons.injEq]
    constructor
    · intro ⟨h, _⟩; omega
    · intro ⟨h, _⟩; omega
termination_by zz.toAltSeq.items.length - i

/-- (b) 整行首个不同位置的精确三分律（`Zigzag` 上 `R` 与 `noCapRule`）。 -/
theorem walkRow_carry_nocap_firstDiff_zigzag {P : Type} [LinearOrder P]
    (zz : Zigzag P) (k : Nat) (past : List Nat) (i : Nat)
    (hne : walkRow (carryNineRule CarryNineParams.default) k zz.toAltSeq.items past i ≠
      walkRow noCapRule k zz.toAltSeq.items past i) :
    let xs := zz.toAltSeq.items
    let rRow := walkRow (carryNineRule CarryNineParams.default) k xs past i
    let ncRow := walkRow noCapRule k xs past i
    ∃ idx p s jR,
      rRow.take idx = ncRow.take idx ∧
      (idx = 0 ∧ p = i ∨ 0 < idx ∧ rRow[idx - 1]? = some p) ∧
      firstSeedFrom xs p = some s ∧
      rRow[idx]? = some jR ∧
      ((ncRow[idx]? = none ∧
          ((extRun xs s = 3 ∧ s + 3 < xs.length ∧ jR = s + 3) ∨
           (9 ≤ extRun xs s ∧ s + extRun xs s = xs.length ∧ jR = s + 9))) ∨
       (∃ jNC, ncRow[idx]? = some jNC ∧ jR < jNC ∧
          10 ≤ extRun xs s ∧ s + extRun xs s < xs.length ∧ jR = s + 9 ∧ jNC = s + extRun xs s) ∨
       (∃ jNC, ncRow[idx]? = some jNC ∧ jNC < jR ∧
          4 ≤ extRun xs s ∧ extRun xs s ≤ 8 ∧ s + extRun xs s < xs.length ∧ jNC = s + extRun xs s ∧
          earlyTimingPullback xs s jR = true ∧ blockExtWithin 9 (xs.extract p jR) = true)) := by
  dsimp only
  have htri := winners_carry_nocap_trichotomy_zigzag zz k past i
  dsimp only at htri
  rcases htri with ⟨heq, hcase⟩ | ⟨s, jR, hs, hR, hNC, hdisj⟩ |
    ⟨s, jR, jNC, hs, hR, hNC, hlt, he10, hbrk, rfl, rfl⟩ |
    ⟨s, jR, jNC, hs, hR, hNC, hlt, he4, he8, hbrk, rfl, hpb, hbext, _⟩
  · rcases hcase with hnil | ⟨s, j, hs, _, _, _, rfl, hR⟩
    · have hNC : winners noCapRule k zz.toAltSeq.items past i = [] := heq.symm.trans hnil
      rw [walkRow_nil_of_winners_nil _ _ _ _ _ hnil, walkRow_nil_of_winners_nil _ _ _ _ _ hNC] at hne
      exact absurd rfl hne
    · have hNC : winners noCapRule k zz.toAltSeq.items past i = [s + extRun zz.toAltSeq.items s] := heq.symm.trans hR
      obtain ⟨_, hm⟩ := winner_mem _ k zz.toAltSeq.items hR
      obtain ⟨hij, hjlen, _⟩ := mem_ends _ k zz.toAltSeq.items hm
      have hne_tail : walkRow (carryNineRule CarryNineParams.default) k zz.toAltSeq.items (i :: past) (s + extRun zz.toAltSeq.items s) ≠
          walkRow noCapRule k zz.toAltSeq.items (i :: past) (s + extRun zz.toAltSeq.items s) := by
        intro heqt
        apply hne
        rw [walkRow_cons _ k zz.toAltSeq.items hR, walkRow_cons _ k zz.toAltSeq.items hNC, heqt]
      obtain ⟨idx', p, s', jR', htake, hp, hs', hr', hcases⟩ :=
        walkRow_carry_nocap_firstDiff_zigzag zz k (i :: past) (s + extRun zz.toAltSeq.items s) hne_tail
      refine ⟨idx' + 1, p, s', jR', ?_, ?_, hs', ?_, ?_⟩
      · rw [walkRow_cons _ k zz.toAltSeq.items hR, walkRow_cons _ k zz.toAltSeq.items hNC, List.take_succ_cons, List.take_succ_cons, htake]
      · right
        refine ⟨by omega, ?_⟩
        rw [walkRow_cons _ k zz.toAltSeq.items hR]
        rcases hp with ⟨rfl, rfl⟩ | ⟨hpos, hget⟩
        · simp
        · cases idx' with
          | zero => omega
          | succ m =>
            simp only [Nat.add_sub_cancel, List.getElem?_cons_succ]
            simpa using hget
      · rw [walkRow_cons _ k zz.toAltSeq.items hR]; simpa using hr'
      · rw [walkRow_cons _ k zz.toAltSeq.items hNC]; simpa using hcases
  · refine ⟨0, i, s, jR, by simp, Or.inl ⟨rfl, rfl⟩, hs, ?_, Or.inl ⟨?_, hdisj⟩⟩
    · rw [walkRow_cons _ k zz.toAltSeq.items hR]; rfl
    · rw [walkRow_nil_of_winners_nil _ _ _ _ _ hNC]; rfl
  · refine ⟨0, i, s, s + 9, by simp, Or.inl ⟨rfl, rfl⟩, hs, ?_,
      Or.inr (Or.inl ⟨s + extRun zz.toAltSeq.items s, ?_, hlt, he10, hbrk, rfl, rfl⟩)⟩
    · rw [walkRow_cons _ k zz.toAltSeq.items hR]; rfl
    · rw [walkRow_cons _ k zz.toAltSeq.items hNC]; rfl
  · refine ⟨0, i, s, jR, by simp, Or.inl ⟨rfl, rfl⟩, hs, ?_,
      Or.inr (Or.inr ⟨s + extRun zz.toAltSeq.items s, ?_, hlt, he4, he8, hbrk, rfl, hpb, hbext⟩)⟩
    · rw [walkRow_cons _ k zz.toAltSeq.items hR]; rfl
    · rw [walkRow_cons _ k zz.toAltSeq.items hNC]; rfl
termination_by zz.toAltSeq.items.length - i

/-- (b) 修正版先后推论：在 `R` 与 `noCapRule` 首个不同位置 `idx` 处，
若该块起点不触发途径二合并且两边皆有切点，则 `R` 必严格早于 `noCapRule`（`jR = s + 9 < s + extRun = jNC`）。 -/
theorem walkRow_carry_lt_nocap_of_no_pullback_zigzag {P : Type} [LinearOrder P]
    (zz : Zigzag P) {k i idx p s jR jNC : Nat} {past : List Nat}
    (hpre_eq : (walkRow (carryNineRule CarryNineParams.default) k zz.toAltSeq.items past i).take idx =
      (walkRow noCapRule k zz.toAltSeq.items past i).take idx)
    (hp : idx = 0 ∧ p = i ∨
      0 < idx ∧ (walkRow (carryNineRule CarryNineParams.default) k zz.toAltSeq.items past i)[idx - 1]? = some p)
    (hs : firstSeedFrom zz.toAltSeq.items p = some s)
    (hr : (walkRow (carryNineRule CarryNineParams.default) k zz.toAltSeq.items past i)[idx]? = some jR)
    (hnc : (walkRow noCapRule k zz.toAltSeq.items past i)[idx]? = some jNC)
    (hne_val : jR ≠ jNC)
    (hnopb : earlyTimingPullback zz.toAltSeq.items s jR = false) :
    jR < jNC ∧ jR = s + 9 ∧ jNC = s + extRun zz.toAltSeq.items s := by
  have hne : walkRow (carryNineRule CarryNineParams.default) k zz.toAltSeq.items past i ≠
      walkRow noCapRule k zz.toAltSeq.items past i := by
    intro heq; rw [heq, hnc] at hr; exact hne_val (Option.some.inj hr).symm
  obtain ⟨idx', p', s', jR', htake', hp', hs', hr', hcases⟩ :=
    walkRow_carry_nocap_firstDiff_zigzag zz k past i hne
  have hidx_eq : idx' = idx := by
    by_contra hne_i
    rcases Nat.lt_or_gt_of_ne hne_i with hlt | hgt
    · have h1 := congrArg (·[idx']?) hpre_eq
      rw [List.getElem?_take_of_lt hlt, List.getElem?_take_of_lt hlt] at h1
      rw [hr'] at h1
      rcases hcases with ⟨hnone, _⟩ | ⟨jNC', hget, hlt', _⟩ | ⟨jNC', hget, hlt', _⟩
      · rw [hnone] at h1; cases h1
      · rw [hget] at h1; injection h1 with h; omega
      · rw [hget] at h1; injection h1 with h; omega
    · have h1 := congrArg (·[idx]?) htake'
      rw [List.getElem?_take_of_lt hgt, List.getElem?_take_of_lt hgt, hr, hnc] at h1
      exact hne_val (Option.some.inj h1)
  subst hidx_eq
  have hp_eq : p' = p := by
    rcases hp with ⟨rfl, rfl⟩ | ⟨hpos, hget⟩
    · rcases hp' with ⟨_, rfl⟩ | ⟨hpos', _⟩
      · rfl
      · omega
    · rcases hp' with ⟨h0, _⟩ | ⟨_, hget'⟩
      · omega
      · rw [hget] at hget'; exact Option.some.inj hget'.symm
  subst hp_eq
  rw [hs] at hs'; cases hs'
  rw [hr] at hr'; cases hr'
  rcases hcases with ⟨hnone, _⟩ | ⟨jNC', hget, hlt, _, _, hjR, hjNC⟩ | ⟨jNC', hget, _, _, _, _, _, hpb, _⟩
  · rw [hnc] at hnone; cases hnone
  · rw [hnc] at hget; cases hget; exact ⟨hlt, hjR, hjNC⟩
  · rw [hnopb] at hpb; cases hpb

/-! ## 四、`cleanSplitRule` 与 `R` 的一致条件、终局延迟（`N = 10`）与改写次数（`≤ 1`） -/

/-- `walkRow` 版展开定理：从 `.fresh` 状态出发，任意段列上 `cleanSplitRule` 的规范行等于
`R` 的规范行经 `expandCleanNineSplits` 展开后的尾部。 -/
theorem walkRow_cleanSplit_eq_expand {P : Type u} [LinearOrder P]
    (k : Nat) (xs : List (Seg P)) {pCarry pClean : List Nat} {i : Nat}
    (hst : evalCleanSplitState xs pClean i = .fresh) :
    walkRow cleanSplitRule k xs pClean i =
      (expandCleanNineSplits xs (i :: walkRow (carryNineRule CarryNineParams.default) k xs pCarry i)).tail := by
  have hwR := walkRow_walk (carryNineRule CarryNineParams.default) k xs carry_det pCarry i
  have hwCS := cleanSplit_walk_expand_carry k xs hst hwR
  exact walkRow_eq_of_walk cleanSplitRule k xs hwCS

theorem expandCleanNineSplits_head_cons {P : Type u} [LinearOrder P]
    (xs : List (Seg P)) (a : Nat) (l : List Nat) :
    expandCleanNineSplits xs (a :: l) = a :: (expandCleanNineSplits xs (a :: l)).tail := by
  cases l with
  | nil => simp [expandCleanNineSplits]
  | cons b rest =>
    unfold expandCleanNineSplits
    cases firstSeedFrom xs a with
    | none => simp
    | some s =>
      dsimp only
      split <;> simp

theorem expandCleanNineSplits_tail_eq_self_iff {P : Type u} [LinearOrder P]
    (k : Nat) (xs : List (Seg P)) (pCarry : List Nat) (i : Nat) :
    walkRow (carryNineRule CarryNineParams.default) k xs pCarry i =
        (expandCleanNineSplits xs (i :: walkRow (carryNineRule CarryNineParams.default) k xs pCarry i)).tail ↔
      carryEqCleanSplitCond k xs pCarry i = true := by
  cases hw : winners (carryNineRule CarryNineParams.default) k xs pCarry i with
  | nil =>
    rw [walkRow_nil_of_winners_nil _ _ _ _ _ hw]
    simp [expandCleanNineSplits, carryEqCleanSplitCond, walkRow_nil_of_winners_nil _ _ _ _ _ hw]
  | cons j restW =>
    have hl1 : (winners (carryNineRule CarryNineParams.default) k xs pCarry i).length = 1 := by
      have hne : (carryNineRule CarryNineParams.default).ends k xs pCarry i ≠ [] := by
        intro h; simp [winners, h] at hw
      simpa [winners] using carry_det k xs pCarry i hne
    rw [hw] at hl1
    cases restW with
    | cons _ _ => simp at hl1
    | nil =>
      obtain ⟨_, hm⟩ := winner_mem _ k xs hw
      obtain ⟨hij, hjlen, _⟩ := mem_ends _ k xs hm
      have hcons := walkRow_cons (carryNineRule CarryNineParams.default) k xs hw
      have ih := expandCleanNineSplits_tail_eq_self_iff k xs (i :: pCarry) j
      rw [hcons]
      simp only [carryEqCleanSplitCond, hcons, List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _),
        List.all_cons, Bool.and_eq_true, Bool.not_eq_true']
      by_cases hcl : isCleanNineUpgradeAt xs i = true
      · unfold isCleanNineUpgradeAt at hcl
        cases hs : firstSeedFrom xs i with
        | none => simp [hs] at hcl
        | some s =>
          simp only [hs, Option.any_some] at hcl
          have hw9 := cleanNineAt_imp_window9 hcl
          have hwin9 := carryNine_unique_winner_of_window9 k xs pCarry hs hw9
          rw [hw] at hwin9
          injection hwin9 with hj9
          subst hj9
          unfold expandCleanNineSplits
          simp only [hs, hcl, beq_self_eq_true, Bool.and_self, ↓reduceIte, List.tail_cons,
            List.cons.injEq]
          constructor
          · intro ⟨heq, _⟩; omega
          · intro ⟨hf, _⟩
            unfold isCleanNineUpgradeAt at hf
            simp [hs, hcl] at hf
      · have hclf : isCleanNineUpgradeAt xs i = false := Bool.eq_false_iff.mpr hcl
        have hbr : (expandCleanNineSplits xs
            (i :: j :: walkRow (carryNineRule CarryNineParams.default) k xs (i :: pCarry) j)).tail =
            j :: (expandCleanNineSplits xs
              (j :: walkRow (carryNineRule CarryNineParams.default) k xs (i :: pCarry) j)).tail := by
          conv_lhs => unfold expandCleanNineSplits
          cases hs : firstSeedFrom xs i with
          | none =>
            simp only [List.tail_cons]
            exact expandCleanNineSplits_head_cons xs j _
          | some s =>
            have hcf : cleanNineAt xs s = false := by
              unfold isCleanNineUpgradeAt at hclf
              simpa [hs] using hclf
            simp only [hcf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
            exact expandCleanNineSplits_head_cons xs j _
        rw [hbr]
        simp only [List.cons.injEq, true_and, hclf, true_and]
        exact ih
termination_by xs.length - i

/-- (a2) 主定理（`R` 与 `cleanSplitRule` 两行一致的精确充要条件，任意段列无需 `Zigzag`）：
从 `.fresh` 状态出发，`walkRow R = walkRow cleanSplitRule` 当且仅当 `R` 走出的每一块起点均不触发
`isCleanNineUpgradeAt`（`carryEqCleanSplitCond = true`）。 -/
theorem walkRow_carry_eq_cleanSplit_iff {P : Type u} [LinearOrder P]
    (k : Nat) (xs : List (Seg P)) {pCarry pClean : List Nat} {i : Nat}
    (hst : evalCleanSplitState xs pClean i = .fresh) :
    walkRow (carryNineRule CarryNineParams.default) k xs pCarry i =
        walkRow cleanSplitRule k xs pClean i ↔
      carryEqCleanSplitCond k xs pCarry i = true := by
  rw [walkRow_cleanSplit_eq_expand k xs (pCarry := pCarry) hst]
  exact expandCleanNineSplits_tail_eq_self_iff k xs pCarry i

theorem expandCleanNineSplits_prefix_of_walk_prefix {P : Type u} [LinearOrder P]
    {xs ys : List (Seg P)} (hpre : xs <+: ys) :
    ∀ (i : Nat) (r1 r2 : List Nat),
      r1 <+: r2 →
      (∀ x ∈ r1, x ≤ xs.length) →
      (∀ p j, (p, j) ∈ rowBlockPairs i r1 → ∃ s, firstSeedFrom xs p = some s) →
      (expandCleanNineSplits xs (i :: r1)).tail <+: (expandCleanNineSplits ys (i :: r2)).tail := by
  intro i r1
  induction r1 generalizing i with
  | nil =>
    intro r2 _ _ _
    simp [expandCleanNineSplits]
  | cons j rest1 ih =>
    intro r2 hrp hle hseeds
    cases r2 with
    | nil =>
      obtain ⟨w, hw⟩ := hrp; cases hw
    | cons j2 rest2 =>
      obtain ⟨rfl, hrest_pre⟩ := List.cons_prefix_cons.mp hrp
      obtain ⟨s, hs⟩ := hseeds i j (by simp [rowBlockPairs])
      have hsy := firstSeedFrom_prefix hpre hs
      have hjle : j ≤ xs.length := hle j List.mem_cons_self
      have htail_ih := ih j rest2 hrest_pre
        (fun x hx => hle x (List.mem_cons_of_mem j hx))
        (fun p q hpq => hseeds p q (List.mem_cons_of_mem (i, j) hpq))
      have hhead_x := expandCleanNineSplits_head_cons xs j rest1
      have hhead_y := expandCleanNineSplits_head_cons ys j rest2
      have hstep_pre : expandCleanNineSplits xs (j :: rest1) <+: expandCleanNineSplits ys (j :: rest2) := by
        rw [hhead_x, hhead_y]
        exact List.cons_prefix_cons.mpr ⟨rfl, htail_ih⟩
      unfold expandCleanNineSplits
      simp only [hs, hsy]
      by_cases hj9 : j = s + 9
      · subst hj9
        have hcl_eq := cleanNineAt_eq_of_prefix hpre hjle
        rw [hcl_eq]
        by_cases hcl : cleanNineAt xs s = true
        · simp only [hcl, beq_self_eq_true, Bool.and_self, ↓reduceIte, List.tail_cons]
          exact List.cons_prefix_cons.mpr ⟨rfl, List.cons_prefix_cons.mpr ⟨rfl, hstep_pre⟩⟩
        · simp only [hcl, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
          exact hstep_pre
      · have hne_b : (j == s + 9) = false := beq_false_of_ne hj9
        simp only [hne_b, Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
        exact hstep_pre

theorem walkRow_carry_block_seeds {P : Type u} [LinearOrder P]
    (k : Nat) (xs : List (Seg P)) (past : List Nat) (i : Nat) :
    ∀ p j, (p, j) ∈ rowBlockPairs i (walkRow (carryNineRule CarryNineParams.default) k xs past i) →
      ∃ s, firstSeedFrom xs p = some s := by
  cases hw : winners (carryNineRule CarryNineParams.default) k xs past i with
  | nil =>
    intro p j hm
    rw [walkRow_nil_of_winners_nil _ _ _ _ _ hw] at hm
    simp [rowBlockPairs] at hm
  | cons j0 restW =>
    have hl1 : (winners (carryNineRule CarryNineParams.default) k xs past i).length = 1 := by
      have hne : (carryNineRule CarryNineParams.default).ends k xs past i ≠ [] := by
        intro h; simp [winners, h] at hw
      simpa [winners] using carry_det k xs past i hne
    rw [hw] at hl1
    cases restW with
    | cons _ _ => simp at hl1
    | nil =>
      obtain ⟨_, hm⟩ := winner_mem _ k xs hw
      obtain ⟨hij, hjlen, _⟩ := mem_ends _ k xs hm
      have hcons := walkRow_cons (carryNineRule CarryNineParams.default) k xs hw
      rw [hcons]
      intro p j hmem
      simp only [rowBlockPairs, List.mem_cons] at hmem
      rcases hmem with h1 | h2
      · cases h1
        obtain ⟨s, hs, _⟩ := winners_carry_dichotomy hw
        exact ⟨s, hs⟩
      · exact walkRow_carry_block_seeds k xs (i :: past) j0 p j h2
termination_by xs.length - i

theorem walkRow_carry_le_len {P : Type u} [LinearOrder P]
    (k : Nat) (xs : List (Seg P)) (past : List Nat) (i : Nat) :
    ∀ x ∈ walkRow (carryNineRule CarryNineParams.default) k xs past i, x ≤ xs.length := by
  cases hw : winners (carryNineRule CarryNineParams.default) k xs past i with
  | nil =>
    intro x hx
    rw [walkRow_nil_of_winners_nil _ _ _ _ _ hw] at hx; cases hx
  | cons j restW =>
    have hl1 : (winners (carryNineRule CarryNineParams.default) k xs past i).length = 1 := by
      have hne : (carryNineRule CarryNineParams.default).ends k xs past i ≠ [] := by
        intro h; simp [winners, h] at hw
      simpa [winners] using carry_det k xs past i hne
    rw [hw] at hl1
    cases restW with
    | cons _ _ => simp at hl1
    | nil =>
      obtain ⟨_, hm⟩ := winner_mem _ k xs hw
      obtain ⟨hij, hjlen, _⟩ := mem_ends _ k xs hm
      rw [walkRow_cons _ k xs hw]
      intro x hx
      rcases List.mem_cons.mp hx with rfl | ht
      · exact hjlen
      · exact walkRow_carry_le_len k xs (i :: past) j x ht
termination_by xs.length - i

theorem rowBlockPairs_mem_of_prefix :
    ∀ (a : Nat) (l1 l2 : List Nat), l1 <+: l2 →
      ∀ pq ∈ rowBlockPairs a l1, pq ∈ rowBlockPairs a l2 := by
  intro a l1
  induction l1 generalizing a with
  | nil => intro _ _ pq hpq; simp [rowBlockPairs] at hpq
  | cons u t ih =>
    intro l2 hp pq hpq
    cases l2 with
    | nil => obtain ⟨w, hw⟩ := hp; cases hw
    | cons v t2 =>
      obtain ⟨rfl, ht⟩ := List.cons_prefix_cons.mp hp
      simp only [rowBlockPairs, List.mem_cons] at hpq ⊢
      rcases hpq with rfl | hmem
      · exact Or.inl rfl
      · exact Or.inr (ih u t2 ht pq hmem)

theorem expandCleanNineSplits_snoc_nonclean {P : Type u} [LinearOrder P]
    (xs : List (Seg P)) :
    ∀ (i : Nat) (pref : List Nat) (jLast : Nat),
      (match firstSeedFrom xs (pref.getLastD i) with
       | some s => !(cleanNineAt xs s && jLast == s + 9)
       | none => true) = true →
      (expandCleanNineSplits xs (i :: (pref ++ [jLast]))).tail =
        (expandCleanNineSplits xs (i :: pref)).tail ++ [jLast] := by
  intro i pref
  induction pref generalizing i with
  | nil =>
    intro jLast hnc
    simp only [List.getLastD_nil] at hnc
    simp only [List.nil_append]
    unfold expandCleanNineSplits
    cases hs : firstSeedFrom xs i with
    | none => simp [expandCleanNineSplits]
    | some s =>
      rw [hs] at hnc
      have hf : (cleanNineAt xs s && jLast == s + 9) = false := by cases h : (cleanNineAt xs s && jLast == s + 9) <;> simp_all
      simp [hf, expandCleanNineSplits]
  | cons a rest ih =>
    intro jLast hnc
    have hlast : (a :: rest).getLastD i = rest.getLastD a := by
      cases rest <;> simp [List.getLastD]
    rw [hlast] at hnc
    have ih' := ih a jLast hnc
    have h1 := expandCleanNineSplits_head_cons xs a (rest ++ [jLast])
    have h2 := expandCleanNineSplits_head_cons xs a rest
    have happ : expandCleanNineSplits xs (a :: (rest ++ [jLast])) =
        expandCleanNineSplits xs (a :: rest) ++ [jLast] := by
      rw [h1, h2, ih']; simp
    simp only [List.cons_append]
    unfold expandCleanNineSplits
    cases hs : firstSeedFrom xs i with
    | none => simpa using happ
    | some s =>
      dsimp only
      split
      · simp [happ]
      · simpa using happ

theorem expandCleanNineSplits_getLast? {P : Type u} [LinearOrder P]
    (xs : List (Seg P)) :
    ∀ (i : Nat) (r : List Nat),
      r ≠ [] → (expandCleanNineSplits xs (i :: r)).tail.getLast? = r.getLast? := by
  intro i r
  induction r generalizing i with
  | nil => intro h; exact absurd rfl h
  | cons j rest ih =>
    intro _
    cases rest with
    | nil =>
      unfold expandCleanNineSplits
      cases firstSeedFrom xs i with
      | none => simp [expandCleanNineSplits]
      | some s =>
        dsimp only
        split <;> simp [expandCleanNineSplits]
    | cons j2 rest2 =>
      have hne : j2 :: rest2 ≠ [] := List.cons_ne_nil _ _
      have ih' := ih j hne
      have hhead := expandCleanNineSplits_head_cons xs j (j2 :: rest2)
      have hne_tail : (expandCleanNineSplits xs (j :: j2 :: rest2)).tail ≠ [] := by
        intro hnil
        rw [hnil] at ih'
        have hs := List.getLast?_isSome.mpr hne
        rw [← ih'] at hs
        simp at hs
      have hlast_eq : (expandCleanNineSplits xs (j :: j2 :: rest2)).getLast? = (j2 :: rest2).getLast? := by
        rw [hhead, List.getLast?_cons_of_ne_nil hne_tail, ih']
      unfold expandCleanNineSplits
      cases firstSeedFrom xs i with
      | none => simpa using hlast_eq
      | some s =>
        dsimp only
        split
        · simp only [List.tail_cons]
          have hne_e : expandCleanNineSplits xs (j :: j2 :: rest2) ≠ [] := by
            rw [hhead]; exact List.cons_ne_nil _ _
          rw [List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _), List.getLast?_cons_of_ne_nil hne_e, hlast_eq, List.getLast?_cons_of_ne_nil hne]
        · simpa using hlast_eq

theorem walkRow_carry_last_rewritten_not_cap9 {P : Type u} [LinearOrder P]
    {xs ys : List (Seg P)} (hpre : xs <+: ys) {k i : Nat} {past : List Nat}
    (hnotpre : ¬ (walkRow (carryNineRule CarryNineParams.default) k xs past i <+:
      walkRow (carryNineRule CarryNineParams.default) k ys past i))
    (hdrop : (walkRow (carryNineRule CarryNineParams.default) k xs past i).dropLast <+:
      walkRow (carryNineRule CarryNineParams.default) k ys past i) :
    ∃ (pref : List Nat) (jLast : Nat) (s : Nat),
      walkRow (carryNineRule CarryNineParams.default) k xs past i = pref ++ [jLast] ∧
      firstSeedFrom xs (pref.getLastD i) = some s ∧
      jLast < s + 9 ∧
      (∃ j', winners (carryNineRule CarryNineParams.default) k ys ((i :: pref).dropLast.reverse ++ past) (pref.getLastD i) = [j'] ∧
        jLast < j' ∧
        (carryNineRule CarryNineParams.default).confirmed k ys ((i :: pref).dropLast.reverse ++ past) (pref.getLastD i) j' = true) := by
  cases hx : walkRow (carryNineRule CarryNineParams.default) k xs past i with
  | nil =>
    rw [hx] at hnotpre; exact absurd List.nil_prefix hnotpre
  | cons j rest =>
    have hhead : (walkRow (carryNineRule CarryNineParams.default) k xs past i).head? = some j := by
      simp [hx]
    have hwx := (walkRow_head?_eq_some_iff _ k xs past i j).mp hhead
    obtain ⟨_, hm⟩ := winner_mem _ k xs hwx
    obtain ⟨hij, hjlen, _⟩ := mem_ends _ k xs hm
    have hconsx := walkRow_cons (carryNineRule CarryNineParams.default) k xs hwx
    rw [hx] at hconsx
    have hrest : rest = walkRow (carryNineRule CarryNineParams.default) k xs (i :: past) j :=
      (List.cons.inj hconsx).2
    cases rest with
    | nil =>
      obtain ⟨j', hwy, hcase⟩ := rewrite_dichotomy hpre hwx
      have hjne : j' ≠ j := by
        intro heq; subst heq
        apply hnotpre
        rw [hx, walkRow_cons _ k ys hwy]
        exact List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩
      rcases hcase with rfl | ⟨_, hjlt, s, _, _, hs, _, hj9, _, _, _, _, _, _, _⟩
      · exact absurd rfl hjne
      · have hheady := (walkRow_head?_eq_some_iff _ k ys past i j').mpr hwy
        have hconf := rewrite_causes_first_upgrade_confirmed hpre hhead hheady hjne
        refine ⟨[], j, s, by simp, hs, hj9, j', ?_, hjlt, ?_⟩
        · simpa using hwy
        · simpa using hconf.2.1
    | cons j2 rest2 =>
      rw [hx] at hdrop
      have hy_head : (walkRow (carryNineRule CarryNineParams.default) k ys past i).head? = some j := by
        cases hy : walkRow (carryNineRule CarryNineParams.default) k ys past i with
        | nil =>
          rw [hy] at hdrop
          simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)] at hdrop
          obtain ⟨w, hw⟩ := hdrop; cases hw
        | cons y0 yrest =>
          rw [hy] at hdrop
          simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.cons_prefix_cons] at hdrop
          simp [hdrop.1]
      have hwy := (walkRow_head?_eq_some_iff _ k ys past i j).mp hy_head
      have hconsy := walkRow_cons (carryNineRule CarryNineParams.default) k ys hwy
      have hnotpre_t : ¬ (walkRow (carryNineRule CarryNineParams.default) k xs (i :: past) j <+:
          walkRow (carryNineRule CarryNineParams.default) k ys (i :: past) j) := by
        intro hp
        apply hnotpre
        rw [hx, hconsy, hrest]
        exact List.cons_prefix_cons.mpr ⟨rfl, hp⟩
      have hdrop_t : (walkRow (carryNineRule CarryNineParams.default) k xs (i :: past) j).dropLast <+:
          walkRow (carryNineRule CarryNineParams.default) k ys (i :: past) j := by
        rw [hconsy] at hdrop
        simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.cons_prefix_cons] at hdrop
        simpa [hrest] using hdrop.2
      obtain ⟨pref, jLast, s, hrec, hs, hj9, j', hwy', hjlt', hconf'⟩ :=
        walkRow_carry_last_rewritten_not_cap9 hpre hnotpre_t hdrop_t
      have hgl_p : (j :: pref).getLastD i = pref.getLastD j := by cases pref <;> rfl
      have hdl : (i :: j :: pref).dropLast.reverse ++ past = (j :: pref).dropLast.reverse ++ (i :: past) := by
        simp [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.reverse_cons, List.append_assoc]
      refine ⟨j :: pref, jLast, s, ?_, ?_, hj9, j', ?_, hjlt', ?_⟩
      · rw [hrest, hrec]; simp
      · rw [hgl_p]; exact hs
      · rw [hdl, hgl_p]; exact hwy'
      · rw [hdl, hgl_p]; exact hconf'
termination_by xs.length - i

/-- (c) `cleanSplitRule` 非末块冻结定理（`Zigzag` 上）：
从 `.fresh` 状态出发，对 `xs : Zigzag P` 与任意延长 `ys`（`xs.toAltSeq.items <+: ys`），
`walkRow cleanSplitRule` 去掉最后一个切点所得的前缀恒为长序列 `walkRow cleanSplitRule` 的前缀。 -/
theorem walkRow_cleanSplit_dropLast_prefix_zigzag {P : Type u} [LinearOrder P]
    {xs : Zigzag P} {ys : List (Seg P)} (hpre : xs.toAltSeq.items <+: ys)
    (k : Nat) (pClean : List Nat) (i : Nat)
    (hstx : evalCleanSplitState xs.toAltSeq.items pClean i = .fresh)
    (hsty : evalCleanSplitState ys pClean i = .fresh) :
    (walkRow cleanSplitRule k xs.toAltSeq.items pClean i).dropLast <+:
      walkRow cleanSplitRule k ys pClean i := by
  rw [walkRow_cleanSplit_eq_expand k xs.toAltSeq.items (pCarry := []) hstx,
    walkRow_cleanSplit_eq_expand k ys (pCarry := []) hsty]
  set r1 := walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items [] i
  set r2 := walkRow (carryNineRule CarryNineParams.default) k ys [] i
  by_cases hrp : r1 <+: r2
  · have hfull := expandCleanNineSplits_prefix_of_walk_prefix hpre i r1 r2 hrp
      (walkRow_carry_le_len k xs.toAltSeq.items [] i)
      (walkRow_carry_block_seeds k xs.toAltSeq.items [] i)
    exact List.IsPrefix.trans (List.dropLast_prefix _) hfull
  · have hdrop := walkRow_dropLast_prefix_zigzag (xs := xs) hpre k [] i
    obtain ⟨pref, jLast, s, hr1_eq, hs, hj9, _⟩ :=
      walkRow_carry_last_rewritten_not_cap9 hpre hrp hdrop
    have hnc : (match firstSeedFrom xs.toAltSeq.items (pref.getLastD i) with
        | some s' => !(cleanNineAt xs.toAltSeq.items s' && jLast == s' + 9)
        | none => true) = true := by
      rw [hs]
      have hne9 : (jLast == s + 9) = false := beq_false_of_ne (by omega)
      simp [hne9]
    have hsnoc := expandCleanNineSplits_snoc_nonclean xs.toAltSeq.items i pref jLast hnc
    change r1 = pref ++ [jLast] at hr1_eq
    rw [hr1_eq, hsnoc, dropLast_append_singleton]
    have hpref_pre : pref <+: r2 := by
      have : r1.dropLast = pref := by rw [hr1_eq, dropLast_append_singleton]
      rw [← this]; exact hdrop
    have hpref_le : ∀ x ∈ pref, x ≤ xs.toAltSeq.items.length := fun x hx =>
      walkRow_carry_le_len k xs.toAltSeq.items [] i x (by change x ∈ r1; rw [hr1_eq]; exact List.mem_append_left _ hx)
    have hpref_seeds : ∀ p q, (p, q) ∈ rowBlockPairs i pref →
        ∃ s', firstSeedFrom xs.toAltSeq.items p = some s' := fun p q hpq =>
      walkRow_carry_block_seeds k xs.toAltSeq.items [] i p q
        (by change (p, q) ∈ rowBlockPairs i r1; rw [hr1_eq]; exact rowBlockPairs_mem_of_prefix i pref (pref ++ [jLast]) (List.prefix_append _ _) (p, q) hpq)
    exact expandCleanNineSplits_prefix_of_walk_prefix hpre i pref r2 hpref_pre hpref_le hpref_seeds

/-- (c) `cleanSplitRule` 终局延迟精确上界 `N = 10`（整行版，`Zigzag` 上）：
`walkRow cleanSplitRule` 中满足 `c + 10 ≤ xs.length` 的切点前缀，在任意延长 `ys` 下保持前缀。
`N = 9` 另由 14 段反例 `CleanSplitDelayBoundNine` 否证，故 `N = 10` 为精确最小常数。 -/
theorem walkRow_cleanSplit_confirm_delay_bound_ten_row {P : Type u} [LinearOrder P]
    {xs : Zigzag P} {ys : List (Seg P)} (hpre : xs.toAltSeq.items <+: ys)
    (k : Nat) (pClean : List Nat) (i : Nat)
    (hstx : evalCleanSplitState xs.toAltSeq.items pClean i = .fresh)
    (hsty : evalCleanSplitState ys pClean i = .fresh) :
    (walkRow cleanSplitRule k xs.toAltSeq.items pClean i).takeWhile
        (fun c => decide (c + 10 ≤ xs.toAltSeq.items.length)) <+:
      walkRow cleanSplitRule k ys pClean i := by
  set cs1 := walkRow cleanSplitRule k xs.toAltSeq.items pClean i
  set cs2 := walkRow cleanSplitRule k ys pClean i
  set tw := cs1.takeWhile (fun c => decide (c + 10 ≤ xs.toAltSeq.items.length))
  by_cases hall : tw.length < cs1.length
  · have htw_pre : tw <+: cs1.dropLast := by
      have h1 : tw <+: cs1 := List.takeWhile_prefix _
      rw [List.dropLast_eq_take]
      obtain ⟨tail, htail⟩ := h1
      have hsub : tw.length ≤ cs1.length - 1 := by omega
      refine ⟨tail.take (cs1.length - 1 - tw.length), ?_⟩
      have hsub' : tw.length ≤ (tw ++ tail).length - 1 := by rw [htail]; exact hsub
      rw [← htail, List.take_append, List.take_of_length_le hsub']
    exact List.IsPrefix.trans htw_pre
      (walkRow_cleanSplit_dropLast_prefix_zigzag hpre k pClean i hstx hsty)
  · have htw_eq : tw = cs1 := by
      have h1 : tw <+: cs1 := List.takeWhile_prefix _
      obtain ⟨tail, htail⟩ := h1
      have htail_nil : tail = [] := by
        have := congrArg List.length htail
        simp only [List.length_append] at this
        have : tail.length = 0 := by omega
        exact List.eq_nil_of_length_eq_zero this
      simpa [htail_nil] using htail
    rw [htw_eq]
    change cs1 <+: cs2
    rw [show cs1 = (expandCleanNineSplits xs.toAltSeq.items (i :: walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items [] i)).tail from
      walkRow_cleanSplit_eq_expand k xs.toAltSeq.items (pCarry := []) hstx,
      show cs2 = (expandCleanNineSplits ys (i :: walkRow (carryNineRule CarryNineParams.default) k ys [] i)).tail from
      walkRow_cleanSplit_eq_expand k ys (pCarry := []) hsty]
    set r1 := walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items [] i
    set r2 := walkRow (carryNineRule CarryNineParams.default) k ys [] i
    cases hr1 : r1 with
    | nil => simp [expandCleanNineSplits]
    | cons a rest =>
      have hr1_ne : r1 ≠ [] := by rw [hr1]; exact List.cons_ne_nil _ _
      have hcs1_eq : cs1 = (expandCleanNineSplits xs.toAltSeq.items (i :: r1)).tail :=
        walkRow_cleanSplit_eq_expand k xs.toAltSeq.items (pCarry := []) hstx
      have hlast_eq := expandCleanNineSplits_getLast? xs.toAltSeq.items i r1 hr1_ne
      obtain ⟨jLast, hjLast⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hr1_ne)
      rw [hjLast] at hlast_eq
      have hjLast_mem : jLast ∈ cs1 := by
        rw [hcs1_eq]
        exact List.mem_of_getLast? hlast_eq
      have hjLast_10 : jLast + 10 ≤ xs.toAltSeq.items.length := by
        have hmem_tw : jLast ∈ tw := by rw [htw_eq]; exact hjLast_mem
        have hp := mem_takeWhile_imp hmem_tw
        simpa using hp
      have hi_le : i ≤ xs.toAltSeq.items.length := by
        have hheadR : (walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items [] i).head? = some a := by
          change r1.head? = some a; rw [hr1]; rfl
        have hwR := (walkRow_head?_eq_some_iff _ k xs.toAltSeq.items [] i a).mp hheadR
        obtain ⟨_, hm⟩ := winner_mem _ k xs.toAltSeq.items hwR
        obtain ⟨hia, halen, _⟩ := mem_ends _ k xs.toAltSeq.items hm
        omega
      have hgeom := walkRow_geometry carry_det k xs.toAltSeq.items CoarseDirPolicy.firstSegment (past := []) hi_le
      have hchain_r1 : r1.IsChain (· < ·) := (List.isChain_cons.mp hgeom.1).2
      have hall_r1 : ∀ c ∈ r1, c + 10 ≤ xs.toAltSeq.items.length := by
        have hle_last : ∀ (l : List Nat) (x z : Nat),
            l.IsChain (· < ·) → l.getLast? = some z → x ∈ l → x ≤ z := by
          intro l
          induction l with
          | nil => intro _ _ _ _ hm; cases hm
          | cons u t ih =>
            intro x z hch hgl hm
            cases t with
            | nil =>
              simp at hgl hm; subst hgl hm; omega
            | cons v t' =>
              have hch' := List.isChain_cons_cons.mp hch
              have hgl' : (v :: t').getLast? = some z := by simpa using hgl
              have hv_le : v ≤ z := ih v z hch'.2 hgl' List.mem_cons_self
              rcases List.mem_cons.mp hm with rfl | hmt
              · omega
              · exact ih x z hch'.2 hgl' hmt
        intro c hc
        have hcl : c ≤ jLast := hle_last r1 c jLast hchain_r1 hjLast hc
        omega
      have hr1_tw : r1.takeWhile (fun c => decide (c + 10 ≤ xs.toAltSeq.items.length)) = r1 :=
        takeWhile_eq_self fun c hc => decide_eq_true (hall_r1 c hc)
      have hrp : r1 <+: r2 := by
        have h10 := confirm_delay_bound_ten_row (xs := xs) hpre k [] i
        simpa [r1, r2, hr1_tw] using h10
      have hfull := expandCleanNineSplits_prefix_of_walk_prefix hpre i r1 r2 hrp
        (walkRow_carry_le_len k xs.toAltSeq.items [] i)
        (walkRow_carry_block_seeds k xs.toAltSeq.items [] i)
      simpa [hr1] using hfull

/-- (c) `cleanSplitRule` 终局延迟精确上界 `N = 10`（首块版，`Zigzag` 上）。 -/
theorem walkRow_cleanSplit_confirm_delay_bound_ten_head {P : Type u} [LinearOrder P]
    {xs : Zigzag P} {ys : List (Seg P)} (hpre : xs.toAltSeq.items <+: ys)
    {k i c : Nat} {pClean : List Nat}
    (hstx : evalCleanSplitState xs.toAltSeq.items pClean i = .fresh)
    (hsty : evalCleanSplitState ys pClean i = .fresh)
    (hx : (walkRow cleanSplitRule k xs.toAltSeq.items pClean i).head? = some c)
    (h10 : c + 10 ≤ xs.toAltSeq.items.length) :
    (walkRow cleanSplitRule k ys pClean i).head? = some c := by
  have hrow := walkRow_cleanSplit_confirm_delay_bound_ten_row hpre k pClean i hstx hsty
  cases hcs : walkRow cleanSplitRule k xs.toAltSeq.items pClean i with
  | nil => simp [hcs] at hx
  | cons a rest =>
    rw [hcs] at hx hrow
    simp only [List.head?_cons, Option.some.injEq] at hx
    subst hx
    rw [List.takeWhile_cons, decide_eq_true h10] at hrow
    cases hy : walkRow cleanSplitRule k ys pClean i with
    | nil =>
      rw [hy] at hrow; obtain ⟨w, hw⟩ := hrow; cases hw
    | cons b brest =>
      rw [hy] at hrow
      obtain ⟨rfl, _⟩ := List.cons_prefix_cons.mp hrow
      rfl

/-- (d) `cleanSplitRule` 改写次数定理（整行同下标至多改写一次，`Zigzag` 上）：
对任意前缀链 `xs <+: ys <+: zs`（`xs, ys : Zigzag P`），若同一下标 `m` 在 `xs` 与 `ys` 上被改写
（`a ≠ b`），则在任意进一步延长 `zs` 上下标 `m` 恒固定为 `b`（不再发生第二次改写）。 -/
theorem walkRow_cleanSplit_idx_at_most_once_zigzag {P : Type u} [LinearOrder P]
    {xs ys : Zigzag P} {zs : List (Seg P)}
    (hxy : xs.toAltSeq.items <+: ys.toAltSeq.items)
    (hyz : ys.toAltSeq.items <+: zs)
    {k i m a b : Nat} {pClean : List Nat}
    (hstx : evalCleanSplitState xs.toAltSeq.items pClean i = .fresh)
    (hsty : evalCleanSplitState ys.toAltSeq.items pClean i = .fresh)
    (hstz : evalCleanSplitState zs pClean i = .fresh)
    (hx : (walkRow cleanSplitRule k xs.toAltSeq.items pClean i)[m]? = some a)
    (hy : (walkRow cleanSplitRule k ys.toAltSeq.items pClean i)[m]? = some b)
    (hne : a ≠ b) :
    (walkRow cleanSplitRule k zs pClean i)[m]? = some b := by
  set csX := walkRow cleanSplitRule k xs.toAltSeq.items pClean i
  set csY := walkRow cleanSplitRule k ys.toAltSeq.items pClean i
  set csZ := walkRow cleanSplitRule k zs pClean i
  set rX := walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items [] i
  set rY := walkRow (carryNineRule CarryNineParams.default) k ys.toAltSeq.items [] i
  set rZ := walkRow (carryNineRule CarryNineParams.default) k zs [] i
  have hdl_xy := walkRow_cleanSplit_dropLast_prefix_zigzag hxy k pClean i hstx hsty
  have hm_lt_x : m < csX.length := (List.getElem?_eq_some_iff.mp hx).1
  have hm_last : m + 1 = csX.length := by
    by_contra hne_l
    have hlt_dl : m < csX.dropLast.length := by simp; omega
    have h1 := getElem?_of_prefix hdl_xy hlt_dl
    have h2 : csX.dropLast[m]? = csX[m]? := by
      rw [List.dropLast_eq_take, List.getElem?_take_of_lt (by omega)]
    rw [h2, hx, hy] at h1
    exact hne (Option.some.inj h1)
  have hnot_rpre : ¬ (rX <+: rY) := by
    intro hrp
    have hfull := expandCleanNineSplits_prefix_of_walk_prefix hxy i rX rY hrp
      (walkRow_carry_le_len k xs.toAltSeq.items [] i)
      (walkRow_carry_block_seeds k xs.toAltSeq.items [] i)
    rw [← walkRow_cleanSplit_eq_expand k xs.toAltSeq.items (pCarry := []) hstx,
      ← walkRow_cleanSplit_eq_expand k ys.toAltSeq.items (pCarry := []) hsty] at hfull
    have h1 := getElem?_of_prefix hfull hm_lt_x
    rw [hx, hy] at h1
    exact hne (Option.some.inj h1)
  have hdrop_r := walkRow_dropLast_prefix_zigzag (xs := xs) hxy k [] i
  obtain ⟨pref, jLast, s, hrX_eq, hsx, hj9, j', hwy', hjlt', hconf'⟩ :=
    walkRow_carry_last_rewritten_not_cap9 hxy hnot_rpre hdrop_r
  change rX = pref ++ [jLast] at hrX_eq
  have hpref_pre_rY : pref <+: rY := by
    have : rX.dropLast = pref := by rw [hrX_eq, dropLast_append_singleton]
    rw [← this]; exact hdrop_r
  have hpref_pre_rZ : pref <+: rZ := by
    have hxz : xs.toAltSeq.items <+: zs := List.IsPrefix.trans hxy hyz
    have hdrop_xz := walkRow_dropLast_prefix_zigzag (xs := xs) hxz k [] i
    have : rX.dropLast = pref := by rw [hrX_eq, dropLast_append_singleton]
    rw [← this]; exact hdrop_xz
  have hstep_walk : ∀ (w : List (Seg P)) (p0 : List Nat) (a0 : Nat) (pr : List Nat),
      pr <+: walkRow (carryNineRule CarryNineParams.default) k w p0 a0 →
      walkRow (carryNineRule CarryNineParams.default) k w p0 a0 =
        pr ++ walkRow (carryNineRule CarryNineParams.default) k w ((a0 :: pr).dropLast.reverse ++ p0) (pr.getLastD a0) := by
    intro w p0 a0 pr
    induction pr generalizing p0 a0 with
    | nil => intro _; simp
    | cons u rest ih =>
      intro hp
      have hhead : (walkRow (carryNineRule CarryNineParams.default) k w p0 a0).head? = some u := by
        cases hw : walkRow (carryNineRule CarryNineParams.default) k w p0 a0 with
        | nil => rw [hw] at hp; obtain ⟨w0, hw0⟩ := hp; cases hw0
        | cons v vt =>
          rw [hw] at hp; obtain ⟨rfl, _⟩ := List.cons_prefix_cons.mp hp; rfl
      have hwu := (walkRow_head?_eq_some_iff _ k w p0 a0 u).mp hhead
      have hcons := walkRow_cons (carryNineRule CarryNineParams.default) k w hwu
      rw [hcons] at hp ⊢
      have hrest_pre := (List.cons_prefix_cons.mp hp).2
      have htail := ih (a0 :: p0) u hrest_pre
      have hgl : (u :: rest).getLastD a0 = rest.getLastD u := by cases rest <;> simp [List.getLastD]
      rw [hgl, List.cons_append]
      congr 1
      have hdl : (a0 :: u :: rest).dropLast.reverse ++ p0 = (u :: rest).dropLast.reverse ++ (a0 :: p0) := by
        simp [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.reverse_cons, List.append_assoc]
      rw [hdl]; exact htail
  have hwyz := (winners_stable carryNine_default_interfaceLaws carry_det k hyz hwy' hconf').1
  have hrY_split : pref ++ [j'] <+: rY := by
    change pref ++ [j'] <+: walkRow (carryNineRule CarryNineParams.default) k ys.toAltSeq.items [] i
    rw [hstep_walk ys.toAltSeq.items [] i pref hpref_pre_rY,
      walkRow_cons _ k ys.toAltSeq.items hwy']
    simp
  have hrZ_split : pref ++ [j'] <+: rZ := by
    change pref ++ [j'] <+: walkRow (carryNineRule CarryNineParams.default) k zs [] i
    rw [hstep_walk zs [] i pref hpref_pre_rZ,
      walkRow_cons _ k zs hwyz]
    simp
  have hsy := firstSeedFrom_prefix hxy hsx
  have hnc_y : (match firstSeedFrom ys.toAltSeq.items (pref.getLastD i) with
      | some s' => !(cleanNineAt ys.toAltSeq.items s' && j' == s' + 9)
      | none => true) = true := by
    rw [hsy]
    by_cases hj'9 : j' = s + 9
    · have hcl_f : cleanNineAt ys.toAltSeq.items s = false := by
        cases hcl : cleanNineAt ys.toAltSeq.items s with
        | false => rfl
        | true =>
          exfalso
          have hw9y := cleanNineAt_imp_window9 hcl
          obtain ⟨z9, hz9⟩ := Option.isSome_iff_exists.mp hw9y
          have hwx_last : winners (carryNineRule CarryNineParams.default) k xs.toAltSeq.items
              ((i :: pref).dropLast.reverse) (pref.getLastD i) = [jLast] := by
            have hsp := hstep_walk xs.toAltSeq.items [] i pref (by change pref <+: rX; rw [hrX_eq]; exact List.prefix_append _ _)
            change rX = _ at hsp
            rw [hrX_eq] at hsp
            have h1 := List.append_cancel_left hsp
            simp only [List.append_nil] at h1
            exact (walkRow_head?_eq_some_iff _ k xs.toAltSeq.items _ _ jLast).mp (by rw [← h1]; rfl)
          obtain ⟨s2, hs2, hdich⟩ := winners_carry_dichotomy hwx_last
          rw [hsx] at hs2; cases hs2
          rcases hdich with hconf_x | ⟨_, _, ⟨z_x, lv_x, hzw_x, hlv_x, hnot_x⟩, _⟩
          · have hst := (winners_stable carryNine_default_interfaceLaws carry_det k hxy hwx_last hconf_x).1
            simp only [List.append_nil] at hwy'
            rw [hwy'] at hst
            injection hst with heq
            omega
          · have hjlt_x : jLast < xs.toAltSeq.items.length := (List.getElem?_eq_some_iff.mp hlv_x).1
            have hlv_y : ys.toAltSeq.items[jLast]? = some lv_x := by
              rw [← getElem?_of_prefix hxy hjlt_x, hlv_x]
            have hzw_y : Center.window? ys.toAltSeq.items s jLast = some z_x := by
              rw [window?_prefix hxy (by omega), hzw_x]
            obtain ⟨seg, hget_y, _, hov⟩ := window?_getElem?_overlaps hz9 (by omega) hj9
            rw [hlv_y] at hget_y; cases hget_y
            rw [same_start_core_eq hz9 hzw_y] at hov
            exact hnot_x hov
      simp [hcl_f]
    · simp [beq_false_of_ne hj'9]
  have hnc_x : (match firstSeedFrom xs.toAltSeq.items (pref.getLastD i) with
      | some s' => !(cleanNineAt xs.toAltSeq.items s' && jLast == s' + 9)
      | none => true) = true := by
    rw [hsx]; simp [beq_false_of_ne (by omega : jLast ≠ s + 9)]
  have hcsX_snoc : csX = (expandCleanNineSplits xs.toAltSeq.items (i :: pref)).tail ++ [jLast] := by
    rw [show csX = (expandCleanNineSplits xs.toAltSeq.items (i :: rX)).tail from
      walkRow_cleanSplit_eq_expand k xs.toAltSeq.items (pCarry := []) hstx, hrX_eq]
    exact expandCleanNineSplits_snoc_nonclean xs.toAltSeq.items i pref jLast hnc_x
  have hle_y : ∀ x ∈ pref ++ [j'], x ≤ ys.toAltSeq.items.length := fun x hx =>
    walkRow_carry_le_len k ys.toAltSeq.items [] i x (hrY_split.subset hx)
  have hseeds_y : ∀ p q, (p, q) ∈ rowBlockPairs i (pref ++ [j']) →
      ∃ s', firstSeedFrom ys.toAltSeq.items p = some s' := fun p q hpq =>
    walkRow_carry_block_seeds k ys.toAltSeq.items [] i p q
      (rowBlockPairs_mem_of_prefix i (pref ++ [j']) rY hrY_split (p, q) hpq)
  have hcsY_pre : (expandCleanNineSplits ys.toAltSeq.items (i :: (pref ++ [j']))).tail <+: csY := by
    rw [show csY = (expandCleanNineSplits ys.toAltSeq.items (i :: rY)).tail from
      walkRow_cleanSplit_eq_expand k ys.toAltSeq.items (pCarry := []) hsty]
    exact expandCleanNineSplits_prefix_of_walk_prefix (List.prefix_refl _) i (pref ++ [j']) rY hrY_split hle_y hseeds_y
  have hcsZ_pre : (expandCleanNineSplits ys.toAltSeq.items (i :: (pref ++ [j']))).tail <+: csZ := by
    rw [show csZ = (expandCleanNineSplits zs (i :: rZ)).tail from
      walkRow_cleanSplit_eq_expand k zs (pCarry := []) hstz]
    exact expandCleanNineSplits_prefix_of_walk_prefix hyz i (pref ++ [j']) rZ hrZ_split hle_y hseeds_y
  have hexp_pref_eq : (expandCleanNineSplits xs.toAltSeq.items (i :: pref)).tail =
      (expandCleanNineSplits ys.toAltSeq.items (i :: pref)).tail := by
    have hle_p : ∀ x ∈ pref, x ≤ xs.toAltSeq.items.length := fun x hx =>
      walkRow_carry_le_len k xs.toAltSeq.items [] i x (by change x ∈ rX; rw [hrX_eq]; exact List.mem_append_left _ hx)
    have hseeds_p : ∀ p q, (p, q) ∈ rowBlockPairs i pref →
        ∃ s', firstSeedFrom xs.toAltSeq.items p = some s' := fun p q hpq =>
      walkRow_carry_block_seeds k xs.toAltSeq.items [] i p q
        (by change (p, q) ∈ rowBlockPairs i rX; rw [hrX_eq]; exact rowBlockPairs_mem_of_prefix i pref (pref ++ [jLast]) (List.prefix_append _ _) (p, q) hpq)
    have haux : ∀ (a : Nat) (l : List Nat),
        (∀ x ∈ l, x ≤ xs.toAltSeq.items.length) →
        (∀ p q, (p, q) ∈ rowBlockPairs a l → ∃ s', firstSeedFrom xs.toAltSeq.items p = some s') →
        expandCleanNineSplits xs.toAltSeq.items (a :: l) = expandCleanNineSplits ys.toAltSeq.items (a :: l) := by
      intro a l
      induction l generalizing a with
      | nil => intro _ _; simp [expandCleanNineSplits]
      | cons u t ih =>
        intro hl hs'
        obtain ⟨s', hs1⟩ := hs' a u (by simp [rowBlockPairs])
        have hs2 := firstSeedFrom_prefix hxy hs1
        have hu_le : u ≤ xs.toAltSeq.items.length := hl u List.mem_cons_self
        have iht := ih u (fun x hx => hl x (List.mem_cons_of_mem u hx))
          (fun p q hpq => hs' p q (List.mem_cons_of_mem (a, u) hpq))
        unfold expandCleanNineSplits
        simp only [hs1, hs2]
        by_cases hu9 : u = s' + 9
        · subst hu9
          rw [cleanNineAt_eq_of_prefix hxy hu_le, iht]
        · simp [beq_false_of_ne hu9, iht]
    exact congrArg List.tail (haux i pref hle_p hseeds_p)
  have hsnoc_y := expandCleanNineSplits_snoc_nonclean ys.toAltSeq.items i pref j' hnc_y
  have hm_eq_len : m = (expandCleanNineSplits xs.toAltSeq.items (i :: pref)).tail.length := by
    have := congrArg List.length hcsX_snoc
    simp only [List.length_append, List.length_singleton] at this
    omega
  have hget_pref_y : ((expandCleanNineSplits ys.toAltSeq.items (i :: (pref ++ [j']))).tail)[m]? = some j' := by
    rw [hsnoc_y, ← hexp_pref_eq, hm_eq_len]
    simp
  have hlt_y : m < (expandCleanNineSplits ys.toAltSeq.items (i :: (pref ++ [j']))).tail.length := by
    rw [hsnoc_y, ← hexp_pref_eq, hm_eq_len]; simp
  have hby : csY[m]? = some j' := by
    rw [← getElem?_of_prefix hcsY_pre hlt_y, hget_pref_y]
  have hbz : csZ[m]? = some j' := by
    rw [← getElem?_of_prefix hcsZ_pre hlt_y, hget_pref_y]
  rw [hy] at hby
  cases hby
  exact hbz

/-! ## 五、(a3) `R` 与 `sameLevelRule 0 sub` 一致的精确充要条件 -/

theorem carry_winner_eq_add_three_iff_zigzag {P : Type u} [LinearOrder P]
    (zz : Zigzag P) (past : List Nat) (i : Nat)
    (hcs : Center.CanSeedCenter zz.toAltSeq.items i = true) :
    winners (carryNineRule CarryNineParams.default) 0 zz.toAltSeq.items past i = [i + 3] ↔
      extRun zz.toAltSeq.items i = 3 ∧ i + 3 < zz.toAltSeq.items.length := by
  set xs := zz.toAltSeq.items
  have hw3 : (Center.window? xs i (i + 3)).isSome = true := by
    rw [window3_isSome_iff_canSeed]; exact hcs
  have hseed : firstSeedFrom xs i = some i := by
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hw3
    have hle : i + 3 ≤ xs.length := (window?_info hz).2.2.2.1
    unfold firstSeedFrom
    have hpos : 0 < xs.length - i := by omega
    obtain ⟨m, hm⟩ : ∃ m, xs.length - i = m + 1 := ⟨xs.length - i - 1, by omega⟩
    rw [hm, List.range_succ_eq_map, List.map_cons, List.find?_cons]
    simp [hw3]
  constructor
  · intro hw
    obtain ⟨sc, hm⟩ := winner_mem _ 0 xs hw
    obtain ⟨_, hjlen, hr⟩ := mem_ends _ 0 xs hm
    change carryScore CarryNineParams.default xs past i (i + 3) = some sc at hr
    rcases carryScore_default_cases hr with ⟨hc0, _⟩ | ⟨hc1, _⟩
    · obtain ⟨s', hs', hcases⟩ := carryClass_default_eq_zero_cases hc0
      rw [hseed] at hs'; cases hs'
      rcases hcases with ⟨h9, _⟩ | ⟨_, _, z', lv', hw', hlv', hnot'⟩
      · omega
      · have heq := extRun_eq_window_break hw' (by
          intro lv hlv2; rw [hlv'] at hlv2; cases hlv2; exact hnot')
        have hlt : i + 3 < xs.length := (List.getElem?_eq_some_iff.mp hlv').1
        exact ⟨by omega, hlt⟩
    · exfalso
      rw [carryClass_default_at_seed hseed] at hc1
      have hbad : (i + 3 > xs.length || i + 3 < i + 3) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hc1
      have hcap : (i + 9 ≤ i + 3 && (Center.window? xs i (i + 9)).isSome) = false := by
        have : ¬ (i + 9 ≤ i + 3) := by omega
        simp [this]
      simp only [hcap, Bool.false_eq_true, ↓reduceIte] at hc1
      split at hc1
      · rename_i hpb
        have hp := (Bool.and_eq_true _ _).mp hpb
        obtain ⟨_, z1, next1, _, k1, n1, hwz1, _, hth1, hfs1, hwn1, _, _⟩ :=
          earlyTimingPullback_implies_third_and_zZone_expansion hp.1
        have h1 := window?_info hwz1
        have h2 := thirdAt_imp_start_add_three_le hth1
        have h3 := (firstSeedFrom_props hfs1).1
        have h4 := window?_info hwn1
        omega
      · split at hc1
        · cases hc1
        · simp at hc1
          split at hc1
          · split at hc1 <;> cases hc1
          · cases hc1
  · intro ⟨he3, hlt⟩
    obtain ⟨j, hj, hcase⟩ := carry_winner_of_ordinary_or_pullback (k := 0) (past := past) hseed (by omega) (by omega)
    rcases hcase with rfl | ⟨_, hpb, _, _⟩
    · simpa [he3] using hj
    · exfalso
      obtain ⟨z, hz, _, _, hbreak⟩ := window?_extRun_max_break hw3
      have hz3 : Center.window? xs i (i + 3) = some z := by simpa [he3] using hz
      have hlv : xs[i + 3]? = some (xs[i + 3]'hlt) := List.getElem?_eq_getElem hlt
      have hnot : ¬ z.extendsWith (xs[i + 3]'hlt) := by apply hbreak; simp [he3]
      have hfalse := earlyTimingPullback_false_of_short3 hz3 hlv hnot (zigzag_localJoinAltAt zz i) j
      rw [hfalse] at hpb; cases hpb

theorem carry_winners_nil_of_unseeded_iff_zigzag {P : Type u} [LinearOrder P]
    (zz : Zigzag P) (past : List Nat) (i : Nat)
    (hno : Center.CanSeedCenter zz.toAltSeq.items i = false) :
    winners (carryNineRule CarryNineParams.default) 0 zz.toAltSeq.items past i = [] ↔
      (i + 4 > zz.toAltSeq.items.length ∨
        (i + 1 + extRun zz.toAltSeq.items (i + 1) = zz.toAltSeq.items.length ∧
         extRun zz.toAltSeq.items (i + 1) < 9)) := by
  set xs := zz.toAltSeq.items
  have hw3_f : (Center.window? xs i (i + 3)).isSome = false := by
    rw [window3_isSome_iff_canSeed]; exact hno
  by_cases hshort : i + 4 > xs.length
  · have hseed_none : firstSeedFrom xs i = none := by
      cases hs : firstSeedFrom xs i with
      | none => rfl
      | some s =>
        exfalso
        have hp := firstSeedFrom_props hs
        have hsi : s = i := by omega
        subst hsi
        rw [hw3_f] at hp
        exact Bool.noConfusion hp.2.2.1
    have hends : (carryNineRule CarryNineParams.default).ends 0 xs past i = [] := by
      apply ends_nil_of_rank_none
      intro j; simp [carryNineRule, carryScore, carryClass, carrySeed?_default, hseed_none]
    simp [winners, hends, hshort]
  · push Not at hshort
    have hseed_succ : firstSeedFrom xs i = some (i + 1) := by
      obtain ⟨s, hs, hs_le⟩ := zigzag_seed_within_one zz hshort
      have hge := (firstSeedFrom_props hs).1
      have hne : s ≠ i := by
        intro heq; subst heq
        have hp := (firstSeedFrom_props hs).2.2.1
        rw [hw3_f] at hp; cases hp
      have : s = i + 1 := by omega
      rwa [this] at hs
    have hnot_short : ¬ (i + 4 > xs.length) := by omega
    simp only [hnot_short, false_or]
    have hprops := firstSeedFrom_props hseed_succ
    have hle_len : i + 1 + extRun xs (i + 1) ≤ xs.length := by
      have := extRun_le_len_sub xs (i + 1)
      have := hprops.2.1
      omega
    constructor
    · intro hnil
      by_cases h9 : 9 ≤ extRun xs (i + 1)
      · exfalso
        have hw9 := window?_of_le_extRun (j := i + 1 + 9) hprops.2.2.1 (by omega) (by omega)
        have hwin := carry_winner_of_window9 (k := 0) (past := past) hseed_succ hw9
        rw [hwin] at hnil; cases hnil
      · by_cases hlt : i + 1 + extRun xs (i + 1) < xs.length
        · exfalso
          obtain ⟨j, hj, _⟩ := carry_winner_of_ordinary_or_pullback (k := 0) (past := past)
            hseed_succ (by omega) hlt
          rw [hj] at hnil; cases hnil
        · exact ⟨by omega, by omega⟩
    · intro ⟨hunbrk, hlt9⟩
      exact carry_winners_nil_of_unbroken_lt9 hseed_succ hlt9 hunbrk

/-- (a3) 主定理（`R` 与 `sameLevelRule 0 sub` 两行一致的精确充要条件，`Zigzag`）：
对任意共端交替段列 `zz : Zigzag P`、任意委托子规则 `sub`、历史 `past` 与起点 `i`，
`walkRow R 0 xs past i = walkRow (sameLevelRule 0 sub) 0 xs past i` 当且仅当可判定条件
`carryEqSameLevelCond sub xs past i = true`。 -/
theorem walkRow_carry_eq_sameLevel_zero_iff_zigzag {P : Type u} [LinearOrder P]
    (sub : BlockRule.{u}) (zz : Zigzag P) (past : List Nat) (i : Nat) :
    walkRow (carryNineRule CarryNineParams.default) 0 zz.toAltSeq.items past i =
        walkRow (sameLevelRule 0 sub) 0 zz.toAltSeq.items past i ↔
      carryEqSameLevelCond sub zz.toAltSeq.items past i = true := by
  set xs := zz.toAltSeq.items
  have hsl := winners_sameLevel_zero_eq sub xs past i
  by_cases hcs : Center.CanSeedCenter xs i = true
  · simp only [hcs, ↓reduceIte] at hsl
    have hw3 : (Center.window? xs i (i + 3)).isSome = true := by
      rw [window3_isSome_iff_canSeed]; exact hcs
    obtain ⟨z3, hz3⟩ := Option.isSome_iff_exists.mp hw3
    have hle3 : i + 3 ≤ zz.toAltSeq.items.length := (window?_info hz3).2.2.2.1
    have hcons_sl := walkRow_cons (sameLevelRule 0 sub) 0 xs hsl
    have ih := walkRow_carry_eq_sameLevel_zero_iff_zigzag sub zz (i :: past) (i + 3)
    have hcond_step : carryEqSameLevelCond sub xs past i =
        (decide (extRun xs i = 3 ∧ i + 3 < xs.length) &&
          carryEqSameLevelCond sub xs (i :: past) (i + 3)) := by
      unfold carryEqSameLevelCond
      rw [hcons_sl]
      set slTail := walkRow (sameLevelRule 0 sub) 0 xs (i :: past) (i + 3)
      dsimp only
      have hgl : ((i + 3) :: slTail).getLastD i = slTail.getLastD (i + 3) := by
        cases slTail <;> rfl
      rw [hgl]
      simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.all_cons, Bool.and_assoc]
    rw [hcond_step, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro heq
      rw [hcons_sl] at heq
      have hheadR : (walkRow (carryNineRule CarryNineParams.default) 0 xs past i).head? = some (i + 3) := by
        rw [heq]; rfl
      have hwR := (walkRow_head?_eq_some_iff _ 0 xs past i (i + 3)).mp hheadR
      have hshort3 := (carry_winner_eq_add_three_iff_zigzag zz past i hcs).mp hwR
      have htail_eq : walkRow (carryNineRule CarryNineParams.default) 0 xs (i :: past) (i + 3) =
          walkRow (sameLevelRule 0 sub) 0 xs (i :: past) (i + 3) := by
        rw [walkRow_cons _ 0 xs hwR] at heq
        exact (List.cons.inj heq).2
      exact ⟨hshort3, ih.mp htail_eq⟩
    · intro ⟨hshort3, htail_c⟩
      have hwR := (carry_winner_eq_add_three_iff_zigzag zz past i hcs).mpr hshort3
      rw [walkRow_cons _ 0 xs hwR, hcons_sl, ih.mpr htail_c]
  · have hcf : Center.CanSeedCenter xs i = false := Bool.eq_false_iff.mpr hcs
    simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hsl
    have hnil_sl := walkRow_nil_of_winners_nil _ _ _ _ _ hsl
    have hcond_base : carryEqSameLevelCond sub xs past i = true ↔
        (i + 4 > xs.length ∨ (i + 1 + extRun xs (i + 1) = xs.length ∧ extRun xs (i + 1) < 9)) := by
      unfold carryEqSameLevelCond
      rw [hnil_sl]
      simp only [List.dropLast_singleton, List.all_nil, Bool.true_and, List.getLastD_nil]
      by_cases hgt : i + 4 > xs.length
      · simp [hgt]
      · simp [hgt]; exact decide_eq_true_iff
    rw [hnil_sl, hcond_base, ← carry_winners_nil_of_unseeded_iff_zigzag zz past i hcf]
    constructor
    · intro hnilR
      cases hw : winners (carryNineRule CarryNineParams.default) 0 xs past i with
      | nil => rfl
      | cons j restW =>
        have hl1 : (winners (carryNineRule CarryNineParams.default) 0 xs past i).length = 1 := by
          have hne : (carryNineRule CarryNineParams.default).ends 0 xs past i ≠ [] := by
            intro h; simp [winners, h] at hw
          simpa [winners] using carry_det 0 xs past i hne
        rw [hw] at hl1
        cases restW with
        | cons _ _ => simp at hl1
        | nil =>
          rw [walkRow_cons _ 0 xs hw] at hnilR
          cases hnilR
    · intro hnilW
      exact walkRow_nil_of_winners_nil _ _ _ _ _ hnilW
termination_by zz.toAltSeq.items.length - i

/-! ## 六、(e) 共识切点结构定理 -/

theorem carry_cap9_confirmed {P : Type u} [LinearOrder P]
    {xs : List (Seg P)} {k i s : Nat} {past : List Nat}
    (hs : firstSeedFrom xs i = some s)
    (hw9 : (Center.window? xs s (s + 9)).isSome = true) :
    (carryNineRule CarryNineParams.default).confirmed k xs past i (s + 9) = true := by
  have hno_early : ∀ t < s + 9, carryClass CarryNineParams.default xs past i t ≠ some 1 := by
    intro t ht h1
    have hpb_f := earlyTimingPullback_false_of_window9 (xs := xs) hw9 ht
    rw [carryClass_default_at_seed hs] at h1
    split at h1
    · cases h1
    · have hnot9 : ¬ (s + 9 ≤ t) := by omega
      simp only [hnot9, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hpb_f] at h1
      cases hw : Center.window? xs s t with
      | none => simp [hw] at h1
      | some z =>
        cases hlv : xs[t]? with
        | none => simp [hw, hlv] at h1
        | some lv =>
          simp only [hw, hlv] at h1
          split at h1 <;> cases h1
  have hcap : atCarryCap CarryNineParams.default xs i (s + 9) = true := by
    unfold atCarryCap
    have hsd : carrySeed? CarryNineParams.default xs (carryStart CarryNineParams.default i) = some s := by
      rw [carrySeed?_default, hs]
    rw [hsd]
    simp [hw9]
  have hany_f : (List.range (s + 9)).any
      (fun t => carryClass CarryNineParams.default xs past i t == some 1) = false := by
    rw [List.any_eq_false]
    intro x hx
    simp [hno_early x (List.mem_range.mp hx)]
  have htim : (CarryNineParams.default.timing == .coreBroken) = true := rfl
  change (carryScore CarryNineParams.default xs past i (s + 9) == some 2 ||
    (CarryNineParams.default.timing == .coreBroken && atCarryCap CarryNineParams.default xs i (s + 9) &&
      !(List.range (s + 9)).any (fun t => carryClass CarryNineParams.default xs past i t == some 1))) = true
  rw [htim, hcap, hany_f]
  simp

/-- (e) 核心结构定理 E1（`R` 独有单步必终局，`Zigzag` 上）：
对任意 `xs : Zigzag P` 与任意延长 `ys`（`xs.toAltSeq.items <+: ys`），
若在起点 `i` 处默认九段规则 `R` 切出 `j`，但 `noCapRule` 未在同一 `i` 处切出 `j`，
则 `j` 在 `R` 下已是终局（在任意延长 `ys` 上仍为唯一占优块尾 `[j]`，永不被改写）。 -/
theorem carry_only_step_stable_zigzag {P : Type} [LinearOrder P]
    {xs : Zigzag P} {ys : List (Seg P)} (hpre : xs.toAltSeq.items <+: ys)
    {k i j : Nat} {past : List Nat}
    (hR : winners (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i = [j])
    (hNC : winners noCapRule k xs.toAltSeq.items past i ≠ [j]) :
    winners (carryNineRule CarryNineParams.default) k ys past i = [j] := by
  have htri := winners_carry_nocap_trichotomy_zigzag xs k past i
  dsimp only at htri
  rcases htri with ⟨heq, _⟩ | ⟨s, jR, hs, hR', _, hdisj⟩ |
    ⟨s, jR, _, hs, hR', _, _, he10, _, rfl, _⟩ |
    ⟨s, jR, _, hs, hR', _, _, _, _, _, _, _, _, hsc2⟩
  · exact absurd (heq.symm.trans hR) hNC
  · rw [hR] at hR'; injection hR' with hj; subst hj
    rcases hdisj with ⟨_, _, rfl⟩ | ⟨he9, _, rfl⟩
    · exact leading_short3_stable_zigzag hpre hs hR
    · have hw9 := window?_of_le_extRun (j := s + 9) (firstSeedFrom_props hs).2.2.1 (by omega) (by omega)
      exact (winners_stable carryNine_default_interfaceLaws carry_det k hpre hR
        (carry_cap9_confirmed hs hw9)).1
  · rw [hR] at hR'; injection hR' with hj; subst hj
    have hw9 := window?_of_le_extRun (j := s + 9) (firstSeedFrom_props hs).2.2.1 (by omega) (by omega)
    exact (winners_stable carryNine_default_interfaceLaws carry_det k hpre hR
      (carry_cap9_confirmed hs hw9)).1
  · rw [hR] at hR'; injection hR' with hj; subst hj
    have hconf : (carryNineRule CarryNineParams.default).confirmed k xs.toAltSeq.items past i j = true := by
      simp [carryNineRule, hsc2]
    exact (winners_stable carryNine_default_interfaceLaws carry_det k hpre hR hconf).1

/-- (e) 首块推论 E1：`R` 独有的首块切点（不在 `noCapRule` 首块位置上）在任意延长下永不被改写。 -/
theorem carry_only_head_stable_zigzag {P : Type} [LinearOrder P]
    {xs : Zigzag P} {ys : List (Seg P)} (hpre : xs.toAltSeq.items <+: ys)
    {k i j : Nat} {past : List Nat}
    (hR : (walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i).head? = some j)
    (hNC : (walkRow noCapRule k xs.toAltSeq.items past i).head? ≠ some j) :
    (walkRow (carryNineRule CarryNineParams.default) k ys past i).head? = some j := by
  have hwR := (walkRow_head?_eq_some_iff _ k xs.toAltSeq.items past i j).mp hR
  have hwNC : winners noCapRule k xs.toAltSeq.items past i ≠ [j] := by
    intro h; exact hNC ((walkRow_head?_eq_some_iff _ k xs.toAltSeq.items past i j).mpr h)
  exact (walkRow_head?_eq_some_iff _ k ys past i j).mpr (carry_only_step_stable_zigzag hpre hwR hwNC)

/-- (e) 逆否结构定理 E2（被改写切点必为同起点共识切点）：
在 `Zigzag` 上，若默认九段规则 `R` 在起点 `i` 处的块尾 `j` 在某次延长中被改写，
则 `j` 必同时是 `noCapRule` 在同一 `i` 处的占优块尾，且首核延伸长度必落在 `4..8` 段。 -/
theorem carry_rewritten_step_is_consensus_zigzag {P : Type} [LinearOrder P]
    {xs : Zigzag P} {ys : List (Seg P)} (hpre : xs.toAltSeq.items <+: ys)
    {k i j : Nat} {past : List Nat}
    (hR : winners (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i = [j])
    (hrw : winners (carryNineRule CarryNineParams.default) k ys past i ≠ [j]) :
    winners noCapRule k xs.toAltSeq.items past i = [j] ∧
      ∃ s, firstSeedFrom xs.toAltSeq.items i = some s ∧
        4 ≤ extRun xs.toAltSeq.items s ∧ extRun xs.toAltSeq.items s ≤ 8 ∧
        s + extRun xs.toAltSeq.items s < xs.toAltSeq.items.length ∧
        j = s + extRun xs.toAltSeq.items s := by
  have hNC : winners noCapRule k xs.toAltSeq.items past i = [j] := by
    by_contra hne
    exact hrw (carry_only_step_stable_zigzag hpre hR hne)
  refine ⟨hNC, ?_⟩
  have htri := winners_carry_nocap_trichotomy_zigzag xs k past i
  dsimp only at htri
  rcases htri with ⟨_, hcase⟩ | ⟨_, _, _, _, hnil, _⟩ | ⟨_, _, _, _, hR', hNC', hlt, _⟩ | ⟨_, _, _, _, hR', hNC', hlt, _⟩
  · rcases hcase with hnil | ⟨s, j', hs, he4, he9, hbrk, rfl, hR'⟩
    · rw [hR] at hnil; cases hnil
    · rw [hR] at hR'; injection hR' with hj; subst hj
      by_cases heq9 : extRun xs.toAltSeq.items s = 9
      · exfalso
        have hw9 := window?_of_le_extRun (j := s + 9) (firstSeedFrom_props hs).2.2.1 (by omega) (by omega)
        have hst := (winners_stable carryNine_default_interfaceLaws carry_det k hpre
          (by simpa [heq9] using hR) (carry_cap9_confirmed hs hw9)).1
        exact hrw (by simpa [heq9] using hst)
      · exact ⟨s, hs, he4, by omega, hbrk, rfl⟩
  · rw [hNC] at hnil; cases hnil
  · rw [hR] at hR'; rw [hNC] at hNC'; injection hR' with h1; injection hNC' with h2; omega
  · rw [hR] at hR'; rw [hNC] at hNC'; injection hR' with h1; injection hNC' with h2; omega

/-- (e) 共识切点双规则同时终局的充分条件 E3（整行版）：
若切点 `c` 同时出现在 `R`（下标 `m`）与 `noCapRule`（下标 `m'`）的行里，
且满足「非末块（`m + 1 < rRow.length`）」或「延迟满 10 段（`c + 10 ≤ xs.length`）」，
则在任意延长 `ys` 上该切点对两条规则同时保持不变。 -/
theorem consensus_cut_terminal_sufficient_zigzag {P : Type} [LinearOrder P]
    {xs : Zigzag P} {ys : List (Seg P)} (hpre : xs.toAltSeq.items <+: ys)
    {k i m m' c : Nat} {past : List Nat}
    (hR : (walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i)[m]? = some c)
    (hNC : (walkRow noCapRule k xs.toAltSeq.items past i)[m']? = some c)
    (hcond : m + 1 < (walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i).length ∨
      c + 10 ≤ xs.toAltSeq.items.length) :
    (walkRow (carryNineRule CarryNineParams.default) k ys past i)[m]? = some c ∧
      (walkRow noCapRule k ys past i)[m']? = some c := by
  refine ⟨?_, walkRow_nocap_zero_rewrites k hpre past i m' c hNC⟩
  rcases hcond with hnonlast | h10
  · have hdl := walkRow_dropLast_prefix_zigzag (xs := xs) hpre k past i
    have hlt_dl : m < (walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i).dropLast.length := by
      simp; omega
    have h1 := getElem?_of_prefix hdl hlt_dl
    have h2 : (walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i).dropLast[m]? =
        (walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i)[m]? := by
      rw [List.dropLast_eq_take, List.getElem?_take_of_lt (by omega)]
    rw [h2, hR] at h1
    exact h1.symm
  · have hrow10 := confirm_delay_bound_ten_row (xs := xs) hpre k past i
    have hlt_m : m < (walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i).length :=
      (List.getElem?_eq_some_iff.mp hR).1
    have hi_le : i ≤ xs.toAltSeq.items.length := by
      cases hr0 : walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i with
      | nil => rw [hr0] at hlt_m; simp at hlt_m
      | cons a _ =>
        have hwR := (walkRow_head?_eq_some_iff _ k xs.toAltSeq.items past i a).mp (by rw [hr0]; rfl)
        obtain ⟨_, hm⟩ := winner_mem _ k xs.toAltSeq.items hwR
        obtain ⟨hia, halen, _⟩ := mem_ends _ k xs.toAltSeq.items hm
        omega
    have hgeom := walkRow_geometry carry_det k xs.toAltSeq.items CoarseDirPolicy.firstSegment (past := past) hi_le
    have hchain_r : (walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i).IsChain (· < ·) :=
      (List.isChain_cons.mp hgeom.1).2
    have hle_m : ∀ (l : List Nat) (idx t val : Nat),
        l.IsChain (· < ·) → l[idx]? = some val → t ≤ idx →
        ∃ u, l[t]? = some u ∧ u ≤ val := by
      intro l
      induction l with
      | nil => intro _ _ _ _ h _; simp at h
      | cons x rest ih =>
        intro idx t val hch hidx hle
        cases idx with
        | zero =>
          have ht0 : t = 0 := by omega
          subst ht0
          simp at hidx; subst hidx
          exact ⟨x, rfl, le_rfl⟩
        | succ idx' =>
          cases t with
          | zero =>
            cases rest with
            | nil => simp at hidx
            | cons y rest' =>
              have hch' := List.isChain_cons_cons.mp hch
              obtain ⟨u, hu, hule⟩ := ih idx' 0 val hch'.2 (by simpa using hidx) (by omega)
              simp at hu; subst hu
              exact ⟨x, rfl, by omega⟩
          | succ t' =>
            cases rest with
            | nil => simp at hidx
            | cons y rest' =>
              have hch' := List.isChain_cons_cons.mp hch
              obtain ⟨u, hu, hule⟩ := ih idx' t' val hch'.2 (by simpa using hidx) (by omega)
              exact ⟨u, by simpa using hu, hule⟩
    have htake_le : ∀ (l : List Nat) (p : Nat → Bool) (k0 : Nat),
        k0 < l.length → (∀ t ≤ k0, ∃ u, l[t]? = some u ∧ p u = true) →
        k0 < (l.takeWhile p).length := by
      intro l
      induction l with
      | nil => intro _ _ hk _; simp at hk
      | cons x rest ih =>
        intro p k0 hk hp
        obtain ⟨u0, hu0, hp0⟩ := hp 0 (by omega)
        simp at hu0; subst hu0
        simp only [List.takeWhile_cons, hp0, ↓reduceIte, List.length_cons]
        cases k0 with
        | zero => omega
        | succ k0' =>
          have := ih p k0' (by simpa using hk) (fun t ht => by
            obtain ⟨u, hu, hpu⟩ := hp (t + 1) (by omega)
            exact ⟨u, by simpa using hu, hpu⟩)
          omega
    have hm_tw : m < ((walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i).takeWhile
        (fun x => decide (x + 10 ≤ xs.toAltSeq.items.length))).length := by
      apply htake_le _ _ m hlt_m
      intro t ht
      obtain ⟨u, hu, hule⟩ := hle_m _ m t c hchain_r hR ht
      exact ⟨u, hu, decide_eq_true (by omega)⟩
    have htw_pre : (walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i).takeWhile
        (fun x => decide (x + 10 ≤ xs.toAltSeq.items.length)) <+:
        walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i :=
      List.takeWhile_prefix _
    have h1 := getElem?_of_prefix hrow10 hm_tw
    have h2 := getElem?_of_prefix htw_pre hm_tw
    rw [h2, hR] at h1
    exact h1.symm

end

end ChanLab.Tower
