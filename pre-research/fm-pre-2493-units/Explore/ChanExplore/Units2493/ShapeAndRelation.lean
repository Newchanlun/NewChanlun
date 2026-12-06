import Chan.Defs.Alt.Zigzag
import ChanExplore.Units2493.Interface
import ChanExplore.Units2493.Design1
import ChanExplore.Units2493.Design2

/-!
# 票 #2493 第 3 项：B.2 上层形状定理与反例、B.3 与主干规则的关系

本模块证明：
1. **B.2 一般形状定律**：
   - `coarsenUnit_alternating_iff_nonfinalOdd`：底层方向交替时，粗化后的上层段列交替当且仅当所有非末单元为奇数长；
   - `atomic_unit_notReversed`：任意单段单元恒不逆向；
   - `seeded3_alt_notReversed`：交替序列上任意三段成核单元恒不逆向；
   - `no_two_consecutive_nonseed_on_zigzag`：在任意交替共端折线 `Zigzag` 上，不存在连续两个不成核起点
     （从而任何 `Zigzag` 上的前导不成核段至多 1 段）。
2. **B.2 各规则上层形状**：
   - 设计一同级别 `d1SameLevelRule 0`：对任意 `AltSeq` 第 0 层上层恒交替、恒无逆向单元（第 1 层起 `d1SameLevelRule 0` 停层）；
     6 段 `Zigzag` 反例 `notJoined6` 证伪恒共端；
   - 设计二同级别 `d2SameLevelRule 0`：在 `Zigzag` 第 0 层上因前导至多 1 段故恒交替、恒无逆向单元；
     在一般 `AltSeq`（5 段 `lead2RevAlt5`）上出现 2 段合并连接，同时证伪恒交替与无逆向单元；
     6 段 `Zigzag` 反例 `notJoined6` 证伪恒共端；
   - 设计一/设计二九段规则与无上限规则：分别给出 5 段/6 段 `Zigzag` 反例证伪恒交替、恒共端与无逆向单元。
3. **B.3 与主干规则的关系（连接单元并回相邻块）**：
   - 正面定理：无 `.conn` 时设计一/设计二同级别与主干 `sameLevelRule 0` 切点恒等；
     把 `.conn` 右并回后继 `.center`（`mergeConnRight`）时，设计二同级别规则在任意输入上
     精确还原 #2487 候选 E-B（`sameLevelAbsorbLeadRule`）；
   - 分歧见证：在 `1,0,3,2,3`、`k6Pure9`、`dExpOnly7`、`exp10Strict` 上给出内核核验，
     证明无论左并还是右并，两种设计的同级别、九段、无上限规则一般都不能还原主干切点。
-/

namespace ChanExplore.Units2493.ShapeAndRelation

open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws
open ChanExplore.Units2493 ChanExplore.Units2493.Design1 ChanExplore.Units2493.Design2

universe u

/-! ## 一、上层形状谓词与一般定律 -/

section ShapePredicates

variable {P : Type u} [LinearOrder P]

/-- 方向严格交替。 -/
def Alternating (ys : List (Seg P)) : Prop :=
  ys.IsChain (fun a b => a.dir ≠ b.dir)

/-- 相邻段共端折线条件。 -/
def Joined (ys : List (Seg P)) : Prop :=
  ∀ p ∈ ys.zip ys.tail, p.1.zigEnd = p.2.zigStart

/-- 单元 `[i, j)` 不逆向：首段方向与首末真实端点净方向不相反。 -/
def UnitNotReversed (xs : List (Seg P)) (i j : Nat) : Prop :=
  match xs[i]?, xs[j - 1]? with
  | some a, some b =>
    match a.dir with
    | .up => a.zigStart ≤ b.zigEnd
    | .down => b.zigEnd ≤ a.zigStart
  | _, _ => True

/-- 单元边列全部不逆向。 -/
def AllUnitsNotReversed (xs : List (Seg P)) (es : List UnitEdge) : Prop :=
  ∀ e ∈ es, UnitNotReversed xs e.start e.stop

/-- 所有非末单元均为奇数长。 -/
def NonfinalOdd (es : List UnitEdge) : Prop :=
  ∀ n, n + 1 < es.length →
    match es[n]? with
    | some e => (e.stop - e.start) % 2 = 1
    | none => True

/-- 所有单元均为奇数长。 -/
def AllOdd (es : List UnitEdge) : Prop :=
  ∀ e ∈ es, (e.stop - e.start) % 2 = 1

/-- 单元边列连续且合法：`start < stop ≤ xs.length` 且前尾等于后首。 -/
def ContiguousEdges (xs : List (Seg P)) (es : List UnitEdge) : Prop :=
  (∀ e ∈ es, e.start < e.stop ∧ e.stop ≤ xs.length) ∧
  es.IsChain (fun a b => a.stop = b.start)

/-- 布尔检验器（用于内核求值与反例核验）。 -/
def alternatingBool (ys : List (Seg P)) : Bool :=
  (ys.zip ys.tail).all fun p => decide (p.1.dir ≠ p.2.dir)

def joinedBool (ys : List (Seg P)) : Bool :=
  (ys.zip ys.tail).all fun p => decide (p.1.zigEnd = p.2.zigStart)

def unitNotReversedBool (xs : List (Seg P)) (i j : Nat) : Bool :=
  match xs[i]?, xs[j - 1]? with
  | some a, some b =>
    match a.dir with
    | .up => decide (a.zigStart ≤ b.zigEnd)
    | .down => decide (b.zigEnd ≤ a.zigStart)
  | _, _ => true

def allUnitsNotReversedBool (xs : List (Seg P)) (es : List UnitEdge) : Bool :=
  es.all fun e => unitNotReversedBool xs e.start e.stop

theorem alternatingBool_eq_true_iff {ys : List (Seg P)} :
    alternatingBool ys = true ↔ Alternating ys := by
  induction ys with
  | nil => simp [alternatingBool, Alternating]
  | cons a tl ih =>
    cases tl with
    | nil => simp [alternatingBool, Alternating]
    | cons b rest =>
      simp only [alternatingBool, List.tail_cons, List.zip_cons_cons, List.all_cons,
        Bool.and_eq_true_iff, decide_eq_true_eq, Alternating, List.isChain_cons_cons]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, ih.mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, ih.mpr h2⟩⟩

theorem joinedBool_eq_true_iff {ys : List (Seg P)} :
    joinedBool ys = true ↔ Joined ys := by
  unfold joinedBool Joined
  simp [List.all_eq_true]

theorem allUnitsNotReversedBool_eq_true_iff {xs : List (Seg P)} {es : List UnitEdge} :
    allUnitsNotReversedBool xs es = true ↔ AllUnitsNotReversed xs es := by
  unfold allUnitsNotReversedBool AllUnitsNotReversed
  simp only [List.all_eq_true]
  constructor
  · intro h e he
    have hb := h e he
    unfold unitNotReversedBool at hb
    unfold UnitNotReversed
    cases ha : xs[e.start]? with
    | none => trivial
    | some a =>
      cases hbb : xs[e.stop - 1]? with
      | none => trivial
      | some b =>
        rw [ha, hbb] at hb
        cases hd : a.dir <;> simp [hd] at hb ⊢ <;> exact hb
  · intro h e he
    have hp := h e he
    unfold UnitNotReversed at hp
    unfold unitNotReversedBool
    cases ha : xs[e.start]? with
    | none => rfl
    | some a =>
      cases hbb : xs[e.stop - 1]? with
      | none => rfl
      | some b =>
        rw [ha, hbb] at hp
        cases hd : a.dir <;> simp [hd] at hp ⊢ <;> exact hp

/-- 在交替段列中，第 `i` 段方向仅由下标奇偶与首段方向决定。 -/
theorem alternating_dir_at {xs : List (Seg P)} (halt : Alternating xs)
    {i : Nat} (hi : i < xs.length) (h0 : 0 < xs.length) :
    xs[i].dir = if i % 2 = 0 then xs[0].dir else xs[0].dir.flip := by
  induction i with
  | zero => simp
  | succ n ih =>
    have hn : n < xs.length := by omega
    have hprev := ih hn
    have hne : xs[n].dir ≠ xs[n + 1].dir := by
      have hch := List.isChain_iff_getElem.mp halt n (by omega)
      exact hch
    by_cases hp : n % 2 = 0
    · have hp1 : (n + 1) % 2 ≠ 0 := by omega
      simp only [hp, ↓reduceIte] at hprev
      simp only [hp1, ↓reduceIte]
      cases h0d : xs[0].dir <;> cases hnd : xs[n + 1].dir <;> simp_all [Dir.flip]
    · have hp1 : (n + 1) % 2 = 0 := by omega
      simp only [hp, ↓reduceIte] at hprev
      simp only [hp1, ↓reduceIte]
      cases h0d : xs[0].dir <;> cases hnd : xs[n + 1].dir <;> simp_all [Dir.flip]

/-- 粗化段的方向等于首段方向。 -/
theorem coarsenUnit_dir {xs : List (Seg P)} {i j : Nat} {kd : UnitKind} {u : Seg P}
    (hc : coarsenUnit xs i j kd .firstSegment = some u) :
    ∃ (hi : i < xs.length), u.dir = (xs[i]'hi).dir := by
  unfold coarsenUnit BlockRule.coarsen at hc
  split at hc
  · rename_i hbd
    have hi : i < xs.length := by omega
    cases hex : xs.extract i j with
    | nil => simp [hex] at hc
    | cons a tail =>
      simp only [hex, Option.some.injEq] at hc
      have h0 : (xs.extract i j)[0]? = some a := by simp [hex]
      have h0' : (xs.extract i j)[0]? = some (xs[i]'hi) := by
        simp [List.extract, show 0 < j - i by omega, List.getElem?_eq_getElem hi]
      have ha : a = xs[i]'hi := Option.some.inj (h0.symm.trans h0')
      subst hc; subst ha
      exact ⟨hi, rfl⟩
  · contradiction

/-- 粗化单条单元边列为上层段列。 -/
def coarsenEdges (xs : List (Seg P)) (es : List UnitEdge) : Option (List (Seg P)) :=
  es.mapM fun e => coarsenUnit xs e.start e.stop e.kind .firstSegment

/-- 一般奇偶律：底层方向交替时，连续单元边列粗化后的上层段列方向交替当且仅当所有非末单元为奇数长。 -/
theorem coarsenUnit_alternating_iff_nonfinalOdd {xs : List (Seg P)} {es : List UnitEdge}
    {up : List (Seg P)} (halt : Alternating xs) (hcont : ContiguousEdges xs es)
    (hco : coarsenEdges xs es = some up) :
    Alternating up ↔ NonfinalOdd es := by
  have hlen : up.length = es.length := by
    unfold coarsenEdges at hco
    clear hcont halt
    induction es generalizing up with
    | nil => simp at hco; subst hco; rfl
    | cons e tl ih =>
      simp only [List.mapM_cons, bind, Option.bind] at hco
      cases hc : coarsenUnit xs e.start e.stop e.kind .firstSegment with
      | none => simp [hc] at hco
      | some u =>
        simp only [hc] at hco
        cases hm : tl.mapM (fun e => coarsenUnit xs e.start e.stop e.kind .firstSegment) with
        | none => simp [hm] at hco
        | some rest =>
          simp only [hm, pure, Option.some.injEq] at hco
          subst hco
          simp [ih hm]
  have hget : ∀ (n : Nat) (hn : n < es.length),
      coarsenUnit xs (es[n]'hn).start (es[n]'hn).stop (es[n]'hn).kind .firstSegment =
        some (up[n]'(hlen.symm ▸ hn)) := by
    intro n hn
    unfold coarsenEdges at hco
    clear hcont halt
    induction es generalizing up n with
    | nil => simp at hn
    | cons e tl ih =>
      simp only [List.mapM_cons, bind, Option.bind] at hco
      cases hc : coarsenUnit xs e.start e.stop e.kind .firstSegment with
      | none => simp [hc] at hco
      | some u =>
        simp only [hc] at hco
        cases hm : tl.mapM (fun e => coarsenUnit xs e.start e.stop e.kind .firstSegment) with
        | none => simp [hm] at hco
        | some rest =>
          simp only [hm, pure, Option.some.injEq] at hco
          subst hco
          cases n with
          | zero => simpa using hc
          | succ m =>
            have hlen' : rest.length = tl.length := by simp at hlen; exact hlen
            exact ih hm hlen' m (by simp at hn; omega)
  constructor
  · intro haltU n hn1
    have hn : n < es.length := by omega
    have hgetn : es[n]? = some (es[n]'hn) := List.getElem?_eq_getElem hn
    rw [hgetn]
    have hdir1 := coarsenUnit_dir (hget n hn)
    have hdir2 := coarsenUnit_dir (hget (n + 1) hn1)
    have hne : (up[n]'(by omega)).dir ≠ (up[n + 1]'(by omega)).dir :=
      List.isChain_iff_getElem.mp haltU n (by omega)
    rw [hdir1.2, hdir2.2] at hne
    have h0 : 0 < xs.length := by have := hdir1.1; omega
    have hd1 := alternating_dir_at halt hdir1.1 h0
    have hd2 := alternating_dir_at halt hdir2.1 h0
    rw [hd1, hd2] at hne
    have hseq : (es[n]'hn).stop = (es[n + 1]'hn1).start :=
      List.isChain_iff_getElem.mp hcont.2 n hn1
    have hlt : (es[n]'hn).start < (es[n]'hn).stop :=
      (hcont.1 (es[n]'hn) (List.getElem_mem hn)).1
    rw [← hseq] at hne
    by_cases hp1 : (es[n]'hn).start % 2 = 0 <;> by_cases hp2 : (es[n]'hn).stop % 2 = 0
    · simp [hp1, hp2] at hne
    · omega
    · omega
    · simp [hp1, hp2] at hne
  · intro hodd
    apply List.isChain_iff_getElem.mpr
    intro n hn1
    have hn : n < es.length := by omega
    have hn1' : n + 1 < es.length := by omega
    have hdir1 := coarsenUnit_dir (hget n hn)
    have hdir2 := coarsenUnit_dir (hget (n + 1) hn1')
    rw [hdir1.2, hdir2.2]
    have h0 : 0 < xs.length := by have := hdir1.1; omega
    have hd1 := alternating_dir_at halt hdir1.1 h0
    have hd2 := alternating_dir_at halt hdir2.1 h0
    rw [hd1, hd2]
    have hseq : (es[n]'hn).stop = (es[n + 1]'hn1').start :=
      List.isChain_iff_getElem.mp hcont.2 n hn1'
    have hlt : (es[n]'hn).start < (es[n]'hn).stop :=
      (hcont.1 (es[n]'hn) (List.getElem_mem hn)).1
    have hpar := hodd n hn1'
    rw [List.getElem?_eq_getElem hn] at hpar
    dsimp only at hpar
    rw [← hseq]
    by_cases hp1 : (es[n]'hn).start % 2 = 0
    · have hp2 : (es[n]'hn).stop % 2 ≠ 0 := by omega
      simp only [hp1, hp2, ↓reduceIte]
      cases xs[0].dir <;> decide
    · have hp2 : (es[n]'hn).stop % 2 = 0 := by omega
      simp only [hp1, hp2, ↓reduceIte]
      cases xs[0].dir <;> decide

/-- 单段单元恒不逆向。 -/
theorem atomic_unit_notReversed (xs : List (Seg P)) (i : Nat) :
    UnitNotReversed xs i (i + 1) := by
  unfold UnitNotReversed
  simp only [Nat.add_sub_cancel]
  cases ha : xs[i]? with
  | none => trivial
  | some a =>
    cases hd : a.dir <;> simp [Seg.zigStart, Seg.zigEnd, hd, a.range.ordered]

/-- 交替序列上任意 3 段成核单元恒不逆向。 -/
theorem seeded3_alt_notReversed {xs : List (Seg P)} (halt : Alternating xs) {i : Nat}
    (hseed : CanSeedCenter xs i = true) :
    UnitNotReversed xs i (i + 3) := by
  have hw : (Center.window? xs i (i + 3)).isSome = true := by
    rwa [← canSeedCenter_eq_window3_isSome]
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hw
  have hle : i + 3 ≤ xs.length := (win_fields hz).2.2
  have h0 : xs[i]? = some (xs[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
  have h1 : xs[i + 1]? = some (xs[i + 1]'(by omega)) := List.getElem?_eq_getElem (by omega)
  have h2 : xs[i + 2]? = some (xs[i + 2]'(by omega)) := List.getElem?_eq_getElem (by omega)
  unfold CanSeedCenter at hseed
  rw [h0, h1, h2] at hseed
  have hsb : (seedBounds (xs[i]'(by omega)) (xs[i + 1]'(by omega)) (xs[i + 2]'(by omega))).1 ≤
      (seedBounds (xs[i]'(by omega)) (xs[i + 1]'(by omega)) (xs[i + 2]'(by omega))).2 :=
    of_decide_eq_true hseed
  have hdir0 := alternating_dir_at halt (show i < xs.length by omega) (by omega)
  have hdir2 := alternating_dir_at halt (show i + 2 < xs.length by omega) (by omega)
  have hsame : (xs[i]'(by omega)).dir = (xs[i + 2]'(by omega)).dir := by
    rw [hdir0, hdir2]
    have hmod : (i + 2) % 2 = i % 2 := by omega
    rw [hmod]
  unfold UnitNotReversed
  have hsub : i + 3 - 1 = i + 2 := by omega
  rw [hsub, h0, h2]
  unfold seedBounds at hsb
  cases hd : (xs[i]'(by omega)).dir with
  | up =>
    have hd2 : (xs[i + 2]'(by omega)).dir = .up := hsame.symm.trans hd
    simp only [Seg.zigStart, Seg.zigEnd, hd, hd2]
    exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans hsb (min_le_right _ _))
  | down =>
    have hd2 : (xs[i + 2]'(by omega)).dir = .down := hsame.symm.trans hd
    simp only [Seg.zigStart, Seg.zigEnd, hd, hd2]
    exact le_trans (le_max_right _ _) (le_trans hsb (le_trans (min_le_left _ _) (min_le_left _ _)))

/-- 折线无双不成核定理：在任意交替共端折线 `Zigzag` 上，不可能连续两个起点 `i` 与 `i + 1` 都不成核。 -/
theorem no_two_consecutive_nonseed_on_zigzag {xs : List (Seg P)}
    (halt : Alternating xs) (hjoin : Joined xs) {i : Nat} (hle : i + 4 ≤ xs.length) :
    CanSeedCenter xs i = true ∨ CanSeedCenter xs (i + 1) = true := by
  by_contra hboth
  push Not at hboth
  have h0f : CanSeedCenter xs i = false := Bool.eq_false_iff.mpr hboth.1
  have h1f : CanSeedCenter xs (i + 1) = false := Bool.eq_false_iff.mpr hboth.2
  let s0 := xs[i]'(by omega)
  let s1 := xs[i + 1]'(by omega)
  let s2 := xs[i + 2]'(by omega)
  let s3 := xs[i + 3]'(by omega)
  have hg0 : xs[i]? = some s0 := List.getElem?_eq_getElem (by omega)
  have hg1 : xs[i + 1]? = some s1 := List.getElem?_eq_getElem (by omega)
  have hg2 : xs[i + 2]? = some s2 := List.getElem?_eq_getElem (by omega)
  have hg3 : xs[i + 3]? = some s3 := List.getElem?_eq_getElem (by omega)
  have hlt0 : (seedBounds s0 s1 s2).2 < (seedBounds s0 s1 s2).1 := by
    unfold CanSeedCenter at h0f
    rw [hg0, hg1, hg2] at h0f
    exact lt_of_not_ge (of_decide_eq_false h0f)
  have hlt1 : (seedBounds s1 s2 s3).2 < (seedBounds s1 s2 s3).1 := by
    unfold CanSeedCenter at h1f
    rw [hg1, hg2, hg3] at h1f
    exact lt_of_not_ge (of_decide_eq_false h1f)
  have hne01 : s0.dir ≠ s1.dir := List.isChain_iff_getElem.mp halt i (by omega)
  have hne12 : s1.dir ≠ s2.dir := List.isChain_iff_getElem.mp halt (i + 1) (by omega)
  have hne23 : s2.dir ≠ s3.dir := List.isChain_iff_getElem.mp halt (i + 2) (by omega)
  have mem_zip : ∀ (k : Nat) (hk : k + 1 < xs.length),
      (xs[k]'(by omega), xs[k + 1]'hk) ∈ xs.zip xs.tail := by
    intro k hk
    have htk : k < (xs.zip xs.tail).length := by simp; omega
    have hge : (xs.zip xs.tail)[k]'htk = (xs[k]'(by omega), xs[k + 1]'hk) := by
      simp [List.getElem_zip, List.getElem_tail]
    rw [← hge]
    exact List.getElem_mem htk
  have hj01 : s0.zigEnd = s1.zigStart := hjoin _ (mem_zip i (by omega))
  have hj12 : s1.zigEnd = s2.zigStart := hjoin _ (mem_zip (i + 1) (by omega))
  have hj23 : s2.zigEnd = s3.zigStart := hjoin _ (mem_zip (i + 2) (by omega))
  have ho0 := s0.range.ordered
  have ho1 := s1.range.ordered
  have ho2 := s2.range.ordered
  have ho3 := s3.range.ordered
  cases hd0 : s0.dir with
  | up =>
    have hd1 : s1.dir = .down := by cases h : s1.dir <;> simp_all
    have hd2 : s2.dir = .up := by cases h : s2.dir <;> simp_all
    have hd3 : s3.dir = .down := by cases h : s3.dir <;> simp_all
    simp only [Seg.zigStart, Seg.zigEnd, hd0, hd1, hd2, hd3] at hj01 hj12 hj23
    -- s0.hi = s1.hi, s1.lo = s2.lo, s2.hi = s3.hi
    unfold seedBounds at hlt0 hlt1
    have hle_a : max s0.range.lo s1.range.lo ≤ s0.range.hi := max_le ho0 (hj01 ▸ ho1)
    have hle_b : s2.range.lo ≤ s0.range.hi := hj12 ▸ hj01 ▸ ho1
    have h1 : max (max s0.range.lo s1.range.lo) s2.range.lo ≤ min s0.range.hi s1.range.hi :=
      le_min (max_le hle_a hle_b) (hj01 ▸ max_le hle_a hle_b)
    have h2 : s2.range.hi < max (max s0.range.lo s1.range.lo) s2.range.lo := by
      have : min (min s0.range.hi s1.range.hi) s2.range.hi < max (max s0.range.lo s1.range.lo) s2.range.lo := hlt0
      by_contra hge
      have hge' := le_of_not_gt hge
      exact not_lt_of_ge (le_min h1 hge') this
    have hs2hi_lt_s0lo : s2.range.hi < s0.range.lo := by
      have hnot1 : ¬ (s2.range.hi < s1.range.lo) := not_lt_of_ge (hj12 ▸ ho2)
      have hnot2 : ¬ (s2.range.hi < s2.range.lo) := not_lt_of_ge ho2
      rcases lt_max_iff.mp h2 with h12 | h3'
      · rcases lt_max_iff.mp h12 with h0' | h1'
        · exact h0'
        · exact False.elim (hnot1 h1')
      · exact False.elim (hnot2 h3')
    have hle_c : max s1.range.lo s2.range.lo ≤ s1.range.hi := max_le ho1 (hj12 ▸ ho1)
    have hle_d : max s1.range.lo s2.range.lo ≤ s2.range.hi := max_le (hj12 ▸ ho2) ho2
    have hle_e : s3.range.lo ≤ s2.range.hi := hj23 ▸ ho3
    have h3 : max (max s1.range.lo s2.range.lo) s3.range.lo ≤ min s2.range.hi s3.range.hi :=
      le_min (max_le hle_d hle_e) (hj23 ▸ max_le hle_d hle_e)
    have h4 : s1.range.hi < max (max s1.range.lo s2.range.lo) s3.range.lo := by
      have : min (min s1.range.hi s2.range.hi) s3.range.hi < max (max s1.range.lo s2.range.lo) s3.range.lo := hlt1
      by_contra hge
      have hge' := le_of_not_gt hge
      have hmin : min (min s1.range.hi s2.range.hi) s3.range.hi = min s1.range.hi (min s2.range.hi s3.range.hi) :=
        min_assoc _ _ _
      rw [hmin] at this
      exact not_lt_of_ge (le_min hge' h3) this
    have hs1hi_lt_s3lo : s1.range.hi < s3.range.lo := by
      have hnot1 : ¬ (s1.range.hi < s1.range.lo) := not_lt_of_ge ho1
      have hnot2 : ¬ (s1.range.hi < s2.range.lo) := not_lt_of_ge (hj12 ▸ ho1)
      rcases lt_max_iff.mp h4 with h12 | h3'
      · rcases lt_max_iff.mp h12 with h1' | h2'
        · exact False.elim (hnot1 h1')
        · exact False.elim (hnot2 h2')
      · exact h3'
    have hcontra : s1.range.hi < s1.range.hi :=
      lt_of_lt_of_le (lt_of_le_of_lt (le_trans (le_of_lt hs1hi_lt_s3lo) (hj23 ▸ ho3)) hs2hi_lt_s0lo) (hj01 ▸ ho0)
    exact lt_irrefl _ hcontra
  | down =>
    have hd1 : s1.dir = .up := by cases h : s1.dir <;> simp_all
    have hd2 : s2.dir = .down := by cases h : s2.dir <;> simp_all
    have hd3 : s3.dir = .up := by cases h : s3.dir <;> simp_all
    simp only [Seg.zigStart, Seg.zigEnd, hd0, hd1, hd2, hd3] at hj01 hj12 hj23
    -- s0.lo = s1.lo, s1.hi = s2.hi, s2.lo = s3.lo
    unfold seedBounds at hlt0 hlt1
    have hle_a : max s0.range.lo s1.range.lo ≤ s0.range.hi := max_le ho0 (hj01 ▸ ho0)
    have hle_b : max s0.range.lo s1.range.lo ≤ s1.range.hi := max_le (hj01 ▸ ho1) ho1
    have hle_c : s2.range.lo ≤ s1.range.hi := hj12 ▸ ho2
    have h1 : max (max s0.range.lo s1.range.lo) s2.range.lo ≤ min s1.range.hi s2.range.hi :=
      le_min (max_le hle_b hle_c) (hj12 ▸ max_le hle_b hle_c)
    have h2 : s0.range.hi < max (max s0.range.lo s1.range.lo) s2.range.lo := by
      have : min (min s0.range.hi s1.range.hi) s2.range.hi < max (max s0.range.lo s1.range.lo) s2.range.lo := hlt0
      rw [min_assoc] at this
      by_contra hge
      exact not_lt_of_ge (le_min (le_of_not_gt hge) h1) this
    have hs0hi_lt_s2lo : s0.range.hi < s2.range.lo := by
      have hnot0 : ¬ (s0.range.hi < s0.range.lo) := not_lt_of_ge ho0
      have hnot1 : ¬ (s0.range.hi < s1.range.lo) := not_lt_of_ge (hj01 ▸ ho0)
      rcases lt_max_iff.mp h2 with h12 | h2'
      · rcases lt_max_iff.mp h12 with h0' | h1'
        · exact False.elim (hnot0 h0')
        · exact False.elim (hnot1 h1')
      · exact h2'
    have hle_d : max s1.range.lo s2.range.lo ≤ s1.range.hi := max_le ho1 (hj12 ▸ ho2)
    have hle_e : s3.range.lo ≤ s1.range.hi := hj23 ▸ hj12 ▸ ho2
    have h3 : max (max s1.range.lo s2.range.lo) s3.range.lo ≤ min s1.range.hi s2.range.hi :=
      le_min (max_le hle_d hle_e) (hj12 ▸ max_le hle_d hle_e)
    have h4 : s3.range.hi < max (max s1.range.lo s2.range.lo) s3.range.lo := by
      have : min (min s1.range.hi s2.range.hi) s3.range.hi < max (max s1.range.lo s2.range.lo) s3.range.lo := hlt1
      by_contra hge
      exact not_lt_of_ge (le_min h3 (le_of_not_gt hge)) this
    have hs3hi_lt_s1lo : s3.range.hi < s1.range.lo := by
      have hnot2 : ¬ (s3.range.hi < s2.range.lo) := not_lt_of_ge (hj23 ▸ ho3)
      have hnot3 : ¬ (s3.range.hi < s3.range.lo) := not_lt_of_ge ho3
      rcases lt_max_iff.mp h4 with h12 | h3'
      · rcases lt_max_iff.mp h12 with h1' | h2'
        · exact h1'
        · exact False.elim (hnot2 h2')
      · exact False.elim (hnot3 h3')
    have hcontra : s1.range.lo < s1.range.lo :=
      lt_of_le_of_lt (le_trans (hj01 ▸ ho0) (le_trans (le_of_lt hs0hi_lt_s2lo) (hj23 ▸ ho3))) hs3hi_lt_s1lo
    exact lt_irrefl _ hcontra

end ShapePredicates

/-! ## 二、设计一与设计二同级别规则的正向形状定理 -/

section SameLevelPositiveShape

variable {P : Type u} [LinearOrder P]

/-- 任意行走 `WalkUnit` 产出的边列均满足连续边界 `ContiguousEdges`。 -/
theorem contiguous_of_walkUnit (r : UnitRule.{u}) (k : Nat) (xs : List (Seg P))
    {p : List UnitEdge} {i : Nat} {es : List UnitEdge}
    (w : WalkUnit r k xs p i es) :
    ContiguousEdges xs es := by
  induction w with
  | stop => exact ⟨by simp, .nil⟩
  | @step p i j kd rest hwin htail ih =>
    obtain ⟨sc, hm⟩ := winner_mem_unit r hwin
    obtain ⟨hij, hjle, _⟩ := mem_ends_unit r hm
    refine ⟨?_, ?_⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | hmem
      · exact ⟨hij, hjle⟩
      · exact ih.1 e hmem
    · cases htail with
      | stop => exact .singleton _
      | step _ _ => exact .cons_cons rfl ih.2

/-- 设计一同级别规则（目标深度 0）任意行走的每条边长度恰为 1 或 3，且满足不逆向。 -/
theorem d1SameLevel0_walk_odd_and_noRev (sub : UnitRule.{u}) {xs : List (Seg P)}
    (halt : Alternating xs) {p : List UnitEdge} {i : Nat} {es : List UnitEdge}
    (w : WalkUnit (d1SameLevelRule 0 sub) 0 xs p i es) :
    AllOdd es ∧ AllUnitsNotReversed xs es := by
  induction w with
  | stop => exact ⟨by simp [AllOdd], by simp [AllUnitsNotReversed]⟩
  | @step p i j kd rest hwin _ ih =>
    obtain ⟨sc, hm⟩ := winner_mem_unit _ hwin
    obtain ⟨_, _, hr⟩ := mem_ends_unit _ hm
    simp only [d1SameLevelRule, Nat.not_lt_zero, beq_self_eq_true, ↓reduceIte] at hr
    cases hst : d1SameLevelStep xs i with
    | none => simp [hst] at hr
    | some q =>
      rcases q with ⟨jt, kt⟩
      simp only [hst] at hr
      split at hr
      · rename_i heq
        obtain ⟨rfl, rfl⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using heq
        unfold d1SameLevelStep at hst
        split at hst
        · split at hst
          · rename_i hcs
            simp at hst; obtain ⟨rfl, rfl⟩ := hst
            refine ⟨?_, ?_⟩
            · intro e he
              rcases List.mem_cons.mp he with rfl | hm'
              · dsimp; omega
              · exact ih.1 e hm'
            · intro e he
              rcases List.mem_cons.mp he with rfl | hm'
              · exact seeded3_alt_notReversed halt hcs
              · exact ih.2 e hm'
          · simp at hst; obtain ⟨rfl, rfl⟩ := hst
            refine ⟨?_, ?_⟩
            · intro e he
              rcases List.mem_cons.mp he with rfl | hm'
              · dsimp; omega
              · exact ih.1 e hm'
            · intro e he
              rcases List.mem_cons.mp he with rfl | hm'
              · exact atomic_unit_notReversed xs i
              · exact ih.2 e hm'
        · contradiction
      · contradiction

/-- B.2 正向定理（设计一同级别）：在任意方向交替段列上，设计一同级别第 0 层粗化后恒方向交替且全无逆向单元。 -/
theorem d1SameLevel0_upper_alt_and_noRev (sub : UnitRule.{u}) {xs : List (Seg P)}
    (halt : Alternating xs) {es : List UnitEdge} {up : List (Seg P)}
    (w : WalkUnit (d1SameLevelRule 0 sub) 0 xs [] 0 es)
    (hco : coarsenEdges xs es = some up) :
    Alternating up ∧ AllUnitsNotReversed xs es := by
  obtain ⟨hodd, hnr⟩ := d1SameLevel0_walk_odd_and_noRev sub halt w
  have hcont := contiguous_of_walkUnit _ 0 xs w
  have hnf : NonfinalOdd es := by
    intro n hn1
    have hn : n < es.length := by omega
    rw [List.getElem?_eq_getElem hn]
    exact hodd (es[n]'hn) (List.getElem_mem hn)
  exact ⟨(coarsenUnit_alternating_iff_nonfinalOdd halt hcont hco).mpr hnf, hnr⟩

/-- B.2 正向定理（设计二同级别在 `Zigzag` 上）：在任意交替共端折线上，设计二同级别第 0 层每条边长均为 1 或 3，
因而粗化后恒方向交替且全无逆向单元。 -/
theorem d2SameLevel0_zigzag_odd_alt_noRev (sub : UnitRule.{u}) {xs : List (Seg P)}
    (halt : Alternating xs) (hjoin : Joined xs) {es : List UnitEdge} {up : List (Seg P)}
    (w : WalkUnit (d2SameLevelRule 0 sub) 0 xs [] 0 es)
    (hco : coarsenEdges xs es = some up) :
    AllOdd es ∧ Alternating up ∧ AllUnitsNotReversed xs es := by
  have hwalk : ∀ (p : List UnitEdge) (i : Nat) (l : List UnitEdge),
      WalkUnit (d2SameLevelRule 0 sub) 0 xs p i l → AllOdd l ∧ AllUnitsNotReversed xs l := by
    intro p i l hw
    induction hw with
    | stop => exact ⟨by simp [AllOdd], by simp [AllUnitsNotReversed]⟩
    | @step p i j kd rest hwin _ ih =>
      obtain ⟨sc, hm⟩ := winner_mem_unit _ hwin
      obtain ⟨_, _, hr⟩ := mem_ends_unit _ hm
      simp only [d2SameLevelRule, Nat.not_lt_zero, beq_self_eq_true, ↓reduceIte] at hr
      cases hst : d2SameLevelStep xs i with
      | none => simp [hst] at hr
      | some q =>
        rcases q with ⟨jt, kt⟩
        simp only [hst] at hr
        split at hr
        · rename_i heq
          obtain ⟨rfl, rfl⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using heq
          unfold d2SameLevelStep at hst
          cases hf : firstSeedFrom xs i with
          | none => simp [hf] at hst
          | some s =>
            simp only [hf] at hst
            obtain ⟨his, hs3, hcs⟩ := firstSeedFrom_bounds hf
            split at hst
            · rename_i heqi
              have hsi : s = i := beq_iff_eq.mp heqi
              subst hsi
              simp at hst; obtain ⟨rfl, rfl⟩ := hst
              refine ⟨?_, ?_⟩
              · intro e he
                rcases List.mem_cons.mp he with rfl | hm'
                · dsimp; omega
                · exact ih.1 e hm'
              · intro e he
                rcases List.mem_cons.mp he with rfl | hm'
                · exact seeded3_alt_notReversed halt hcs
                · exact ih.2 e hm'
            · rename_i hnei
              have hne' : s ≠ i := by simpa using hnei
              simp at hst; obtain ⟨rfl, rfl⟩ := hst
              have hinfo := firstSeedFrom_info hf
              have hs_eq : s = i + 1 := by
                by_contra hne1
                have hge2 : i + 2 ≤ s := by omega
                have hle4 : i + 4 ≤ xs.length := by omega
                have h0f : CanSeedCenter xs i = false := by
                  rw [canSeedCenter_eq_window3_isSome]
                  exact hinfo.2.2 i (le_refl _) (by omega)
                have h1f : CanSeedCenter xs (i + 1) = false := by
                  rw [canSeedCenter_eq_window3_isSome]
                  exact hinfo.2.2 (i + 1) (by omega) (by omega)
                rcases no_two_consecutive_nonseed_on_zigzag halt hjoin hle4 with h0t | h1t
                · rw [h0t] at h0f; contradiction
                · rw [h1t] at h1f; contradiction
              subst hs_eq
              refine ⟨?_, ?_⟩
              · intro e he
                rcases List.mem_cons.mp he with rfl | hm'
                · dsimp; omega
                · exact ih.1 e hm'
              · intro e he
                rcases List.mem_cons.mp he with rfl | hm'
                · exact atomic_unit_notReversed xs i
                · exact ih.2 e hm'
        · contradiction
  obtain ⟨hodd, hnr⟩ := hwalk [] 0 es w
  have hcont := contiguous_of_walkUnit _ 0 xs w
  have hnf : NonfinalOdd es := by
    intro n hn1
    have hn : n < es.length := by omega
    rw [List.getElem?_eq_getElem hn]
    exact hodd (es[n]'hn) (List.getElem_mem hn)
  exact ⟨hodd, (coarsenUnit_alternating_iff_nonfinalOdd halt hcont hco).mpr hnf, hnr⟩

end SameLevelPositiveShape

/-! ## 三、B.2 最短反例见证（不交替、不共端、逆向单元） -/

section ShapeCounterexamples

/-- 辅助构造单段（方向、闭区间 `[lo, hi]`、来源索引）。 -/
def mkSeg (d : Dir) (lo hi idx : Nat) (h : lo ≤ hi) : Seg Nat :=
  ⟨d, ⟨lo, hi, h⟩, ⟨idx, idx + 1, by omega⟩⟩

/-- 6 段 `Zigzag` 反例：`d1SameLevelRule 0` 与 `d2SameLevelRule 0` 在其上切出 2 个 3 段块，上层不共端。 -/
def notJoined6 : AltSeq Nat :=
  ⟨segsOfPrices [1, 3, 0, 2, 1, 2, 1], by decide +kernel⟩

/-- 5 段一般 `AltSeq` 反例（非共端，代表上层或跳空输入）：前导 2 段不成核合并为 `[0, 2):conn`，
使 `d2SameLevelRule 0` 同时违背上层交替与无逆向单元。 -/
def lead2RevAlt5 : AltSeq Nat :=
  ⟨[ mkSeg .down 0 1 0 (by decide),
     mkSeg .up   2 3 1 (by decide),
     mkSeg .down 4 5 2 (by decide),
     mkSeg .up   4 5 3 (by decide),
     mkSeg .down 4 5 4 (by decide) ], by decide +kernel⟩

/-- 5 段 `Zigzag` 反例：`d1CarryRule` 在其上切出 4 段偶数块 `[0, 4)` + 1 段 Z-5 连接 `[4, 5)`，
同时违背上层交替、共端与无逆向单元。 -/
def d1BadShape5 : AltSeq Nat :=
  ⟨segsOfPrices [2, 3, 2, 3, 0, 1], by decide +kernel⟩

/-- 6 段 `Zigzag` 反例：`d2CarryRule` 与 `d2NoCapRule` 在其上均切出偶数长、逆向的已确认前枢 `[0, 4)`，
同时违背上层交替、共端与无逆向单元。 -/
def d2BadShape6 : AltSeq Nat :=
  ⟨segsOfPrices [2, 4, 3, 4, 0, 6, 5], by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- B.2 反例核验 1：`d1SameLevelRule 0` 与 `d2SameLevelRule 0` 在 6 段 `Zigzag` 上均不共端；
`d2SameLevelRule 0` 在 5 段 `AltSeq` 上同时不交替且含逆向连接单元。 -/
theorem b2_sameLevel_counterexamples :
    joinedBool notJoined6.items = true ∧
    (evalUnitTowerD1 (d1SameLevelRule 0 d1CarryRule) notJoined6).head?.map
      (fun p => (p.1, alternatingBool p.2, joinedBool p.2, allUnitsNotReversedBool notJoined6.items p.1)) =
      some ([⟨0, 3, .center⟩, ⟨3, 6, .center⟩], true, false, true) ∧
    (evalUnitTowerD2 (d2SameLevelRule 0 d2CarryRule) notJoined6).head?.map
      (fun p => (p.1, alternatingBool p.2, joinedBool p.2, allUnitsNotReversedBool notJoined6.items p.1)) =
      some ([⟨0, 3, .center⟩, ⟨3, 6, .center⟩], true, false, true) ∧
    (evalUnitTowerD2 (d2SameLevelRule 0 d2CarryRule) lead2RevAlt5).head?.map
      (fun p => (p.1, alternatingBool p.2, joinedBool p.2, allUnitsNotReversedBool lead2RevAlt5.items p.1)) =
      some ([⟨0, 2, .conn⟩, ⟨2, 5, .center⟩], false, false, false) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- B.2 反例核验 2：`d1CarryRule` 在 5 段 `Zigzag` 上同时不交替、不共端、含逆向块；
`d2CarryRule` 与 `d2NoCapRule` 在 6 段 `Zigzag` 上均同时不交替、不共端、含逆向块；
`d1NoCapRule` 在 6 段 `Zigzag` `d1NoCapNonAlt6` 上同时不交替、不共端、含逆向块。 -/
theorem b2_carry_and_nocap_counterexamples :
    joinedBool d1BadShape5.items = true ∧
    joinedBool d2BadShape6.items = true ∧
    (evalUnitTowerD1 d1CarryRule d1BadShape5).head?.map
      (fun p => (p.1, alternatingBool p.2, joinedBool p.2, allUnitsNotReversedBool d1BadShape5.items p.1)) =
      some ([⟨0, 4, .center⟩, ⟨4, 5, .conn⟩], false, false, false) ∧
    (evalUnitTowerD2 d2CarryRule d2BadShape6).head?.map
      (fun p => (p.1, alternatingBool p.2, joinedBool p.2, allUnitsNotReversedBool d2BadShape6.items p.1)) =
      some ([⟨0, 4, .center⟩, ⟨4, 5, .conn⟩], false, false, false) ∧
    (evalUnitTowerD2 d2NoCapRule d2BadShape6).head?.map
      (fun p => (p.1, alternatingBool p.2, joinedBool p.2, allUnitsNotReversedBool d2BadShape6.items p.1)) =
      some ([⟨0, 4, .center⟩, ⟨4, 5, .conn⟩], false, false, false) := by
  decide +kernel

/-- 补充：`d1NoCapRule` 的 6 段 `Zigzag` 反例（`d1BadShape5` 扩展至第 6 段可触发三卖），
同时违背上层交替、共端与无逆向单元。 -/
def d1NoCapNonAlt6 : AltSeq Nat :=
  ⟨segsOfPrices [2, 3, 2, 3, 0, 1, 0], by decide +kernel⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem b2_d1NoCap_nonAlt_counterexample :
    joinedBool d1NoCapNonAlt6.items = true ∧
    (evalUnitTowerD1 d1NoCapRule d1NoCapNonAlt6).head?.map
      (fun p => (p.1, alternatingBool p.2, joinedBool p.2, allUnitsNotReversedBool d1NoCapNonAlt6.items p.1)) =
      some ([⟨0, 4, .center⟩, ⟨4, 5, .conn⟩], false, false, false) := by
  decide +kernel

end ShapeCounterexamples

/-! ## 四、B.3 连接单元并回相邻块与主干规则的关系 -/

section MainRelation

variable {P : Type u} [LinearOrder P]

/-- 把连接单元向右并入紧随其后的 `.center` 块（尾部孤立连接丢弃），输出合并后的块切点列。 -/
def mergeConnRightAux : Option Nat → List UnitEdge → List (Nat × Nat)
  | _, [] => []
  | pending, e :: rest =>
    match e.kind with
    | .conn =>
      let st := match pending with | some s => s | none => e.start
      mergeConnRightAux (some st) rest
    | .center =>
      let st := match pending with | some s => s | none => e.start
      (st, e.stop) :: mergeConnRightAux none rest

def mergeConnRight (es : List UnitEdge) : List Nat :=
  match mergeConnRightAux none es with
  | [] => []
  | (a, b) :: rest => a :: b :: rest.map Prod.snd

/-- 把连接单元向左并入前驱 `.center` 块（首部无前驱的连接丢弃），输出合并后的块切点列。 -/
def mergeConnLeftAux : Option (Nat × Nat) → List UnitEdge → List (Nat × Nat)
  | none, [] => []
  | some cur, [] => [cur]
  | none, e :: rest =>
    match e.kind with
    | .conn => mergeConnLeftAux none rest
    | .center => mergeConnLeftAux (some (e.start, e.stop)) rest
  | some (a, b), e :: rest =>
    match e.kind with
    | .conn => mergeConnLeftAux (some (a, e.stop)) rest
    | .center => (a, b) :: mergeConnLeftAux (some (e.start, e.stop)) rest

def mergeConnLeft (es : List UnitEdge) : List Nat :=
  match mergeConnLeftAux none es with
  | [] => []
  | (a, b) :: rest => a :: b :: rest.map Prod.snd

/-- #2487 候选 E-B（前导吸收版同级别块规则，目标深度 0）：从 `i` 找 `s = firstSeedFrom xs i`，闭合 `[i, s + 3)`。 -/
def sameLevelAbsorbLeadRule : BlockRule.{u} where
  rank k xs _ i j :=
    if k == 0 then
      match firstSeedFrom xs i with
      | some s => if j == s + 3 then some 0 else none
      | none => none
    else none
  confirmed k xs _ i j :=
    if k == 0 then
      match firstSeedFrom xs i with
      | some s => j == s + 3
      | none => false
    else false

/-- B.3 正面定理 1（无连接单元时与主干 `sameLevelRule 0` 精确一致，设计一与设计二均成立）。 -/
theorem d1SameLevel0_noConn_eq_main (subU : UnitRule.{u}) (subB : BlockRule.{u})
    {xs : List (Seg P)} {es : List UnitEdge}
    (w : WalkUnit (d1SameLevelRule 0 subU) 0 xs [] 0 es)
    (hno : ∀ e ∈ es, e.kind = .center) :
    DeterministicBlocks (sameLevelRule 0 subB) 0 xs (marksOfEdges 0 es) = true := by
  suffices ∀ (pU : List UnitEdge) (pB : List Nat) (i : Nat) (l : List UnitEdge),
      WalkUnit (d1SameLevelRule 0 subU) 0 xs pU i l →
      (∀ e ∈ l, e.kind = .center) →
      Walk (sameLevelRule 0 subB) 0 xs pB i (l.map UnitEdge.stop) by
    exact blocks_of_walk (sameLevelRule 0 subB) 0 xs (this [] [] 0 es w hno)
  intro pU pB i l hw
  induction hw generalizing pB with
  | @stop pU i hempty =>
    intro _
    apply Walk.stop
    by_contra hne
    obtain ⟨⟨j, sc⟩, hm⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨hij, hjle, hr⟩ := mem_ends (sameLevelRule 0 subB) 0 xs hm
    simp only [sameLevelRule, Nat.not_lt_zero, beq_self_eq_true, Bool.true_and, ↓reduceIte] at hr
    split at hr
    · rename_i hc
      obtain ⟨rfl, hwin⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using hc
      have hcs : CanSeedCenter xs i = true := by rwa [canSeedCenter_eq_window3_isSome]
      have hru : (d1SameLevelRule 0 subU).rank 0 xs pU i (i + 3) .center = some 0 := by
        simp [d1SameLevelRule, d1SameLevelStep, hjle, hcs]
      have hmu := ranked_mem_unit (d1SameLevelRule 0 subU) (by omega) hjle hru
      rw [hempty] at hmu
      simp at hmu
    · contradiction
  | @step pU i j kd rest hwin _ ih =>
    intro hall
    have hkd : kd = .center := hall ⟨i, j, kd⟩ (List.mem_cons_self ..)
    subst hkd
    obtain ⟨sc, hm⟩ := winner_mem_unit _ hwin
    obtain ⟨_, hjle, hru⟩ := mem_ends_unit _ hm
    simp only [d1SameLevelRule, Nat.not_lt_zero, beq_self_eq_true, ↓reduceIte] at hru
    cases hst : d1SameLevelStep xs i with
    | none => simp [hst] at hru
    | some q =>
      rcases q with ⟨jt, kt⟩
      simp only [hst] at hru
      split at hru
      · rename_i heq
        obtain ⟨rfl, rfl⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using heq
        unfold d1SameLevelStep at hst
        split at hst
        · split at hst
          · rename_i hcs
            simp at hst; obtain ⟨rfl, _⟩ := hst
            have hwin3 : (Center.window? xs i (i + 3)).isSome = true := by
              rwa [← canSeedCenter_eq_window3_isSome]
            have hmain_win : winners (sameLevelRule 0 subB) 0 xs pB i = [i + 3] := by
              have hrb : (sameLevelRule 0 subB).rank 0 xs pB i (i + 3) = some 0 := by
                simp [sameLevelRule, hwin3]
              have hmb : (i + 3, 0) ∈ (sameLevelRule 0 subB).ends 0 xs pB i :=
                ranked_mem (sameLevelRule 0 subB) (by omega) hjle hrb
              have hdet := sameLevel_zero_det subB 0 xs pB i (by intro e; rw [e] at hmb; simp at hmb)
              have huniq : ∀ x ∈ winners (sameLevelRule 0 subB) 0 xs pB i, x = i + 3 := by
                intro x hx
                obtain ⟨⟨a, s⟩, hfm, rfl⟩ := List.mem_map.mp hx
                have hp := (List.mem_filter.mp hfm).2
                obtain ⟨_, hrx, _⟩ := pref_info _ hp
                simp [sameLevelRule] at hrx
                exact hrx.1.1
              have hlen1 : (winners (sameLevelRule 0 subB) 0 xs pB i).length = 1 := by
                simpa [winners] using hdet
              obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen1
              have hx' := huniq x (by simp [hx])
              subst hx'; exact hx
            exact .step hmain_win (ih (i :: pB) (fun e he => hall e (List.mem_cons_of_mem _ he)))
          · simp at hst
        · contradiction
      · contradiction

theorem d2SameLevel0_noConn_eq_main (subU : UnitRule.{u}) (subB : BlockRule.{u})
    {xs : List (Seg P)} {es : List UnitEdge}
    (w : WalkUnit (d2SameLevelRule 0 subU) 0 xs [] 0 es)
    (hno : ∀ e ∈ es, e.kind = .center) :
    DeterministicBlocks (sameLevelRule 0 subB) 0 xs (marksOfEdges 0 es) = true := by
  suffices ∀ (pU : List UnitEdge) (pB : List Nat) (i : Nat) (l : List UnitEdge),
      WalkUnit (d2SameLevelRule 0 subU) 0 xs pU i l →
      (∀ e ∈ l, e.kind = .center) →
      Walk (sameLevelRule 0 subB) 0 xs pB i (l.map UnitEdge.stop) by
    exact blocks_of_walk (sameLevelRule 0 subB) 0 xs (this [] [] 0 es w hno)
  intro pU pB i l hw
  induction hw generalizing pB with
  | @stop pU i hempty =>
    intro _
    apply Walk.stop
    by_contra hne
    obtain ⟨⟨j, sc⟩, hm⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨hij, hjle, hr⟩ := mem_ends (sameLevelRule 0 subB) 0 xs hm
    simp only [sameLevelRule, Nat.not_lt_zero, beq_self_eq_true, Bool.true_and, ↓reduceIte] at hr
    split at hr
    · rename_i hc
      obtain ⟨rfl, hwin⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using hc
      have hcs : CanSeedCenter xs i = true := by rwa [canSeedCenter_eq_window3_isSome]
      have hfs : firstSeedFrom xs i = some i := firstSeedFrom_eq_self_of_canSeed hcs
      have hru : (d2SameLevelRule 0 subU).rank 0 xs pU i (i + 3) .center = some 0 := by
        simp [d2SameLevelRule, d2SameLevelStep, hfs]
      have hmu := ranked_mem_unit (d2SameLevelRule 0 subU) (by omega) hjle hru
      rw [hempty] at hmu
      simp at hmu
    · contradiction
  | @step pU i j kd rest hwin _ ih =>
    intro hall
    have hkd : kd = .center := hall ⟨i, j, kd⟩ (List.mem_cons_self ..)
    subst hkd
    obtain ⟨sc, hm⟩ := winner_mem_unit _ hwin
    obtain ⟨_, hjle, hru⟩ := mem_ends_unit _ hm
    simp only [d2SameLevelRule, Nat.not_lt_zero, beq_self_eq_true, ↓reduceIte] at hru
    cases hst : d2SameLevelStep xs i with
    | none => simp [hst] at hru
    | some q =>
      rcases q with ⟨jt, kt⟩
      simp only [hst] at hru
      split at hru
      · rename_i heq
        obtain ⟨rfl, rfl⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using heq
        unfold d2SameLevelStep at hst
        cases hf : firstSeedFrom xs i with
        | none => simp [hf] at hst
        | some s =>
          simp only [hf] at hst
          split at hst
          · rename_i hsi
            have hsi' : s = i := beq_iff_eq.mp hsi
            subst hsi'
            simp at hst; obtain ⟨rfl, _⟩ := hst
            have hwin3 : (Center.window? xs s (s + 3)).isSome = true := (firstSeedFrom_info hf).2.1
            have hmain_win : winners (sameLevelRule 0 subB) 0 xs pB s = [s + 3] := by
              have hrb : (sameLevelRule 0 subB).rank 0 xs pB s (s + 3) = some 0 := by
                simp [sameLevelRule, hwin3]
              have hmb : (s + 3, 0) ∈ (sameLevelRule 0 subB).ends 0 xs pB s :=
                ranked_mem (sameLevelRule 0 subB) (by omega) hjle hrb
              have hdet := sameLevel_zero_det subB 0 xs pB s (by intro e; rw [e] at hmb; simp at hmb)
              have huniq : ∀ x ∈ winners (sameLevelRule 0 subB) 0 xs pB s, x = s + 3 := by
                intro x hx
                obtain ⟨⟨a, sc'⟩, hfm, rfl⟩ := List.mem_map.mp hx
                have hp := (List.mem_filter.mp hfm).2
                obtain ⟨_, hrx, _⟩ := pref_info _ hp
                simp [sameLevelRule] at hrx
                exact hrx.1.1
              have hlen1 : (winners (sameLevelRule 0 subB) 0 xs pB s).length = 1 := by
                simpa [winners] using hdet
              obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen1
              have hx' := huniq x (by simp [hx])
              subst hx'; exact hx
            exact .step hmain_win (ih (s :: pB) (fun e he => hall e (List.mem_cons_of_mem _ he)))
          · simp at hst
      · contradiction

/-- B.3 正面定理 2：把设计二同级别规则的连接单元向右并入后继中枢块（`mergeConnRight`），
对任意段列 `xs` 均精确得到 #2487 候选 E-B（`sameLevelAbsorbLeadRule`）的规范切点行。 -/
theorem d2SameLevel0_mergeConnRight_eq_absorbLead (subU : UnitRule.{u})
    {xs : List (Seg P)} {es : List UnitEdge}
    (w : WalkUnit (d2SameLevelRule 0 subU) 0 xs [] 0 es) :
    match mergeConnRightAux none es with
    | [] => (sameLevelAbsorbLeadRule.ends 0 xs [] 0) = []
    | (a, b) :: rest =>
      a = 0 ∧ DeterministicBlocks sameLevelAbsorbLeadRule 0 xs (a :: b :: rest.map Prod.snd) = true := by
  have hdetE : DeterministicRule sameLevelAbsorbLeadRule.{u} := by
    intro A _ k ys past i
    apply det_at
    intro j l hp1 hp2
    obtain ⟨_, hr1, _⟩ := pref_info _ hp1
    obtain ⟨_, hr2, _⟩ := pref_info _ hp2
    simp only [sameLevelAbsorbLeadRule] at hr1 hr2
    split at hr1
    · rename_i hk0
      simp only [hk0, ↓reduceIte] at hr2
      cases hf : firstSeedFrom ys i with
      | none => simp [hf] at hr1
      | some s =>
        simp only [hf] at hr1 hr2
        split at hr1 <;> try contradiction
        split at hr2 <;> try contradiction
        rename_i e1 e2
        exact (beq_iff_eq.mp e1).trans (beq_iff_eq.mp e2).symm
    · contradiction
  have hwinE : ∀ (pB : List Nat) (i s : Nat),
      firstSeedFrom xs i = some s →
      winners sameLevelAbsorbLeadRule 0 xs pB i = [s + 3] := by
    intro pB i s hf
    obtain ⟨his, hs3, _⟩ := firstSeedFrom_bounds hf
    have hrb : sameLevelAbsorbLeadRule.rank 0 xs pB i (s + 3) = some 0 := by
      simp [sameLevelAbsorbLeadRule, hf]
    have hmb : (s + 3, 0) ∈ sameLevelAbsorbLeadRule.ends 0 xs pB i :=
      ranked_mem sameLevelAbsorbLeadRule (by omega) hs3 hrb
    have hdet := hdetE 0 xs pB i (by intro e; rw [e] at hmb; simp at hmb)
    have huniq : ∀ x ∈ winners sameLevelAbsorbLeadRule 0 xs pB i, x = s + 3 := by
      intro x hx
      obtain ⟨⟨a, sc⟩, hfm, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, hrx, _⟩ := pref_info _ (List.mem_filter.mp hfm).2
      simp only [sameLevelAbsorbLeadRule, beq_self_eq_true, ↓reduceIte, hf] at hrx
      split at hrx
      · rename_i heq; exact beq_iff_eq.mp heq
      · contradiction
    have hlen1 : (winners sameLevelAbsorbLeadRule 0 xs pB i).length = 1 := by
      simpa [winners] using hdet
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen1
    have hx' := huniq x (by simp [hx])
    subst hx'; exact hx
  have hmain : ∀ (pU : List UnitEdge) (pB : List Nat) (i : Nat) (l : List UnitEdge),
      WalkUnit (d2SameLevelRule 0 subU) 0 xs pU i l →
      (mergeConnRightAux none l = [] → sameLevelAbsorbLeadRule.ends 0 xs pB i = []) ∧
      (∀ a b rest, mergeConnRightAux none l = (a, b) :: rest →
        a = i ∧ Walk sameLevelAbsorbLeadRule 0 xs pB i (b :: rest.map Prod.snd)) := by
    intro pU pB i l hw
    induction hw generalizing pB with
    | @stop pU i hempty =>
      refine ⟨?_, by simp [mergeConnRightAux]⟩
      intro _
      by_contra hne
      obtain ⟨⟨j, sc⟩, hm⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨hij, hjle, hr⟩ := mem_ends sameLevelAbsorbLeadRule 0 xs hm
      simp only [sameLevelAbsorbLeadRule, beq_self_eq_true, ↓reduceIte] at hr
      cases hf : firstSeedFrom xs i with
      | none => simp [hf] at hr
      | some s =>
        obtain ⟨his, hs3, _⟩ := firstSeedFrom_bounds hf
        by_cases hsi : s = i
        · subst hsi
          have hru : (d2SameLevelRule 0 subU).rank 0 xs pU s (s + 3) .center = some 0 := by
            simp [d2SameLevelRule, d2SameLevelStep, hf]
          have hmu := ranked_mem_unit (d2SameLevelRule 0 subU) (by omega) hs3 hru
          rw [hempty] at hmu; simp at hmu
        · have hru : (d2SameLevelRule 0 subU).rank 0 xs pU i s .conn = some 0 := by
            simp [d2SameLevelRule, d2SameLevelStep, hf, hsi]
          have hmu := ranked_mem_unit (d2SameLevelRule 0 subU) (by omega) (by omega) hru
          rw [hempty] at hmu; simp at hmu
    | @step pU i j kd rest hwin htail ih =>
      obtain ⟨sc, hm⟩ := winner_mem_unit _ hwin
      obtain ⟨_, hjle, hru⟩ := mem_ends_unit _ hm
      simp only [d2SameLevelRule, Nat.not_lt_zero, beq_self_eq_true, ↓reduceIte] at hru
      cases hst : d2SameLevelStep xs i with
      | none => simp [hst] at hru
      | some q =>
        rcases q with ⟨jt, kt⟩
        simp only [hst] at hru
        split at hru
        · rename_i heq
          obtain ⟨rfl, rfl⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using heq
          unfold d2SameLevelStep at hst
          cases hf : firstSeedFrom xs i with
          | none => simp [hf] at hst
          | some s =>
            simp only [hf] at hst
            obtain ⟨his, hs3, hcs⟩ := firstSeedFrom_bounds hf
            split at hst
            · rename_i heqi
              have hsi : s = i := beq_iff_eq.mp heqi
              subst hsi
              simp at hst; obtain ⟨rfl, rfl⟩ := hst
              have hmcons : mergeConnRightAux none (⟨s, s + 3, .center⟩ :: rest) =
                  (s, s + 3) :: mergeConnRightAux none rest := rfl
              rw [hmcons]
              refine ⟨by simp, ?_⟩
              intro a b r0 hpair
              simp only [List.cons.injEq, Prod.mk.injEq] at hpair
              obtain ⟨⟨rfl, rfl⟩, hr0⟩ := hpair
              refine ⟨rfl, .step (hwinE pB s s hf) ?_⟩
              cases hmr : mergeConnRightAux none rest with
              | nil =>
                rw [hmr] at hr0; subst hr0
                exact .stop ((ih (s :: pB)).1 hmr)
              | cons p1 r1 =>
                rcases p1 with ⟨a1, b1⟩
                rw [hmr] at hr0; subst hr0
                exact ((ih (s :: pB)).2 a1 b1 r1 hmr).2
            · rename_i hnei
              have hne' : s ≠ i := by simpa using hnei
              simp at hst; obtain ⟨rfl, rfl⟩ := hst
              have hfs : firstSeedFrom xs s = some s := firstSeedFrom_eq_self_of_canSeed hcs
              have hnext_rank : (d2SameLevelRule 0 subU).rank 0 xs (⟨i, s, .conn⟩ :: pU) s (s + 3) .center = some 0 := by
                simp [d2SameLevelRule, d2SameLevelStep, hfs]
              have hnext_mem := ranked_mem_unit (d2SameLevelRule 0 subU) (by omega) hs3 hnext_rank
              cases htail with
              | stop hempty => rw [hempty] at hnext_mem; simp at hnext_mem
              | @step _ _ j2 kd2 rest2 hwin2 htail2 =>
                obtain ⟨sc2, hm2⟩ := winner_mem_unit _ hwin2
                obtain ⟨_, _, hr2⟩ := mem_ends_unit _ hm2
                simp only [d2SameLevelRule, Nat.not_lt_zero, beq_self_eq_true, ↓reduceIte,
                  d2SameLevelStep, hfs] at hr2
                split at hr2
                · rename_i heq2
                  obtain ⟨rfl, rfl⟩ := by simpa [Bool.and_eq_true, beq_iff_eq] using heq2
                  have hmcons : mergeConnRightAux none (⟨i, s, .conn⟩ :: ⟨s, s + 3, .center⟩ :: rest2) =
                      (i, s + 3) :: mergeConnRightAux none rest2 := rfl
                  rw [hmcons]
                  refine ⟨by simp, ?_⟩
                  intro a b r0 hpair
                  simp only [List.cons.injEq, Prod.mk.injEq] at hpair
                  obtain ⟨⟨rfl, rfl⟩, hr0⟩ := hpair
                  refine ⟨rfl, .step (hwinE pB i s hf) ?_⟩
                  have ih2 := ih (i :: pB)
                  have hmr2 : mergeConnRightAux none (⟨s, s + 3, .center⟩ :: rest2) =
                      (s, s + 3) :: mergeConnRightAux none rest2 := rfl
                  have hw2 := (ih2.2 s (s + 3) (mergeConnRightAux none rest2) hmr2).2
                  cases hw2 with
                  | step _ htailW =>
                    rw [← hr0]
                    -- 从 `s + 3` 出发的行走与 `pB` 无关，因为 `sameLevelAbsorbLeadRule` 不读 `past`
                    have hpast_indep : ∀ (pa pb : List Nat) (pos : Nat) (tl : List Nat),
                        Walk sameLevelAbsorbLeadRule 0 xs pa pos tl →
                        Walk sameLevelAbsorbLeadRule 0 xs pb pos tl := by
                      intro pa pb pos tl hwp
                      induction hwp generalizing pb with
                      | stop he => exact .stop (by simpa [BlockRule.ends, sameLevelAbsorbLeadRule] using he)
                      | @step _ i0 _ _ hwn _ ihp =>
                        exact .step (by simpa [winners, BlockRule.ends, BlockRule.preferred, sameLevelAbsorbLeadRule] using hwn)
                          (ihp (i0 :: pb))
                    exact hpast_indep (s :: i :: pB) (i :: pB) (s + 3) _ htailW
                · contradiction
        · contradiction
  have hres := hmain [] [] 0 es w
  cases hmr : mergeConnRightAux none es with
  | nil => exact hres.1 hmr
  | cons p0 r0 =>
    rcases p0 with ⟨a, b⟩
    obtain ⟨ha0, hwk⟩ := hres.2 a b r0 hmr
    subst ha0
    exact ⟨rfl, blocks_of_walk sameLevelAbsorbLeadRule 0 xs hwk⟩

/-- 主干 `BlockRule` 的第 0 层可执行切点求值器（与 `evalUnitTowerD1/D2` 对比用）。 -/
def execMainWalk (r : BlockRule.{0}) (xs : List (Seg Nat)) (past : List Nat) (i : Nat) :
    Nat → Option (List Nat)
  | 0 => if (r.ends 0 xs past i).isEmpty then some [] else none
  | fuel + 1 =>
    if (r.ends 0 xs past i).isEmpty then some []
    else match winners r 0 xs past i with
      | [j] =>
        match execMainWalk r xs (i :: past) j fuel with
        | some rest => some (j :: rest)
        | none => none
      | _ => none

def evalMainLayer0 (r : BlockRule.{0}) (xs : List (Seg Nat)) : List Nat :=
  match execMainWalk r xs [] 0 (xs.length + 1) with
  | some (j :: rest) => 0 :: j :: rest
  | _ => []

/-- C 项与 B.3 共用的核心输入见证。 -/
def lead1Witness : AltSeq Nat :=
  ⟨segsOfPrices [1, 0, 3, 2, 3], by decide +kernel⟩

def dExpOnly7 : AltSeq Nat :=
  ⟨segsOfPrices [0, 3, 2, 3, 0, 1, 0, 1], by decide +kernel⟩

def k6Pure9 : AltSeq Nat :=
  ⟨segsOfPrices [0, 1, 0, 1, 0, 1, 0, 1, 0, 1], by decide +kernel⟩

def exp10Strict : AltSeq Nat :=
  ⟨segsOfPrices [0, 3, 2, 3, 0, 1, 0, 1, 0, 5, 4], by decide +kernel⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
/-- B.3 分歧见证 1（同级别）：在 `1, 0, 3, 2, 3` 上主干 `sameLevelRule 0` 给空切点 `[]`，
设计一与设计二均给 `[⟨0,1,.conn⟩, ⟨1,4,.center⟩]`，右并得 `[0, 4]`（同 E-B）、左并得 `[1, 4]`，均不等于主干 `[]`。 -/
theorem b3_sameLevel_divergence_lead1 :
    evalMainLayer0 (sameLevelRule 0 (carryNineRule CarryNineParams.default)) lead1Witness.items = [] ∧
    evalMainLayer0 sameLevelAbsorbLeadRule lead1Witness.items = [0, 4] ∧
    (evalUnitTowerD1 (d1SameLevelRule 0 d1CarryRule) lead1Witness).head?.map
      (fun p => (p.1, mergeConnRight p.1, mergeConnLeft p.1)) =
      some ([⟨0, 1, .conn⟩, ⟨1, 4, .center⟩], [0, 4], [1, 4]) ∧
    (evalUnitTowerD2 (d2SameLevelRule 0 d2CarryRule) lead1Witness).head?.map
      (fun p => (p.1, mergeConnRight p.1, mergeConnLeft p.1)) =
      some ([⟨0, 1, .conn⟩, ⟨1, 4, .center⟩], [0, 4], [1, 4]) := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
/-- B.3 分歧见证 2（默认九段）：
- `k6Pure9`：主干给 `[0, 9]`，设计一与设计二均无连接单元却给 `[0, 3, 6, 9]`；
- `dExpOnly7`：主干给 `[0, 7]`，设计一左右并给 `[0, 5]`/`[0, 4]`，设计二左右并给 `[0, 4, 7]`/`[0, 3, 7]`，均不等于 `[0, 7]`。 -/
theorem b3_carry_divergences :
    evalMainLayer0 (carryNineRule CarryNineParams.default) k6Pure9.items = [0, 9] ∧
    (evalUnitTowerD1 d1CarryRule k6Pure9).head?.map
      (fun p => (p.1, mergeConnRight p.1, mergeConnLeft p.1)) =
      some ([⟨0, 3, .center⟩, ⟨3, 6, .center⟩, ⟨6, 9, .center⟩], [0, 3, 6, 9], [0, 3, 6, 9]) ∧
    (evalUnitTowerD2 d2CarryRule k6Pure9).head?.map
      (fun p => (p.1, mergeConnRight p.1, mergeConnLeft p.1)) =
      some ([⟨0, 3, .center⟩, ⟨3, 6, .center⟩, ⟨6, 9, .center⟩], [0, 3, 6, 9], [0, 3, 6, 9]) ∧
    evalMainLayer0 (carryNineRule CarryNineParams.default) dExpOnly7.items = [0, 7] ∧
    (evalUnitTowerD1 d1CarryRule dExpOnly7).head?.map
      (fun p => (p.1, mergeConnRight p.1, mergeConnLeft p.1)) =
      some ([⟨0, 4, .center⟩, ⟨4, 5, .conn⟩], [0, 4], [0, 5]) ∧
    (evalUnitTowerD2 d2CarryRule dExpOnly7).head?.map
      (fun p => (p.1, mergeConnRight p.1, mergeConnLeft p.1)) =
      some ([⟨0, 3, .center⟩, ⟨3, 4, .conn⟩, ⟨4, 7, .center⟩], [0, 3, 7], [0, 4, 7]) := by
  decide +kernel

/-- 9 段 `Zigzag` 分歧见证：`d1NoCapRule` 因 Z-5 跳过 `s4`，使后枢从 `5` 起核后 `s7` 沦为首核末段而无法在 `8` 闭合，
无论左并还是右并都不等于主干 `noCapRule` 的 `[0, 4, 8]`。 -/
def d1NoCapMergeDiverge9 : AltSeq Nat :=
  ⟨segsOfPrices [4, 10, 8, 10, 4, 6, 4, 6, 0, 1], by decide +kernel⟩

/-- 6 段 `Zigzag` 分歧见证（`1,0,3,2,3` 补足脱核离开与回试）：`d2NoCapRule` 有前导 `[0, 1)` 与离开 `[4, 5)`，
无论左并还是右并都不等于主干 `noCapRule` 的 `[0, 5]`。 -/
def lead1Closed6 : AltSeq Nat :=
  ⟨segsOfPrices [1, 0, 3, 2, 3, 0, 1], by decide +kernel⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
/-- B.3 分歧见证 3（无上限规则）：
- 在 `exp10Strict` 上，主干给 `[0, 4, 9]`；设计一右并恰得 `[0, 4, 9]` 而左并得 `[0, 5, 10]`，
  设计二左并恰得 `[0, 4, 9]` 而右并得 `[0, 3, 8]`；
- 在 `d1NoCapMergeDiverge9` 上，设计一右并与左并分别为 `[0, 4]` 与 `[0, 5]`，均不等于主干 `[0, 4, 8]`；
- 在 `lead1Closed6` 上，设计二右并与左并分别为 `[0, 4]` 与 `[1, 5]`，均不等于主干 `[0, 5]`。 -/
theorem b3_nocap_divergences :
    evalMainLayer0 noCapRule exp10Strict.items = [0, 4, 9] ∧
    (evalUnitTowerD1 d1NoCapRule exp10Strict).head?.map
      (fun p => (p.1, mergeConnRight p.1, mergeConnLeft p.1)) =
      some ([⟨0, 4, .center⟩, ⟨4, 5, .conn⟩, ⟨5, 9, .center⟩, ⟨9, 10, .conn⟩], [0, 4, 9], [0, 5, 10]) ∧
    (evalUnitTowerD2 d2NoCapRule exp10Strict).head?.map
      (fun p => (p.1, mergeConnRight p.1, mergeConnLeft p.1)) =
      some ([⟨0, 3, .center⟩, ⟨3, 4, .conn⟩, ⟨4, 8, .center⟩, ⟨8, 9, .conn⟩], [0, 3, 8], [0, 4, 9]) ∧
    evalMainLayer0 noCapRule d1NoCapMergeDiverge9.items = [0, 4, 8] ∧
    (evalUnitTowerD1 d1NoCapRule d1NoCapMergeDiverge9).head?.map
      (fun p => (p.1, mergeConnRight p.1, mergeConnLeft p.1)) =
      some ([⟨0, 4, .center⟩, ⟨4, 5, .conn⟩], [0, 4], [0, 5]) ∧
    evalMainLayer0 noCapRule lead1Closed6.items = [0, 5] ∧
    (evalUnitTowerD2 d2NoCapRule lead1Closed6).head?.map
      (fun p => (p.1, mergeConnRight p.1, mergeConnLeft p.1)) =
      some ([⟨0, 1, .conn⟩, ⟨1, 4, .center⟩, ⟨4, 5, .conn⟩], [0, 4], [1, 5]) := by
  decide +kernel

end MainRelation

end ChanExplore.Units2493.ShapeAndRelation
