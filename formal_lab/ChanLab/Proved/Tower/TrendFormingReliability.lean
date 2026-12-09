module

public import Chan.Defs.Level.TrendType
public import ChanLab.Proved.Tower.SettledParity
import Chan.Proofs.AltBasics
import Chan.Proofs.CenterBasics
import Chan.Proofs.InterfaceLaws
import Chan.Proofs.OrderIntervals
import Chan.Proofs.TrendTypeBasics

/-!
# 第 107 课趋势形成判据的可靠性与失效价位（#2634 猜想第二批戊）

本模块围绕主线 `TrendFormingProspect`（第 107 课第 32 行「第一中枢后出现第三类买点并形成非背驰类向上」），
在任意线性序价格载体 `P : Type u` 上建立以下一般定理（上涨与下跌双方向完整对偶，无 `sorry`）：

1. **前缀不变性与去新高版前瞻（(c) 问基础）**：
   - `TrendFormingProspect` 与去掉「创出离开段新高」子句后的 `TrendFormingNoNewHigh` 在 `xs <+: ys`、
     `atCut ≤ xs.length` 下取值不变，且满足精确多空镜像对偶；
   - 只要 `z.departureIndex? d (xs.take atCut) = some k` 且 `atCut ≤ xs.length`，前枢 `z` 自动是 `xs`
     与 `ys` 上的最大延伸窗口（`xs[z.stop]` 必不延伸 `z`），无需额外假定最大窗口。

2. **猜想 10 (a) 与 (c)-(a)（成立后的结局二分，任意共端交替段列 `Zigzag`）**：
   - 仅需第三类离开确立（`z.departureIndex? .up (xs.take atCut) = some k`，不依赖「不回核」也不依赖「创新高」），
     在任意延长 `ys : Zigzag P` 上，离开后首个成核后枢 `n = firstSeedFrom ys (k + 1)` 必落在 `{k + 1, k + 2}`，
     且任意合法后枢窗口 `Center.window? ys n m = some next`（含三段初核与最大延伸窗口）均满足：
     - `gapUp z.core next.core`（核严格上移）；
     - `next.a.range.lo = back.range.lo`（后枢首段下沿恒等于第三类回试段低点）；
     - `relPos z.zZone next.zZone ∈ {.separatedUp, .expansionUp}` 且 `relPos z.zone next.zone ∈ {.separatedUp, .expansionUp}`，
       绝不出现 `.coresOverlap`、`.separatedDown`、`.expansionDown`。
   - 下跌方向经 `dualZigzag` 与主线对偶引理直接导出完全对称的 `.separatedDown` / `.expansionDown` 二分定理。

3. **猜想 10 (b) 修正版、精确刻画与结构锁定定理**：
   - **修正保护价位定理（任意段列 `List (Seg P)`，无需 `Zigzag` 与新高）**：
     只要离开后从回试段 `k + 1` 起所有段（含回试段 `back`、`follow` 与 `atCut` 之后）严格高于 `GG = z.zZone.hull.hi`，
     首个后枢的任意窗口必为 `.separatedUp`（下跌对偶：严格低于 `DD = z.zZone.hull.lo` 则必为 `.separatedDown`）；
   - **最早触发切点 `atCut = k + 3` 补救定理（`Zigzag`）**：
     只需补充一条「回试段低点严格高于 `GG`」再加 `atCut` 之后严格高于 `GG`，即得 `.separatedUp`；
   - **精确充要刻画**：`relPos z.zZone next.zZone = .separatedUp ↔ ∀ s ∈ next.zSegs, z.zZone.hull.hi < s.range.lo`；
   - **原陈述 (b) 失效的结构成因**：
     - 回试段低点一旦 `back.range.lo ≤ GG`，无论 `atCut` 之后涨多高，首个后枢必为 `.expansionUp`；
     - 特别地，当前枢长度 `z.cover.length` 为奇数（5、7、9 等）时，`back.range.lo ≤ GG` 自动成立，
       因此奇数长前枢上的 `TrendFormingProspect` 永远无法走出 `.separatedUp`（必扩张）；
     - 若改用全覆盖凸包 `z.zone` 而非教义外缘 `z.zZone`，在 `Zigzag` 上任何三类离开后首个后枢都必为 `.expansionUp`，永不分离。
-/

namespace ChanLab.Tower

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.AltBasics Chan.Proofs.CanonicalTower Chan.Proofs.CenterBasics
open Chan.Proofs.InterfaceLaws Chan.Proofs.OrderIntervals Chan.Proofs.TrendTypeBasics

universe u

@[expose] public section

/-- 共端交替折线的多空镜像对偶：逐段取 `dualSeg`，保持方向交替与相邻共端。 -/
def dualZigzag {P : Type u} [LinearOrder P] (zz : Zigzag P) : Zigzag (OrderDual P) :=
  ⟨dualAltSeq zz.toAltSeq, by
    intro p hp
    have hzip : (dualAltSeq zz.toAltSeq).items.zip (dualAltSeq zz.toAltSeq).items.tail =
        (zz.toAltSeq.items.zip zz.toAltSeq.items.tail).map (Prod.map dualSeg dualSeg) := by
      cases h : zz.toAltSeq.items with
      | nil => simp [dualAltSeq, h]
      | cons a t =>
        simp only [dualAltSeq, h, List.map_cons, List.tail_cons]
        simpa [List.map_cons] using (List.zip_map (f := dualSeg) (g := dualSeg) (l₁ := a :: t) (l₂ := t))
    rw [hzip] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    rw [Prod.map_apply, dualSeg_zigEnd, dualSeg_zigStart, zz.property q hq]⟩

/-- 去掉「创出离开段新高」子句的趋势形成前瞻：只保留第一中枢第三类离开与回试以来各段不回核。 -/
def TrendFormingNoNewHigh {P : Type u} [LinearOrder P]
    (xs : List (Seg P)) (centers : List (Center P)) (d : Dir) (atCut : Nat) : Bool :=
  match centers with
  | [z] =>
    match z.departureIndex? d (xs.take atCut) with
    | none => false
    | some k =>
      let follow := xs.extract (k + 2) atCut
      decide (atCut ≤ xs.length) &&
        (follow.all fun x => match d with
          | .up => decide (z.leavesUp x)
          | .down => decide (z.leavesDown x))
  | _ => false

end

public section

variable {P : Type u} [LinearOrder P]

/-! ## 一、对偶与前缀不变基础引理 -/

/-- `TrendFormingNoNewHigh` 在段列、中枢与方向同时取对偶后取值不变。 -/
theorem trendFormingNoNewHigh_dual (xs : List (Seg P)) (centers : List (Center P))
    (d : Dir) (atCut : Nat) :
    TrendFormingNoNewHigh (xs.map dualSeg) (centers.map Center.dual) d.flip atCut =
      TrendFormingNoNewHigh xs centers d atCut := by
  unfold TrendFormingNoNewHigh
  cases centers with
  | nil => rfl
  | cons z rest =>
    cases rest with
    | cons _ _ => rfl
    | nil =>
      simp only [List.map_cons, List.map_nil]
      have hdep : z.dual.departureIndex? d.flip ((xs.map dualSeg).take atCut) =
          z.departureIndex? d (xs.take atCut) := by
        rw [take_map, departureIndex?_dual]
        cases d <;> rfl
      rw [hdep]
      cases z.departureIndex? d (xs.take atCut) with
      | none => rfl
      | some k =>
        dsimp only
        have hextr : ((xs.map dualSeg).extract (k + 2) atCut) = (xs.extract (k + 2) atCut).map dualSeg := by
          simp [List.extract, List.map_drop, List.map_take]
        rw [hextr, List.length_map, List.all_map]
        cases d with
        | up =>
          simp only [Dir.flip]
          have hall : (xs.extract (k + 2) atCut).all
              ((fun x => decide (z.dual.leavesDown x)) ∘ dualSeg) =
              (xs.extract (k + 2) atCut).all (fun x => decide (z.leavesUp x)) :=
            congrArg _ (funext fun x => decide_eq_decide.mpr (leavesDown_dual z x))
          rw [hall]
        | down =>
          simp only [Dir.flip]
          have hall : (xs.extract (k + 2) atCut).all
              ((fun x => decide (z.dual.leavesUp x)) ∘ dualSeg) =
              (xs.extract (k + 2) atCut).all (fun x => decide (z.leavesDown x)) :=
            congrArg _ (funext fun x => decide_eq_decide.mpr (leavesUp_dual z x))
          rw [hall]

/-- `TrendFormingProspect` 蕴含去掉新高子句的 `TrendFormingNoNewHigh` 与切点合法界。 -/
theorem trendFormingNoNewHigh_of_trendFormingProspect {xs : List (Seg P)} {z : Center P}
    {d : Dir} {atCut : Nat} (h : TrendFormingProspect xs [z] d atCut = true) :
    TrendFormingNoNewHigh xs [z] d atCut = true := by
  unfold TrendFormingProspect at h
  unfold TrendFormingNoNewHigh
  cases hdep : z.departureIndex? d (xs.take atCut) with
  | none => simp [hdep] at h
  | some k =>
    simp only [hdep, Bool.and_eq_true] at h ⊢
    exact h.1

/-- `TrendFormingNoNewHigh` 在前缀延长下取值不变（只需 `atCut ≤ xs.length`）。 -/
theorem trendFormingNoNewHigh_prefix_eq {xs ys : List (Seg P)} (hpre : xs <+: ys)
    {z : Center P} {d : Dir} {atCut : Nat} (hle : atCut ≤ xs.length) :
    TrendFormingNoNewHigh ys [z] d atCut = TrendFormingNoNewHigh xs [z] d atCut := by
  have htake : ys.take atCut = xs.take atCut := by
    obtain ⟨r, rfl⟩ := hpre
    exact List.take_append_of_le_length hle
  have hext : ∀ k, ys.extract (k + 2) atCut = xs.extract (k + 2) atCut := fun k =>
    extract_prefix hpre hle
  have hylen : atCut ≤ ys.length := le_trans hle hpre.length_le
  unfold TrendFormingNoNewHigh
  dsimp only
  rw [htake]
  cases z.departureIndex? d (xs.take atCut) with
  | none => rfl
  | some k => simp [hext k, hle, hylen]

/-- `TrendFormingProspect` 在前缀延长下取值不变（只需 `atCut ≤ xs.length`）。 -/
theorem trendFormingProspect_prefix_eq {xs ys : List (Seg P)} (hpre : xs <+: ys)
    {z : Center P} {d : Dir} {atCut : Nat} (hle : atCut ≤ xs.length) :
    TrendFormingProspect ys [z] d atCut = TrendFormingProspect xs [z] d atCut := by
  have htake : ys.take atCut = xs.take atCut := by
    obtain ⟨r, rfl⟩ := hpre
    exact List.take_append_of_le_length hle
  have hext : ∀ k, ys.extract (k + 2) atCut = xs.extract (k + 2) atCut := fun k =>
    extract_prefix hpre hle
  have hylen : atCut ≤ ys.length := le_trans hle hpre.length_le
  unfold TrendFormingProspect
  dsimp only
  rw [htake]
  cases hdep : z.departureIndex? d (xs.take atCut) with
  | none => rfl
  | some k =>
    have hthird := (departureIndex?_eq_some_iff z d (xs.take atCut) k).mp hdep
    have hsh := thirdAt_imp_thirdShapeAt hthird
    have hklt : k < xs.length := by
      cases d with
      | up =>
        obtain ⟨_, _, _, hlk, _, _, _⟩ := (thirdShapeAt_up_iff z (xs.take atCut) k).mp hsh
        have h1 := (List.getElem?_eq_some_iff.mp hlk).1
        simp only [List.length_take] at h1
        omega
      | down =>
        obtain ⟨_, _, _, hlk, _, _, _⟩ := (thirdShapeAt_down_iff z (xs.take atCut) k).mp hsh
        have h1 := (List.getElem?_eq_some_iff.mp hlk).1
        simp only [List.length_take] at h1
        omega
    have hget : ys[k]? = xs[k]? := (getElem?_of_prefix hpre hklt).symm
    dsimp only
    rw [hext k, hget]
    simp [hle, hylen]

/-! ## 二、第三类离开自动锁定前枢窗口与后枢核分离（猜想 10 (a) 与 (c)-(a)） -/

/-- 辅助引理：若 `z.extract` 等于 `z.cover` 且 `z.stop ≤ ys.length`，则 `Center.window? ys z.start z.stop = some z`。 -/
theorem window?_of_extract_eq_cover {ys : List (Seg P)} {z : Center P}
    (hstop : z.stop ≤ ys.length) (hext : ys.extract z.start z.stop = z.cover) :
    Center.window? ys z.start z.stop = some z := by
  unfold Center.window?
  have hngt : ¬ (z.stop > ys.length) := by omega
  simp only [hngt, ↓reduceIte, hext, Center.cover, z.seed, ↓reduceDIte]
  rw [dite_eq_left z.extension]

/-- 辅助引理（任意段列）：`z.departureIndex? d (xs.take atCut) = some k` 且 `xs <+: ys` 时，
`z` 必是 `ys` 上的合法中枢窗口，且在 `ys` 上同样于 `k` 处确立同向第三类离开，紧后段不延伸 `z`。 -/
theorem departureIndex?_imp_window?_and_dep {xs ys : List (Seg P)} (hpre : xs <+: ys)
    {z : Center P} {d : Dir} {atCut k : Nat}
    (hdep : z.departureIndex? d (xs.take atCut) = some k) :
    Center.window? ys z.start z.stop = some z ∧
    z.departureIndex? d ys = some k ∧
    ∃ leave back, ys[k]? = some leave ∧ ys[k + 1]? = some back ∧
      (match d with
       | .up => z.thirdBuyEvent leave back
       | .down => z.thirdSellEvent leave back) := by
  have hpre_take : xs.take atCut <+: ys := (List.take_prefix atCut xs).trans hpre
  have hdepy : z.departureIndex? d ys = some k := departureIndex?_prefix hpre_take hdep
  have hthird := (departureIndex?_eq_some_iff z d ys k).mp hdepy
  have hsh := thirdAt_imp_thirdShapeAt hthird
  have hcl : z.cover.length = z.stop - z.start := by simp [Center.stop]
  have hstop_ge : z.start + 3 ≤ z.stop := by simp [Center.stop, Center.cover]
  cases d with
  | up =>
    obtain ⟨hext, leave, back, hlv, hbk, _, hbuy⟩ := (thirdShapeAt_up_iff z ys k).mp hsh
    have hcovlen := congrArg List.length hext
    simp only [List.extract, List.length_take, List.length_drop] at hcovlen
    have hstop_le : z.stop ≤ ys.length := by omega
    exact ⟨window?_of_extract_eq_cover hstop_le hext, hdepy, leave, back, hlv, hbk, hbuy⟩
  | down =>
    obtain ⟨hext, leave, back, hlv, hbk, _, hsell⟩ := (thirdShapeAt_down_iff z ys k).mp hsh
    have hcovlen := congrArg List.length hext
    simp only [List.extract, List.length_take, List.length_drop] at hcovlen
    have hstop_le : z.stop ≤ ys.length := by omega
    exact ⟨window?_of_extract_eq_cover hstop_le hext, hdepy, leave, back, hlv, hbk, hsell⟩

/-- 核心几何引理（上涨，共端交替 `Zigzag`）：
只要 `z` 在前缀 `xs.take atCut` 上确立向上第三类离开 `k`，在任意延长 `ys : Zigzag P` 上：
1. `k = z.stop - 1` 且 `z.start + 4 ≤ z.stop`；
2. 离开后首个成核点 `n = firstSeedFrom ys (k + 1)` 必为 `k + 1` 或 `k + 2`；
3. 对任意后枢窗口 `Center.window? ys n m = some next`，必有 `gapUp z.core next.core`
   （核严格上移），且后枢首段下沿精确等于第三类回试段低点 `next.a.range.lo = back.range.lo`。 -/
theorem zigzag_departure_up_next_geometry (ys : Zigzag P) {xs : List (Seg P)}
    (hpre : xs <+: ys.toAltSeq.items) {z : Center P} {atCut k n m : Nat} {next : Center P}
    (hdep : z.departureIndex? .up (xs.take atCut) = some k)
    (hfn : firstSeedFrom ys.toAltSeq.items (k + 1) = some n)
    (hwn : Center.window? ys.toAltSeq.items n m = some next) :
    k = z.stop - 1 ∧
    z.start + 4 ≤ z.stop ∧
    (n = k + 1 ∨ n = k + 2) ∧
    gapUp z.core next.core ∧
    ∃ leave back,
      ys.toAltSeq.items[k]? = some leave ∧
      ys.toAltSeq.items[k + 1]? = some back ∧
      z.thirdBuyEvent leave back ∧
      next.a.range.lo = back.range.lo := by
  obtain ⟨hwz, hdepy, leave, back, hlv, hbk, hbuy⟩ :=
    departureIndex?_imp_window?_and_dep hpre hdep
  obtain ⟨hk_eq, hge4⟩ := zigzag_departureIndex?_eq_stop_sub_one ys hwz hdepy
  have hk1 : k + 1 = z.stop := by omega
  have hfn' : firstSeedFrom ys.toAltSeq.items z.stop = some n := by rwa [← hk1]
  have hbk' : ys.toAltSeq.items[z.stop]? = some back := by rwa [← hk1]
  obtain ⟨hgap, _⟩ := zigzag_next_seed_after_leavesUp ys hwz hbk' hbuy.2.2 hfn' hwn
  have hn_mem : n = k + 1 ∨ n = k + 2 := by
    rcases zigzag_firstSeedFrom_le_succ ys hfn with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hna_lo : next.a.range.lo = back.range.lo := by
    have hna_eq := window?_a_eq hwn
    have hbk_lt : k + 1 < ys.toAltSeq.items.length := (List.getElem?_eq_some_iff.mp hbk).1
    have hbk_val : ys.toAltSeq.items[k + 1]'hbk_lt = back := by
      rw [List.getElem?_eq_getElem hbk_lt] at hbk
      exact Option.some.inj hbk
    rcases hn_mem with rfl | rfl
    · rw [hna_eq, hbk_val]
    · have hk2_lt : k + 2 < ys.toAltSeq.items.length := by
        have := (window?_info hwn).2.2.1
        have := (window?_info hwn).2.2.2.1
        omega
      have hja := zigzag_joinedAltPair ys (i := k + 1) hk2_lt
      have hd_bk : back.dir = .down := hbuy.2.1
      have hd_k2 : (ys.toAltSeq.items[k + 2]'hk2_lt).dir = .up := by
        cases hd : (ys.toAltSeq.items[k + 2]'hk2_lt).dir with
        | up => rfl
        | down =>
          have hne := hja.1
          rw [hbk_val, hd_bk] at hne
          exact False.elim (hne (by simpa using hd.symm))
      have hjoin : back.zigEnd = (ys.toAltSeq.items[k + 2]'hk2_lt).zigStart := by
        simpa [hbk_val] using hja.2
      rw [hna_eq]
      simpa [Seg.zigEnd, Seg.zigStart, hd_bk, hd_k2] using hjoin.symm
  exact ⟨hk_eq, hge4, hn_mem, hgap, leave, back, hlv, hbk, hbuy, hna_lo⟩

/-- 辅助引理：只要 `gapUp a.core b.core`，相对位置 `relPos a b` 只取 `.separatedUp` 或 `.expansionUp`。 -/
theorem relPos_up_of_core_gapUp {a b : CoreHull P} (h : gapUp a.core b.core) :
    relPos a b = .separatedUp ∨ relPos a b = .expansionUp := by
  by_cases hhu : gapUp a.hull b.hull
  · exact Or.inl (relPos_eq_of_holds hhu)
  · exact Or.inr (relPos_eq_of_holds (k := .expansionUp) ⟨h, hhu⟩)

/-- 辅助引理：只要 `gapDown a.core b.core`，相对位置 `relPos a b` 只取 `.separatedDown` 或 `.expansionDown`。 -/
theorem relPos_down_of_core_gapDown {a b : CoreHull P} (h : gapDown a.core b.core) :
    relPos a b = .separatedDown ∨ relPos a b = .expansionDown := by
  by_cases hhd : gapDown a.hull b.hull
  · exact Or.inl (relPos_eq_of_holds hhd)
  · exact Or.inr (relPos_eq_of_holds (k := .expansionDown) ⟨h, hhd⟩)

/-- **最弱前提二分定理（上涨，仅需第三类离开）**：
在 `ys : Zigzag P` 上，只要前缀确立向上第三类离开 `z.departureIndex? .up (xs.take atCut) = some k`，
离开后首个成核后枢的任意窗口 `next` 与 `z` 的相对位置（无论读 `zZone` 还是 `zone`）
只能是 `.separatedUp` 或 `.expansionUp`。 -/
theorem zigzag_departure_up_outcomes (ys : Zigzag P) {xs : List (Seg P)}
    (hpre : xs <+: ys.toAltSeq.items) {z : Center P} {atCut k n m : Nat} {next : Center P}
    (hdep : z.departureIndex? .up (xs.take atCut) = some k)
    (hfn : firstSeedFrom ys.toAltSeq.items (k + 1) = some n)
    (hwn : Center.window? ys.toAltSeq.items n m = some next) :
    (relPos z.zZone next.zZone = .separatedUp ∨ relPos z.zZone next.zZone = .expansionUp) ∧
    (relPos z.zone next.zone = .separatedUp ∨ relPos z.zone next.zone = .expansionUp) := by
  obtain ⟨_, _, _, hgap, _⟩ := zigzag_departure_up_next_geometry ys hpre hdep hfn hwn
  have hzc : gapUp z.zZone.core next.zZone.core := by rwa [zZone_core, zZone_core]
  have hfc : gapUp z.zone.core next.zone.core := by rwa [zone_core, zone_core]
  exact ⟨relPos_up_of_core_gapUp hzc, relPos_up_of_core_gapUp hfc⟩

/-- **最弱前提二分定理（下跌对偶，经 `dualZigzag` 导出）**：
在 `ys : Zigzag P` 上，只要前缀确立向下第三类离开 `z.departureIndex? .down (xs.take atCut) = some k`，
离开后首个成核后枢的任意窗口 `next` 与 `z` 的相对位置只能是 `.separatedDown` 或 `.expansionDown`。 -/
theorem zigzag_departure_down_outcomes (ys : Zigzag P) {xs : List (Seg P)}
    (hpre : xs <+: ys.toAltSeq.items) {z : Center P} {atCut k n m : Nat} {next : Center P}
    (hdep : z.departureIndex? .down (xs.take atCut) = some k)
    (hfn : firstSeedFrom ys.toAltSeq.items (k + 1) = some n)
    (hwn : Center.window? ys.toAltSeq.items n m = some next) :
    (relPos z.zZone next.zZone = .separatedDown ∨ relPos z.zZone next.zZone = .expansionDown) ∧
    (relPos z.zone next.zone = .separatedDown ∨ relPos z.zone next.zone = .expansionDown) := by
  have hpre' : xs.map dualSeg <+: (dualZigzag ys).toAltSeq.items := by
    obtain ⟨r, hr⟩ := hpre
    exact ⟨r.map dualSeg, by change (xs.map dualSeg) ++ r.map dualSeg = ys.toAltSeq.items.map dualSeg; rw [← List.map_append, hr]⟩
  have hdep' : z.dual.departureIndex? .up ((xs.map dualSeg).take atCut) = some k := by
    rw [take_map, departureIndex?_dual]; exact hdep
  have hfn' : firstSeedFrom (dualZigzag ys).toAltSeq.items (k + 1) = some n := by
    change firstSeedFrom (ys.toAltSeq.items.map dualSeg) (k + 1) = some n
    rw [firstSeedFrom_dual]; exact hfn
  have hwn' : Center.window? (dualZigzag ys).toAltSeq.items n m = some next.dual := by
    change Center.window? (ys.toAltSeq.items.map dualSeg) n m = some next.dual
    rw [window?_dual, hwn]; rfl
  obtain ⟨hz, hf⟩ := zigzag_departure_up_outcomes (dualZigzag ys) hpre' hdep' hfn' hwn'
  have hrz : relPos z.dual.zZone next.dual.zZone = relPosSwap (relPos z.zZone next.zZone) := by
    have hz1 := zZone_dual z
    have hz2 := zZone_dual next
    exact relPos_of_dualBar (congrArg CoreHull.core hz1) (congrArg CoreHull.hull hz1)
      (congrArg CoreHull.core hz2) (congrArg CoreHull.hull hz2)
  have hrf : relPos z.dual.zone next.dual.zone = relPosSwap (relPos z.zone next.zone) := by
    have hf1 := zone_dual z
    have hf2 := zone_dual next
    exact relPos_of_dualBar (congrArg CoreHull.core hf1) (congrArg CoreHull.hull hf1)
      (congrArg CoreHull.core hf2) (congrArg CoreHull.hull hf2)
  rw [hrz] at hz
  rw [hrf] at hf
  constructor
  · cases h : relPos z.zZone next.zZone <;> simp [h, relPosSwap] at hz ⊢
  · cases h : relPos z.zone next.zone <;> simp [h, relPosSwap] at hf ⊢

/-- **猜想 10 (a) 主定理（上涨）**：
`TrendFormingProspect xs [z] .up atCut = true` 时，必存在唯一离开下标 `k`，且在任意延长 `ys : Zigzag P` 上，
离开后首个成核后枢的任意窗口 `next` 与 `z` 的教义外缘 `relPos` 只能是 `.separatedUp` 或 `.expansionUp`
（绝不会是 `.coresOverlap`、`.separatedDown`、`.expansionDown`）。 -/
theorem zigzag_trendFormingProspect_up_outcomes (ys : Zigzag P) {xs : List (Seg P)}
    (hpre : xs <+: ys.toAltSeq.items) {z : Center P} {atCut : Nat}
    (htfp : TrendFormingProspect xs [z] .up atCut = true) :
    ∃ k, z.departureIndex? .up (xs.take atCut) = some k ∧
      ∀ {n m : Nat} {next : Center P},
        firstSeedFrom ys.toAltSeq.items (k + 1) = some n →
        Center.window? ys.toAltSeq.items n m = some next →
        relPos z.zZone next.zZone = .separatedUp ∨ relPos z.zZone next.zZone = .expansionUp := by
  unfold TrendFormingProspect at htfp
  cases hdep : z.departureIndex? .up (xs.take atCut) with
  | none => simp [hdep] at htfp
  | some k =>
    exact ⟨k, rfl, fun hfn hwn => (zigzag_departure_up_outcomes ys hpre hdep hfn hwn).1⟩

/-- **猜想 10 (a) 主定理（下跌对偶）**：
`TrendFormingProspect xs [z] .down atCut = true` 时，必存在唯一离开下标 `k`，且在任意延长 `ys : Zigzag P` 上，
离开后首个成核后枢的任意窗口 `next` 与 `z` 的教义外缘 `relPos` 只能是 `.separatedDown` 或 `.expansionDown`。 -/
theorem zigzag_trendFormingProspect_down_outcomes (ys : Zigzag P) {xs : List (Seg P)}
    (hpre : xs <+: ys.toAltSeq.items) {z : Center P} {atCut : Nat}
    (htfp : TrendFormingProspect xs [z] .down atCut = true) :
    ∃ k, z.departureIndex? .down (xs.take atCut) = some k ∧
      ∀ {n m : Nat} {next : Center P},
        firstSeedFrom ys.toAltSeq.items (k + 1) = some n →
        Center.window? ys.toAltSeq.items n m = some next →
        relPos z.zZone next.zZone = .separatedDown ∨ relPos z.zZone next.zZone = .expansionDown := by
  unfold TrendFormingProspect at htfp
  cases hdep : z.departureIndex? .down (xs.take atCut) with
  | none => simp [hdep] at htfp
  | some k =>
    exact ⟨k, rfl, fun hfn hwn => (zigzag_departure_down_outcomes ys hpre hdep hfn hwn).1⟩

/-- **猜想 10 (c)-(a) 主定理（上涨，去掉新高子句）**：
去掉「创出离开段新高」子句后，`TrendFormingNoNewHigh` 仍给出完全相同的二结局分类。 -/
theorem zigzag_trendFormingNoNewHigh_up_outcomes (ys : Zigzag P) {xs : List (Seg P)}
    (hpre : xs <+: ys.toAltSeq.items) {z : Center P} {atCut : Nat}
    (hno : TrendFormingNoNewHigh xs [z] .up atCut = true) :
    ∃ k, z.departureIndex? .up (xs.take atCut) = some k ∧
      ∀ {n m : Nat} {next : Center P},
        firstSeedFrom ys.toAltSeq.items (k + 1) = some n →
        Center.window? ys.toAltSeq.items n m = some next →
        relPos z.zZone next.zZone = .separatedUp ∨ relPos z.zZone next.zZone = .expansionUp := by
  unfold TrendFormingNoNewHigh at hno
  cases hdep : z.departureIndex? .up (xs.take atCut) with
  | none => simp [hdep] at hno
  | some k =>
    exact ⟨k, rfl, fun hfn hwn => (zigzag_departure_up_outcomes ys hpre hdep hfn hwn).1⟩

/-- **猜想 10 (c)-(a) 主定理（下跌对偶，去掉新高子句）**：
去掉「创出离开段新低」子句后，`TrendFormingNoNewHigh` 仍给出完全相同的下跌二结局分类。 -/
theorem zigzag_trendFormingNoNewHigh_down_outcomes (ys : Zigzag P) {xs : List (Seg P)}
    (hpre : xs <+: ys.toAltSeq.items) {z : Center P} {atCut : Nat}
    (hno : TrendFormingNoNewHigh xs [z] .down atCut = true) :
    ∃ k, z.departureIndex? .down (xs.take atCut) = some k ∧
      ∀ {n m : Nat} {next : Center P},
        firstSeedFrom ys.toAltSeq.items (k + 1) = some n →
        Center.window? ys.toAltSeq.items n m = some next →
        relPos z.zZone next.zZone = .separatedDown ∨ relPos z.zZone next.zZone = .expansionDown := by
  unfold TrendFormingNoNewHigh at hno
  cases hdep : z.departureIndex? .down (xs.take atCut) with
  | none => simp [hdep] at hno
  | some k =>
    exact ⟨k, rfl, fun hfn hwn => (zigzag_departure_down_outcomes ys hpre hdep hfn hwn).1⟩

/-! ## 三、猜想 10 (b) 修正保护价位定理、精确充要刻画与结构锁定 -/

/-- **精确充要刻画（上涨）**：
`relPos z.zZone next.zZone = .separatedUp` 当且仅当后枢的每一条 Z 段都严格高于 `GG = z.zZone.hull.hi`。 -/
theorem relPos_separatedUp_iff_forall_zSegs_gt (z next : Center P) :
    relPos z.zZone next.zZone = .separatedUp ↔
      ∀ s ∈ next.zSegs, z.zZone.hull.hi < s.range.lo := by
  rw [relPos_separatedUp_iff]
  constructor
  · intro h s hs
    exact lt_of_lt_of_le h (zZone_hull_contains_zSegs next s hs).1
  · intro hall
    rw [zZone_hull_eq next]
    obtain ⟨b, hb, hlo⟩ := hullInterval_lo_attained next.core (next.zSegs.map (·.range))
    rw [hlo]
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact lt_of_lt_of_le (hall next.a (a_mem_zSegs next)) (seed_contains_core next).1.1
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hb'
      exact hall s hs

/-- **精确充要刻画（下跌对偶）**：
`relPos z.zZone next.zZone = .separatedDown` 当且仅当后枢的每一条 Z 段都严格低于 `DD = z.zZone.hull.lo`。 -/
theorem relPos_separatedDown_iff_forall_zSegs_lt (z next : Center P) :
    relPos z.zZone next.zZone = .separatedDown ↔
      ∀ s ∈ next.zSegs, s.range.hi < z.zZone.hull.lo := by
  have h := relPos_separatedUp_iff_forall_zSegs_gt z.dual next.dual
  have hrz : relPos z.dual.zZone next.dual.zZone = relPosSwap (relPos z.zZone next.zZone) := by
    have hz1 := zZone_dual z
    have hz2 := zZone_dual next
    exact relPos_of_dualBar (congrArg CoreHull.core hz1) (congrArg CoreHull.hull hz1)
      (congrArg CoreHull.core hz2) (congrArg CoreHull.hull hz2)
  rw [hrz] at h
  have hswap : relPosSwap (relPos z.zZone next.zZone) = .separatedUp ↔
      relPos z.zZone next.zZone = .separatedDown := by
    cases relPos z.zZone next.zZone <;> simp [relPosSwap]
  rw [hswap] at h
  rw [h]
  constructor
  · intro hall s hs
    have hs' : dualSeg s ∈ next.dual.zSegs := by
      rw [zSegs_dual]; exact List.mem_map_of_mem hs
    have hlt := hall (dualSeg s) hs'
    have hhi : z.dual.zZone.hull.hi = OrderDual.toDual z.zZone.hull.lo := by
      rw [zZone_dual]; rfl
    rw [hhi] at hlt
    exact OrderDual.toDual_lt_toDual.mp hlt
  · intro hall s' hs'
    rw [zSegs_dual] at hs'
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
    have hhi : z.dual.zZone.hull.hi = OrderDual.toDual z.zZone.hull.lo := by
      rw [zZone_dual]; rfl
    rw [hhi]
    exact OrderDual.toDual_lt_toDual.mpr (hall s hs)

/-- **猜想 10 (b) 修正主定理（上涨，任意段列 `List (Seg P)`，不依赖 `Zigzag` 也不依赖新高子句）**：
只要从离开后回试段 `k + 1` 起所有段均严格高于 `GG = z.zZone.hull.hi`，
则离开后首个成核后枢的任意窗口 `next` 必满足 `relPos z.zZone next.zZone = .separatedUp`。 -/
theorem post_departure_above_GG_separatedUp {ys : List (Seg P)}
    {z next : Center P} {k n m : Nat}
    (hfn : firstSeedFrom ys (k + 1) = some n)
    (hwn : Center.window? ys n m = some next)
    (hguard : ∀ t, k + 1 ≤ t → ∀ s, ys[t]? = some s → z.zZone.hull.hi < s.range.lo) :
    relPos z.zZone next.zZone = .separatedUp := by
  rw [relPos_separatedUp_iff_forall_zSegs_gt]
  have hkn : k + 1 ≤ n := (firstSeedFrom_info hfn).1
  obtain ⟨_, _, _, hle, hext⟩ := window?_info hwn
  intro s hs
  have hmem_cov : s ∈ next.cover := (mem_zSegs_iff next s).mp hs |>.1
  rw [← hext, List.extract_eq_take_drop] at hmem_cov
  rw [List.mem_iff_getElem] at hmem_cov
  obtain ⟨idx, hidx, rfl⟩ := hmem_cov
  simp only [List.length_take, List.length_drop] at hidx
  have hlt : n + idx < ys.length := by omega
  have hget : ys[n + idx]? = some (((ys.drop n).take (m - n))[idx]'
      (by simp [List.length_take, List.length_drop]; omega)) := by
    simp [List.getElem_take, List.getElem_drop, List.getElem?_eq_getElem hlt]
  exact hguard (n + idx) (by omega) _ hget

/-- **猜想 10 (b) 修正主定理（下跌对偶，任意段列 `List (Seg P)`）**：
只要从离开后回试段 `k + 1` 起所有段均严格低于 `DD = z.zZone.hull.lo`，
则离开后首个成核后枢的任意窗口 `next` 必满足 `relPos z.zZone next.zZone = .separatedDown`。 -/
theorem post_departure_below_DD_separatedDown {ys : List (Seg P)}
    {z next : Center P} {k n m : Nat}
    (hfn : firstSeedFrom ys (k + 1) = some n)
    (hwn : Center.window? ys n m = some next)
    (hguard : ∀ t, k + 1 ≤ t → ∀ s, ys[t]? = some s → s.range.hi < z.zZone.hull.lo) :
    relPos z.zZone next.zZone = .separatedDown := by
  rw [relPos_separatedDown_iff_forall_zSegs_lt]
  have hkn : k + 1 ≤ n := (firstSeedFrom_info hfn).1
  obtain ⟨_, _, _, hle, hext⟩ := window?_info hwn
  intro s hs
  have hmem_cov : s ∈ next.cover := (mem_zSegs_iff next s).mp hs |>.1
  rw [← hext, List.extract_eq_take_drop] at hmem_cov
  rw [List.mem_iff_getElem] at hmem_cov
  obtain ⟨idx, hidx, rfl⟩ := hmem_cov
  simp only [List.length_take, List.length_drop] at hidx
  have hlt : n + idx < ys.length := by omega
  have hget : ys[n + idx]? = some (((ys.drop n).take (m - n))[idx]'
      (by simp [List.length_take, List.length_drop]; omega)) := by
    simp [List.getElem_take, List.getElem_drop, List.getElem?_eq_getElem hlt]
  exact hguard (n + idx) (by omega) _ hget

/-- **最早触发切点 `atCut = k + 3` 的补救保护定理（上涨，`Zigzag`）**：
在 `atCut = k + 3`（刚出现首条顺向推进段）时，若回试段 `ys[k + 1]` 严格高于 `GG` 且 `atCut` 之后全部段严格高于 `GG`，
因 `ys[k + 2]` 与回试段共端且向上，自动满足从 `k + 1` 起全部段严格高于 `GG`，从而首个后枢必为 `.separatedUp`。 -/
theorem zigzag_earliest_cut_guard_GG_separatedUp (ys : Zigzag P) {xs : List (Seg P)}
    (hpre : xs <+: ys.toAltSeq.items) {z next : Center P} {k n m : Nat} {back : Seg P}
    (hdep : z.departureIndex? .up (xs.take (k + 3)) = some k)
    (hbk : ys.toAltSeq.items[k + 1]? = some back)
    (hbk_gt : z.zZone.hull.hi < back.range.lo)
    (hafter : ∀ t, k + 3 ≤ t → ∀ s, ys.toAltSeq.items[t]? = some s → z.zZone.hull.hi < s.range.lo)
    (hfn : firstSeedFrom ys.toAltSeq.items (k + 1) = some n)
    (hwn : Center.window? ys.toAltSeq.items n m = some next) :
    relPos z.zZone next.zZone = .separatedUp := by
  obtain ⟨_, _, _, _, _, back', _, hbk', hbuy, _⟩ :=
    zigzag_departure_up_next_geometry ys hpre hdep hfn hwn
  rw [hbk] at hbk'
  injection hbk' with hbeq
  subst hbeq
  apply post_departure_above_GG_separatedUp hfn hwn
  intro t ht s hs
  by_cases h1 : t = k + 1
  · subst h1
    rw [hbk] at hs
    cases hs
    exact hbk_gt
  · by_cases h2 : t = k + 2
    · subst h2
      have hk2_lt : k + 2 < ys.toAltSeq.items.length := (List.getElem?_eq_some_iff.mp hs).1
      have hja := zigzag_joinedAltPair ys (i := k + 1) hk2_lt
      have hbk_val : ys.toAltSeq.items[k + 1]'(by omega) = back := by
        rw [List.getElem?_eq_getElem (by omega)] at hbk
        exact Option.some.inj hbk
      have hs_val : ys.toAltSeq.items[k + 2]'hk2_lt = s := by
        rw [List.getElem?_eq_getElem hk2_lt] at hs
        exact Option.some.inj hs
      have hd_bk : back.dir = .down := hbuy.2.1
      have hd_s : s.dir = .up := by
        cases hd : s.dir with
        | up => rfl
        | down =>
          have hne := hja.1
          rw [hbk_val, hs_val, hd_bk, hd] at hne
          exact False.elim (hne rfl)
      have hjoin : back.zigEnd = s.zigStart := by
        simpa [hbk_val, hs_val] using hja.2
      have hlo : s.range.lo = back.range.lo := by
        simpa [Seg.zigEnd, Seg.zigStart, hd_bk, hd_s] using hjoin.symm
      rwa [hlo]
    · exact hafter t (by omega) s hs

/-- **最早触发切点 `atCut = k + 3` 的补救保护定理（下跌对偶，`Zigzag`）**：
在 `atCut = k + 3` 时，若回试段 `ys[k + 1]` 严格低于 `DD` 且 `atCut` 之后全部段严格低于 `DD`，
则首个后枢的任意窗口必为 `.separatedDown`。 -/
theorem zigzag_earliest_cut_guard_DD_separatedDown (ys : Zigzag P) {xs : List (Seg P)}
    (hpre : xs <+: ys.toAltSeq.items) {z next : Center P} {k n m : Nat} {back : Seg P}
    (hdep : z.departureIndex? .down (xs.take (k + 3)) = some k)
    (hbk : ys.toAltSeq.items[k + 1]? = some back)
    (hbk_lt : back.range.hi < z.zZone.hull.lo)
    (hafter : ∀ t, k + 3 ≤ t → ∀ s, ys.toAltSeq.items[t]? = some s → s.range.hi < z.zZone.hull.lo)
    (hfn : firstSeedFrom ys.toAltSeq.items (k + 1) = some n)
    (hwn : Center.window? ys.toAltSeq.items n m = some next) :
    relPos z.zZone next.zZone = .separatedDown := by
  have hpre' : xs.map dualSeg <+: (dualZigzag ys).toAltSeq.items := by
    obtain ⟨r, hr⟩ := hpre
    exact ⟨r.map dualSeg, by change (xs.map dualSeg) ++ r.map dualSeg = ys.toAltSeq.items.map dualSeg; rw [← List.map_append, hr]⟩
  have hdep' : z.dual.departureIndex? .up ((xs.map dualSeg).take (k + 3)) = some k := by
    rw [take_map, departureIndex?_dual]; exact hdep
  have hbk' : (dualZigzag ys).toAltSeq.items[k + 1]? = some (dualSeg back) := by
    change (ys.toAltSeq.items.map dualSeg)[k + 1]? = some (dualSeg back)
    rw [List.getElem?_map, hbk]; rfl
  have hhi : z.dual.zZone.hull.hi = OrderDual.toDual z.zZone.hull.lo := by
    rw [zZone_dual]; rfl
  have hbk_gt' : z.dual.zZone.hull.hi < (dualSeg back).range.lo := by
    rw [hhi]; exact OrderDual.toDual_lt_toDual.mpr hbk_lt
  have hafter' : ∀ t, k + 3 ≤ t → ∀ s', (dualZigzag ys).toAltSeq.items[t]? = some s' →
      z.dual.zZone.hull.hi < s'.range.lo := by
    intro t ht s' hs'
    change (ys.toAltSeq.items.map dualSeg)[t]? = some s' at hs'
    rw [List.getElem?_map] at hs'
    cases hst : ys.toAltSeq.items[t]? with
    | none => simp [hst] at hs'
    | some s =>
      rw [hst] at hs'
      simp only [Option.map_some, Option.some.injEq] at hs'
      subst hs'
      rw [hhi]
      exact OrderDual.toDual_lt_toDual.mpr (hafter t ht s hst)
  have hfn' : firstSeedFrom (dualZigzag ys).toAltSeq.items (k + 1) = some n := by
    change firstSeedFrom (ys.toAltSeq.items.map dualSeg) (k + 1) = some n
    rw [firstSeedFrom_dual]; exact hfn
  have hwn' : Center.window? (dualZigzag ys).toAltSeq.items n m = some next.dual := by
    change Center.window? (ys.toAltSeq.items.map dualSeg) n m = some next.dual
    rw [window?_dual, hwn]; rfl
  have hsep := zigzag_earliest_cut_guard_GG_separatedUp
    (dualZigzag ys) hpre' hdep' hbk' hbk_gt' hafter' hfn' hwn'
  have hrz : relPos z.dual.zZone next.dual.zZone = relPosSwap (relPos z.zZone next.zZone) := by
    have hz1 := zZone_dual z
    have hz2 := zZone_dual next
    exact relPos_of_dualBar (congrArg CoreHull.core hz1) (congrArg CoreHull.hull hz1)
      (congrArg CoreHull.core hz2) (congrArg CoreHull.hull hz2)
  rw [hrz] at hsep
  cases h : relPos z.zZone next.zZone <;> simp [h, relPosSwap] at hsep ⊢

/-- **结构锁定定理一（上涨，回试段触及或穿入 GG 即锁死扩张）**：
在 `ys : Zigzag P` 上，只要 `back = ys[k + 1]` 满足 `back.range.lo ≤ GG`，
无论 `atCut` 之后价格涨得多高，离开后首个成核后枢的任意窗口 `next` 必为 `.expansionUp`（绝不能 `.separatedUp`）。 -/
theorem zigzag_back_le_GG_forces_expansionUp (ys : Zigzag P) {xs : List (Seg P)}
    (hpre : xs <+: ys.toAltSeq.items) {z next : Center P} {atCut k n m : Nat} {back : Seg P}
    (hdep : z.departureIndex? .up (xs.take atCut) = some k)
    (hbk : ys.toAltSeq.items[k + 1]? = some back)
    (hble : back.range.lo ≤ z.zZone.hull.hi)
    (hfn : firstSeedFrom ys.toAltSeq.items (k + 1) = some n)
    (hwn : Center.window? ys.toAltSeq.items n m = some next) :
    relPos z.zZone next.zZone = .expansionUp := by
  obtain ⟨_, _, _, hgap, _, back', _, hbk', _, hna_lo⟩ :=
    zigzag_departure_up_next_geometry ys hpre hdep hfn hwn
  rw [hbk] at hbk'
  injection hbk' with hbeq
  subst hbeq
  have hnot_sep : ¬ gapUp z.zZone.hull next.zZone.hull := by
    intro hg
    have hna_in := (zZone_hull_contains_zSegs next next.a (a_mem_zSegs next)).1
    exact not_lt_of_ge (le_trans hna_in (hna_lo ▸ hble)) hg
  have hzc : gapUp z.zZone.core next.zZone.core := by rwa [zZone_core, zZone_core]
  exact relPos_eq_of_holds (k := .expansionUp) ⟨hzc, hnot_sep⟩

/-- **结构锁定定理一（下跌对偶，回试段触及或穿入 DD 即锁死下跌扩张）**。 -/
theorem zigzag_back_ge_DD_forces_expansionDown (ys : Zigzag P) {xs : List (Seg P)}
    (hpre : xs <+: ys.toAltSeq.items) {z next : Center P} {atCut k n m : Nat} {back : Seg P}
    (hdep : z.departureIndex? .down (xs.take atCut) = some k)
    (hbk : ys.toAltSeq.items[k + 1]? = some back)
    (hbge : z.zZone.hull.lo ≤ back.range.hi)
    (hfn : firstSeedFrom ys.toAltSeq.items (k + 1) = some n)
    (hwn : Center.window? ys.toAltSeq.items n m = some next) :
    relPos z.zZone next.zZone = .expansionDown := by
  have hpre' : xs.map dualSeg <+: (dualZigzag ys).toAltSeq.items := by
    obtain ⟨r, hr⟩ := hpre
    exact ⟨r.map dualSeg, by change (xs.map dualSeg) ++ r.map dualSeg = ys.toAltSeq.items.map dualSeg; rw [← List.map_append, hr]⟩
  have hdep' : z.dual.departureIndex? .up ((xs.map dualSeg).take atCut) = some k := by
    rw [take_map, departureIndex?_dual]; exact hdep
  have hbk' : (dualZigzag ys).toAltSeq.items[k + 1]? = some (dualSeg back) := by
    change (ys.toAltSeq.items.map dualSeg)[k + 1]? = some (dualSeg back)
    rw [List.getElem?_map, hbk]; rfl
  have hble' : (dualSeg back).range.lo ≤ z.dual.zZone.hull.hi := by
    have hhi : z.dual.zZone.hull.hi = OrderDual.toDual z.zZone.hull.lo := by
      rw [zZone_dual]; rfl
    rw [hhi]
    exact OrderDual.toDual_le_toDual.mpr hbge
  have hfn' : firstSeedFrom (dualZigzag ys).toAltSeq.items (k + 1) = some n := by
    change firstSeedFrom (ys.toAltSeq.items.map dualSeg) (k + 1) = some n
    rw [firstSeedFrom_dual]; exact hfn
  have hwn' : Center.window? (dualZigzag ys).toAltSeq.items n m = some next.dual := by
    change Center.window? (ys.toAltSeq.items.map dualSeg) n m = some next.dual
    rw [window?_dual, hwn]; rfl
  have hexp := zigzag_back_le_GG_forces_expansionUp (dualZigzag ys) hpre' hdep' hbk' hble' hfn' hwn'
  have hrz : relPos z.dual.zZone next.dual.zZone = relPosSwap (relPos z.zZone next.zZone) := by
    have hz1 := zZone_dual z
    have hz2 := zZone_dual next
    exact relPos_of_dualBar (congrArg CoreHull.core hz1) (congrArg CoreHull.hull hz1)
      (congrArg CoreHull.core hz2) (congrArg CoreHull.hull hz2)
  rw [hrz] at hexp
  cases h : relPos z.zZone next.zZone <;> simp [h, relPosSwap] at hexp ⊢

/-- **结构锁定定理二（奇数长前枢必扩张，上涨）**：
在 `ys : Zigzag P` 上，若前枢长度 `z.cover.length` 为奇数（5、7、9 等），
则即使 `TrendFormingProspect` 为真，离开后首个成核后枢也必为 `.expansionUp`（永不能 `.separatedUp`）。 -/
theorem zigzag_odd_center_departure_up_forces_expansionUp (ys : Zigzag P) {xs : List (Seg P)}
    (hpre : xs <+: ys.toAltSeq.items) {z next : Center P} {atCut k n m : Nat}
    (hdep : z.departureIndex? .up (xs.take atCut) = some k)
    (hodd : z.cover.length % 2 = 1)
    (hfn : firstSeedFrom ys.toAltSeq.items (k + 1) = some n)
    (hwn : Center.window? ys.toAltSeq.items n m = some next) :
    relPos z.zZone next.zZone = .expansionUp := by
  obtain ⟨hwz, hdepy, leave, back, hlv, hbk, hbuy⟩ :=
    departureIndex?_imp_window?_and_dep hpre hdep
  obtain ⟨hk_eq, _⟩ := zigzag_departureIndex?_eq_stop_sub_one ys hwz hdepy
  have hlen : z.stop - z.start = z.cover.length := by simp [Center.stop]
  have hodd' : (z.stop - z.start) % 2 = 1 := by omega
  obtain ⟨sPrev, hprev, _, hzhull⟩ := altSeq_last_mem_zSegs_of_odd ys.toAltSeq hwz hodd'
  rw [← hk_eq, hlv] at hprev
  injection hprev with hleq
  subst hleq
  have hbk_lt : k + 1 < ys.toAltSeq.items.length := (List.getElem?_eq_some_iff.mp hbk).1
  have hja := zigzag_joinedAltPair ys (i := k) hbk_lt
  have hlv_val : ys.toAltSeq.items[k]'(by omega) = leave := by
    rw [List.getElem?_eq_getElem (by omega)] at hlv; exact Option.some.inj hlv
  have hbk_val : ys.toAltSeq.items[k + 1]'hbk_lt = back := by
    rw [List.getElem?_eq_getElem hbk_lt] at hbk; exact Option.some.inj hbk
  have hd_bk : back.dir = .down := hbuy.2.1
  have hd_lv : leave.dir = .up := by
    cases hd : leave.dir with
    | up => rfl
    | down =>
      have hne := hja.1
      rw [hlv_val, hbk_val, hd, hd_bk] at hne
      exact False.elim (hne rfl)
  have hpeak : leave.range.hi = back.range.hi := by
    have hj := hja.2
    rw [hlv_val, hbk_val] at hj
    simpa [Seg.zigEnd, Seg.zigStart, hd_lv, hd_bk] using hj
  have hble : back.range.lo ≤ z.zZone.hull.hi :=
    le_trans back.range.ordered (hpeak ▸ hzhull.2)
  exact zigzag_back_le_GG_forces_expansionUp ys hpre hdep hbk hble hfn hwn

/-- **结构锁定定理二（下跌对偶，奇数长前枢必下跌扩张）**。 -/
theorem zigzag_odd_center_departure_down_forces_expansionDown (ys : Zigzag P) {xs : List (Seg P)}
    (hpre : xs <+: ys.toAltSeq.items) {z next : Center P} {atCut k n m : Nat}
    (hdep : z.departureIndex? .down (xs.take atCut) = some k)
    (hodd : z.cover.length % 2 = 1)
    (hfn : firstSeedFrom ys.toAltSeq.items (k + 1) = some n)
    (hwn : Center.window? ys.toAltSeq.items n m = some next) :
    relPos z.zZone next.zZone = .expansionDown := by
  have hpre' : xs.map dualSeg <+: (dualZigzag ys).toAltSeq.items := by
    obtain ⟨r, hr⟩ := hpre
    exact ⟨r.map dualSeg, by change (xs.map dualSeg) ++ r.map dualSeg = ys.toAltSeq.items.map dualSeg; rw [← List.map_append, hr]⟩
  have hdep' : z.dual.departureIndex? .up ((xs.map dualSeg).take atCut) = some k := by
    rw [take_map, departureIndex?_dual]; exact hdep
  have hodd' : z.dual.cover.length % 2 = 1 := by
    simpa [dual_cover] using hodd
  have hfn' : firstSeedFrom (dualZigzag ys).toAltSeq.items (k + 1) = some n := by
    change firstSeedFrom (ys.toAltSeq.items.map dualSeg) (k + 1) = some n
    rw [firstSeedFrom_dual]; exact hfn
  have hwn' : Center.window? (dualZigzag ys).toAltSeq.items n m = some next.dual := by
    change Center.window? (ys.toAltSeq.items.map dualSeg) n m = some next.dual
    rw [window?_dual, hwn]; rfl
  have hexp := zigzag_odd_center_departure_up_forces_expansionUp
    (dualZigzag ys) hpre' hdep' hodd' hfn' hwn'
  have hrz : relPos z.dual.zZone next.dual.zZone = relPosSwap (relPos z.zZone next.zZone) := by
    have hz1 := zZone_dual z
    have hz2 := zZone_dual next
    exact relPos_of_dualBar (congrArg CoreHull.core hz1) (congrArg CoreHull.hull hz1)
      (congrArg CoreHull.core hz2) (congrArg CoreHull.hull hz2)
  rw [hrz] at hexp
  cases h : relPos z.zZone next.zZone <;> simp [h, relPosSwap] at hexp ⊢

/-- **结构锁定定理三（全覆盖凸包 `zone` 永不分离，上涨）**：
在 `Zigzag` 上，因为离开段 `ys[k] = ys[z.stop - 1]` 属于 `z.cover`，`z.zone.hull.hi ≥ back.range.lo` 恒成立，
故以全覆盖凸包 `zone` 判相对位置时，首个后枢恒为 `.expansionUp`（永不为 `.separatedUp`）。
这说明「上涨趋势确立」之所以成立，本质上依赖于主线教义外缘 `z.zZone`（只读 Z 段凸包）且前枢为偶数长。 -/
theorem zigzag_zone_always_expansionUp_after_departure (ys : Zigzag P) {xs : List (Seg P)}
    (hpre : xs <+: ys.toAltSeq.items) {z next : Center P} {atCut k n m : Nat}
    (hdep : z.departureIndex? .up (xs.take atCut) = some k)
    (hfn : firstSeedFrom ys.toAltSeq.items (k + 1) = some n)
    (hwn : Center.window? ys.toAltSeq.items n m = some next) :
    relPos z.zone next.zone = .expansionUp := by
  obtain ⟨hwz, _, _, _, _, _, _⟩ := departureIndex?_imp_window?_and_dep hpre hdep
  obtain ⟨hk_eq, hge4, _, hgap, leave, back, hlv, hbk, hbuy, hna_lo⟩ :=
    zigzag_departure_up_next_geometry ys hpre hdep hfn hwn
  obtain ⟨sPrev, hprev, hmem_cov, _⟩ := window?_getElem?_overlaps hwz (t := z.stop - 1)
    (by omega) (by omega)
  rw [← hk_eq, hlv] at hprev
  injection hprev with hleq
  subst hleq
  have hbk_lt : k + 1 < ys.toAltSeq.items.length := (List.getElem?_eq_some_iff.mp hbk).1
  have hja := zigzag_joinedAltPair ys (i := k) hbk_lt
  have hlv_val : ys.toAltSeq.items[k]'(by omega) = leave := by
    rw [List.getElem?_eq_getElem (by omega)] at hlv; exact Option.some.inj hlv
  have hbk_val : ys.toAltSeq.items[k + 1]'hbk_lt = back := by
    rw [List.getElem?_eq_getElem hbk_lt] at hbk; exact Option.some.inj hbk
  have hd_bk : back.dir = .down := hbuy.2.1
  have hd_lv : leave.dir = .up := by
    cases hd : leave.dir with
    | up => rfl
    | down =>
      have hne := hja.1
      rw [hlv_val, hbk_val, hd, hd_bk] at hne
      exact False.elim (hne rfl)
  have hpeak : leave.range.hi = back.range.hi := by
    have hj := hja.2
    rw [hlv_val, hbk_val] at hj
    simpa [Seg.zigEnd, Seg.zigStart, hd_lv, hd_bk] using hj
  have hzhull : z.zone.hull.contains leave.range := zone_hull_contains_cover z leave hmem_cov
  have hna_in : next.zone.hull.contains next.a.range :=
    zone_hull_contains_cover next next.a (by simp [Center.cover])
  have hnot_sep : ¬ gapUp z.zone.hull next.zone.hull := by
    intro hg
    have h1 : next.zone.hull.lo ≤ z.zone.hull.hi :=
      le_trans hna_in.1 (by rw [hna_lo]; exact le_trans back.range.ordered (hpeak ▸ hzhull.2))
    exact not_lt_of_ge h1 hg
  have hfc : gapUp z.zone.core next.zone.core := by rwa [zone_core, zone_core]
  exact relPos_eq_of_holds (k := .expansionUp) ⟨hfc, hnot_sep⟩

/-- **结构锁定定理三（下跌对偶，全覆盖凸包 `zone` 永不下跌分离）**。 -/
theorem zigzag_zone_always_expansionDown_after_departure (ys : Zigzag P) {xs : List (Seg P)}
    (hpre : xs <+: ys.toAltSeq.items) {z next : Center P} {atCut k n m : Nat}
    (hdep : z.departureIndex? .down (xs.take atCut) = some k)
    (hfn : firstSeedFrom ys.toAltSeq.items (k + 1) = some n)
    (hwn : Center.window? ys.toAltSeq.items n m = some next) :
    relPos z.zone next.zone = .expansionDown := by
  have hpre' : xs.map dualSeg <+: (dualZigzag ys).toAltSeq.items := by
    obtain ⟨r, hr⟩ := hpre
    exact ⟨r.map dualSeg, by change (xs.map dualSeg) ++ r.map dualSeg = ys.toAltSeq.items.map dualSeg; rw [← List.map_append, hr]⟩
  have hdep' : z.dual.departureIndex? .up ((xs.map dualSeg).take atCut) = some k := by
    rw [take_map, departureIndex?_dual]; exact hdep
  have hfn' : firstSeedFrom (dualZigzag ys).toAltSeq.items (k + 1) = some n := by
    change firstSeedFrom (ys.toAltSeq.items.map dualSeg) (k + 1) = some n
    rw [firstSeedFrom_dual]; exact hfn
  have hwn' : Center.window? (dualZigzag ys).toAltSeq.items n m = some next.dual := by
    change Center.window? (ys.toAltSeq.items.map dualSeg) n m = some next.dual
    rw [window?_dual, hwn]; rfl
  have hexp := zigzag_zone_always_expansionUp_after_departure
    (dualZigzag ys) hpre' hdep' hfn' hwn'
  have hrf : relPos z.dual.zone next.dual.zone = relPosSwap (relPos z.zone next.zone) := by
    have hf1 := zone_dual z
    have hf2 := zone_dual next
    exact relPos_of_dualBar (congrArg CoreHull.core hf1) (congrArg CoreHull.hull hf1)
      (congrArg CoreHull.core hf2) (congrArg CoreHull.hull hf2)
  rw [hrf] at hexp
  cases h : relPos z.zone next.zone <;> simp [h, relPosSwap] at hexp ⊢

end

end ChanLab.Tower
