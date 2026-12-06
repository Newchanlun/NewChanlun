module

public import Dual2493.PartB1DivFrame
public import Chan.Defs.Alt.Zigzag
public import Chan.Defs.Level.NoCap

/-!
# B 项第 3、4 目：双轨下的上层形状与上层成核

本模块证明：
## B.3 上层形状（共端、单调缝价链、方向交替）
1. 真实端价共端 `TrueJoined`：双轨粗化逐层无条件保持 `TrueJoined`（`tower_allStages_trueJoined`）。
2. 单调缝价链 `SeamMonotone`：`TrueJoined` 直接蕴含 `SeamMonotone`（`seamMonotone_of_trueJoined`）；
   因此只要底层满足 `TrueJoined`（含全部 `Zigzag` 折线），任意规则、任意合法双轨塔的**每一层**
   （第 0、1、2、... 直至塔顶）无条件满足 `SeamMonotone`（`tower_allStages_seamMonotone`），
   无需任何奇长门或极值门，也不损失覆盖。
3. 凸包共端 `Joined`（`a.zigEnd = b.zigStart`）：在双轨下仍不自动保持（4 段 `[0, 3, 1, 2, 0]` 仍为反例
   `O4Witness_dualTrack`），但 `HullAtEndsDual` 仍充分（`O4Sufficient_dualTrack`），
   且长度小于 4 时的最小性定理 `O4Minimal_dualTrack` 仍成立（因单段双轨粗化保持原段 `singletonCoarse_dualTrack`）。
4. 方向交替 `Alternating`：不再等价于非末块全奇数长 `OddNonfinalDual`！
   - 精确充要条件：`alternating_dualTrack_iff`（相邻两块净方向互异）；在 `TrueJoined` 且非平端下，
     等价于相邻切点价形成严格峰谷而非单调推进（`alternating_dualTrack_trueJoined_nonflat_iff`）。
   - 两个方向均在默认九段规范塔上给出最短反例见证：
     * 全奇数块失交替：`wit_allOdd_loses_alt_canonical`（10 段，L0 切点 `[0, 3, 10]`，块长 `3, 7` 全奇，
       但块 `#1 [3, 10)` 由 4 净涨至 6 逆向，L1 方向 `[.up, .up]` 失去交替）；
     * 含偶数块反而保交替：`wit_evenBlock_keeps_alt_canonical`（8 段，L0 切点 `[0, 4, 7]`，块 `#0` 偶长 4 逆向，
       L1 方向 `[.down, .up]` 保持交替）。
   - 另证 `threeSeg_zigzag_not_reversed`：任何三段成核折线块不可能逆向，故逆向折线块必至少 4 段。

## B.4 上层成核是否受影响
1. 主干成核与延伸判定（`Center.seedBounds`、`Center.CanSeedCenter`、`extRun`、`Center.window?.isSome`、
   `firstSeedFrom`、`nineAt`、`blockExtWithin`）**完全不读取 `Seg.dir`**，只依赖 `Seg.range`
   （`SameRanges` 不变性一般定理群）。
2. 双轨粗化的输出区间 `Seg.range` 仅由块内各段的 `Seg.range` 凸包决定，与方向策略无关
   （`coarsen_range_independent`）。
3. 因此在同一基底 `AltSeq P` 与相同第 0 层切点下，双轨第 1 层与现行首段方向第 1 层具有完全相同的
   `Seg.range` 序列，第 1 层成核判定在每条输入上逐点恒等（`level1_nucleation_invariant_of_sameRanges`）。
-/

@[expose] public section

namespace Dual2493.PartB3B4

open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Center
open Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.CanonicalTower
open Dual2493.PartA Dual2493.PartB1 Dual2493.PartB2.CanonicalTower

universe u

section ShapeDefs

variable {P : Type u} [LinearOrder P]

/-- 相邻两段方向严格交替。 -/
def Alternating (xs : List (Seg P)) : Prop :=
  ∀ ⦃n a b⦄, xs[n]? = some a → xs[n + 1]? = some b → a.dir ≠ b.dir

/-- 凸包共端：相邻两段按方向取凸包两端相等（`a.zigEnd = b.zigStart`）。 -/
def Joined (xs : List (Seg P)) : Prop :=
  ∀ ⦃n a b⦄, xs[n]? = some a → xs[n + 1]? = some b → a.zigEnd = b.zigStart

/-- 真实端价共端：前段真实止价 `a.exit` 等于后段真实起价 `b.entry`。 -/
def TrueJoined (xs : List (Seg P)) : Prop :=
  ∀ ⦃n a b⦄, xs[n]? = some a → xs[n + 1]? = some b → a.exit = b.entry

/-- 单调缝价链（对齐 `#2477`、`#2479` 与 `#2493` 既有预研的 `SeamMonotone` 定义）。 -/
def SeamMonotone (ys : List (Seg P)) : Prop :=
  ys = [] ∨ ∃ p : Nat → P, ∀ ⦃i s⦄, ys[i]? = some s →
    s.range.lo ≤ p i ∧ p i ≤ s.range.hi ∧
    s.range.lo ≤ p (i + 1) ∧ p (i + 1) ≤ s.range.hi ∧
    (match s.dir with | .up => p i ≤ p (i + 1) | .down => p (i + 1) ≤ p i)

/-- 双轨版的上层切块行（对应 `ChanTest.Fm10bParity.CutRow`，粗化策略换为 `.dualTrack`）。 -/
structure CutRowDual (xs : List (Seg P)) (m : Nat) where
  cut : Nat → Nat
  anchored : cut 0 = 0
  strict : ∀ i < m, cut i < cut (i + 1)
  bounded : ∀ i ≤ m, cut i ≤ xs.length
  upper : Fin m → Seg P
  coarsened : ∀ i : Fin m, BlockRule.coarsen xs (cut i) (cut (i + 1)) .dualTrack = some (upper i)

/-- 粗化后的上层段列表。 -/
def CutRowDual.items {xs : List (Seg P)} {m : Nat} (r : CutRowDual xs m) : List (Seg P) :=
  List.ofFn r.upper

/-- 第 `i` 块的底层首段。 -/
def CutRowDual.first {xs : List (Seg P)} {m : Nat} (r : CutRowDual xs m) (i : Fin m) : Seg P :=
  xs[r.cut i]'(lt_of_lt_of_le (r.strict i i.isLt) (r.bounded (i + 1) (by omega)))

/-- 第 `i` 块的底层末段。 -/
def CutRowDual.last {xs : List (Seg P)} {m : Nat} (r : CutRowDual xs m) (i : Fin m) : Seg P :=
  xs[r.cut (i + 1) - 1]'(by
    have := r.strict i i.isLt
    have := r.bounded (i + 1) (by omega)
    omega)

/-- 所有非末块长度为奇数。 -/
def OddNonfinalDual {xs : List (Seg P)} {m : Nat} (r : CutRowDual xs m) : Prop :=
  ∀ i, i + 1 < m → (r.cut (i + 1) - r.cut i) % 2 = 1

/-- 全部块长度为奇数。 -/
def AllOddDual {xs : List (Seg P)} {m : Nat} (r : CutRowDual xs m) : Prop :=
  ∀ i < m, (r.cut (i + 1) - r.cut i) % 2 = 1

/-- 每块粗化段的凸包首尾端点与底层首末段一致。 -/
def HullAtEndsDual {xs : List (Seg P)} {m : Nat} (r : CutRowDual xs m) : Prop :=
  ∀ i : Fin m, (r.upper i).zigStart = (r.first i).zigStart ∧
    (r.upper i).zigEnd = (r.last i).zigEnd

private theorem upperGetDual {xs : List (Seg P)} {m : Nat} (r : CutRowDual xs m) (i : Nat) (hi : i < m) :
    r.items[i]? = some (r.upper ⟨i, hi⟩) := by
  rw [List.getElem?_eq_getElem (by simpa [CutRowDual.items] using hi)]
  simp [CutRowDual.items]

private theorem pairedDual {xs : List (Seg P)} {m : Nat} (r : CutRowDual xs m) {R : Seg P → Seg P → Prop} :
    (∀ ⦃i a b⦄, r.items[i]? = some a → r.items[i + 1]? = some b → R a b) ↔
    ∀ (i : Nat) (h : i + 1 < m), R (r.upper ⟨i, by omega⟩) (r.upper ⟨i + 1, h⟩) := by
  constructor
  · intro h i hi
    exact h (upperGetDual r i (by omega)) (upperGetDual r (i + 1) hi)
  · intro h i a b ha hb
    obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp hb
    have him : i + 1 < m := by simpa [CutRowDual.items] using hi
    rw [upperGetDual r i (by omega)] at ha
    rw [upperGetDual r (i + 1) him] at hb
    cases ha
    cases hb
    exact h i him

end ShapeDefs

section TrueJoinedAndSeamMonotone

variable {P : Type u} [LinearOrder P]

/-- **B.3 定理一（`TrueJoined` 蕴含 `SeamMonotone`）**：对任意双轨段表 `ys`，只要相邻段真实端价相接
（`TrueJoined ys`），就自动存在单调缝价链 `SeamMonotone ys`（无任何奇长或交替要求）。 -/
theorem seamMonotone_of_trueJoined {ys : List (Seg P)} (htj : TrueJoined ys) :
    SeamMonotone ys := by
  cases hys : ys with
  | nil => exact Or.inl rfl
  | cons a tl =>
    right
    let lastExit : P := ((a :: tl).getLast (List.cons_ne_nil a tl)).exit
    let p : Nat → P := fun i =>
      match (a :: tl)[i]? with
      | some s => s.entry
      | none => lastExit
    refine ⟨p, ?_⟩
    intro i s hs
    have hi : i < (a :: tl).length := (List.getElem?_eq_some_iff.mp hs).1
    have hpi : p i = s.entry := by simp [p, hs]
    have hpi1 : p (i + 1) = s.exit := by
      by_cases hi1 : i + 1 < (a :: tl).length
      · have hs1 : (a :: tl)[i + 1]? = some (a :: tl)[i + 1] := List.getElem?_eq_getElem hi1
        have heq : s.exit = ((a :: tl)[i + 1]).entry :=
          htj (by rw [hys]; exact hs) (by rw [hys]; exact hs1)
        simp [p, hs1, heq]
      · have hnone : (a :: tl)[i + 1]? = none := List.getElem?_eq_none (by omega)
        have hislast : i = (a :: tl).length - 1 := by omega
        have hslast : s = (a :: tl).getLast (List.cons_ne_nil a tl) := by
          rw [List.getLast_eq_getElem]
          have hs' : (a :: tl)[i]'hi = s := (List.getElem?_eq_some_iff.mp hs).2
          rw [← hs']
          congr 1
        simp [p, hnone, lastExit, hslast]
    rw [hpi, hpi1]
    exact ⟨s.entryInside.1, s.entryInside.2, s.exitInside.1, s.exitInside.2, s.directed⟩

/-- 双轨切块行无条件保持 `TrueJoined`。 -/
theorem trueJoined_of_coarsen_row {xs : List (Seg P)} {m : Nat} (r : CutRowDual xs m)
    (htj : TrueJoined xs) : TrueJoined r.items := by
  rw [TrueJoined, pairedDual]
  intro i hi
  obtain ⟨_, hj1, _, _, _, hex, _⟩ := coarsen_dualTrack_endpoints (r.coarsened ⟨i, by omega⟩)
  obtain ⟨hi2, _, _, _, hen, _, _⟩ := coarsen_dualTrack_endpoints (r.coarsened ⟨i + 1, hi⟩)
  rw [hex, hen]
  have h1 := r.strict i (by omega)
  have h2 := r.strict (i + 1) hi
  have h3 := r.bounded (i + 2) (by omega)
  have hidx : r.cut (i + 1) - 1 + 1 = r.cut (i + 1) := by omega
  apply htj (n := r.cut (i + 1) - 1)
  · exact List.getElem?_eq_getElem hj1
  · rw [hidx]; exact List.getElem?_eq_getElem hi2

/-- **B.3 定理二（任意合法双轨塔全层保持 `TrueJoined`）**：只要底层满足 `TrueJoined base.items`，
对任意块规则与任意合法双轨塔 `t`，塔中全部已实现层（第 0、1、2、... 直至塔顶）均满足 `TrueJoined`。 -/
theorem tower_allStages_trueJoined {r : BlockRule.{u}} {base : AltSeq P}
    (htj : TrueJoined base.items)
    (t : LevelTower r .dualTrack base) {levels : List (Stage P × List Nat)} {top : Stage P}
    (hs : t.stages? = some (levels, top)) :
    ∀ st ∈ levels.map Prod.fst ++ [top], TrueJoined st.items := by
  intro st hst
  obtain ⟨hlen, hpw, hbnd, hal⟩ := tower_allStages_base_endpoints t hs st hst
  intro n a b ha hb
  obtain ⟨hn, ha'⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hn1, hb'⟩ := List.getElem?_eq_some_iff.mp hb
  subst a; subst b
  obtain ⟨_, hb1, hlt0, _, hex⟩ := hal n hn
  obtain ⟨hb0, _, _, hen, _⟩ := hal (n + 1) hn1
  rw [hex, hen]
  have hpos : 0 < st.raw[n + 1]'(by omega) := by omega
  have hidx : st.raw[n + 1]'(by omega) - 1 + 1 = st.raw[n + 1]'(by omega) := by omega
  apply htj (n := st.raw[n + 1]'(by omega) - 1)
  · exact List.getElem?_eq_getElem hb1
  · rw [hidx]; exact List.getElem?_eq_getElem hb0

/-- **B.3 定理三（任意合法双轨塔全层保持 `SeamMonotone`）**：只要底层满足 `TrueJoined base.items`，
对任意块规则与任意合法双轨塔 `t`，塔中全部已实现层（含第 2 层及更高层）无条件满足 `SeamMonotone`。 -/
theorem tower_allStages_seamMonotone {r : BlockRule.{u}} {base : AltSeq P}
    (htj : TrueJoined base.items)
    (t : LevelTower r .dualTrack base) {levels : List (Stage P × List Nat)} {top : Stage P}
    (hs : t.stages? = some (levels, top)) :
    ∀ st ∈ levels.map Prod.fst ++ [top], SeamMonotone st.items :=
  fun st hst => seamMonotone_of_trueJoined (tower_allStages_trueJoined htj t hs st hst)

end TrueJoinedAndSeamMonotone

section HullJoinedAndAlternating

variable {P : Type u} [LinearOrder P]

/-- 单段双轨粗化保持原段不变（因单段自身已满足 `directed`，净方向与原方向恒一致）。 -/
theorem singletonCoarse_dualTrack {xs : List (Seg P)} {i : Nat} (hi : i < xs.length) :
    BlockRule.coarsen xs i (i + 1) .dualTrack = some xs[i] := by
  have hj : i + 1 ≤ xs.length := by omega
  have hex : xs.extract i (i + 1) = [xs[i]] := by
    apply List.ext_getElem
    · simp [List.extract]; omega
    · intro k hk _
      simp only [List.extract, List.length_take, List.length_drop] at hk
      have hk0 : k = 0 := by omega
      subst hk0
      simp [List.extract]
  unfold BlockRule.coarsen
  simp only [Nat.lt_succ_self, hj, and_self, ↓reduceIte, hex, Option.some.injEq]
  apply seg_ext
  · simp only [List.getLast_singleton, CoarseDirPolicy.dirOf]
    by_cases h1 : xs[i].entry < xs[i].exit
    · simp only [h1, ↓reduceIte]
      have hd := xs[i].directed
      cases hdir : xs[i].dir
      · rfl
      · rw [hdir] at hd; exact False.elim (not_le_of_gt h1 hd)
    · by_cases h2 : xs[i].exit < xs[i].entry
      · simp only [h1, h2, ↓reduceIte]
        have hd := xs[i].directed
        cases hdir : xs[i].dir
        · rw [hdir] at hd; exact False.elim (not_le_of_gt h2 hd)
        · rfl
      · simp [h1, h2]
  · simp [hullInterval]
  · simp
  · rfl
  · simp

private theorem O3_dual {xs : List (Seg P)} {m : Nat} (r : CutRowDual xs m) (hj : Joined xs)
    (i : Nat) (hi : i + 1 < m) :
    (r.last ⟨i, by omega⟩).zigEnd = (r.first ⟨i + 1, hi⟩).zigStart := by
  have hp := r.strict i (by omega)
  have hnext := r.strict (i + 1) hi
  have hbound := r.bounded (i + 1 + 1) (by omega)
  have he : r.cut (i + 1) - 1 + 1 = r.cut (i + 1) := by omega
  apply hj (n := r.cut (i + 1) - 1)
  · exact List.getElem?_eq_getElem (by omega)
  · rw [he]; exact List.getElem?_eq_getElem (by omega)

/-- 凸包共端的充分条件 `HullAtEndsDual` 在双轨下仍成立。 -/
theorem O4Sufficient_dualTrack {xs : List (Seg P)} {m : Nat} (r : CutRowDual xs m)
    (hj : Joined xs) (he : HullAtEndsDual r) : Joined r.items := by
  rw [Joined, pairedDual]
  intro i hi
  rw [(he ⟨i, by omega⟩).2, (he ⟨i + 1, hi⟩).1]
  exact O3_dual r hj i hi

/-- 底层少于 4 段时，全奇数块在双轨下仍保凸包共端（反例最小长度为 4 段）。 -/
theorem O4Minimal_dualTrack {xs : List (Seg P)} {m : Nat} (r : CutRowDual xs m)
    (hj : Joined xs) (ho : AllOddDual r) (hl : xs.length < 4) : Joined r.items := by
  rw [Joined, pairedDual]
  intro i hi
  have h1 := r.strict i (by omega)
  have h2 := r.strict (i + 1) hi
  have h3 := r.bounded (i + 1 + 1) (by omega)
  have o1 := ho i (by omega)
  have o2 := ho (i + 1) hi
  have hc1 : r.cut (i + 1) = r.cut i + 1 := by omega
  have hc2 : r.cut (i + 1 + 1) = r.cut (i + 1) + 1 := by omega
  have hlt_i : r.cut i < xs.length := by omega
  have hlt_i1 : r.cut (i + 1) < xs.length := by omega
  have hu1 : r.upper ⟨i, by omega⟩ = xs[r.cut i]'hlt_i := by
    have h := r.coarsened ⟨i, by omega⟩
    dsimp only at h
    rw [hc1, singletonCoarse_dualTrack hlt_i] at h
    exact (Option.some.inj h).symm
  have hu2 : r.upper ⟨i + 1, hi⟩ = xs[r.cut (i + 1)]'hlt_i1 := by
    have h := r.coarsened ⟨i + 1, hi⟩
    dsimp only at h
    rw [hc2, singletonCoarse_dualTrack hlt_i1] at h
    exact (Option.some.inj h).symm
  have hlast1 : r.last ⟨i, by omega⟩ = xs[r.cut i]'hlt_i := by
    simp [CutRowDual.last, hc1]
  rw [hu1, hu2, ← hlast1]
  exact O3_dual r hj i hi

/-- 4 段折线 `[0, 3, 1, 2, 0]` 的双轨切行：块 `[0, 3)` 与 `[3, 4)` 仍打破凸包共端 `Joined`。 -/
def o4Xs : List (Seg Nat) := prices [0, 3, 1, 2, 0]

def o4Cut (i : Nat) : Nat := if i == 0 then 0 else if i == 1 then 3 else 4

def o4Row : CutRowDual o4Xs 2 where
  cut := o4Cut
  anchored := by decide
  strict i hi := by
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> decide
  bounded i hi := by
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  upper i :=
    if i.val == 0 then
      ⟨.up, ⟨0, 3, by decide⟩, ⟨0, 3, by decide⟩, 0, 2, by decide, by decide, by decide⟩
    else
      ⟨.down, ⟨0, 2, by decide⟩, ⟨3, 4, by decide⟩, 2, 0, by decide, by decide, by decide⟩
  coarsened i := by
    have hi := i.isLt
    have hd : i.val = 0 ∨ i.val = 1 := by omega
    rcases hd with h | h
    · have he : i = ⟨0, by decide⟩ := Fin.ext h
      rw [he]; decide +kernel
    · have he : i = ⟨1, by decide⟩ := Fin.ext h
      rw [he]; decide +kernel

private theorem alt_of_chain_local {xs : List (Seg Nat)}
    (h : xs.IsChain (fun a b => a.dir ≠ b.dir)) : Alternating xs := by
  intro n a b ha hb
  obtain ⟨_, ha'⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hn, hb'⟩ := List.getElem?_eq_some_iff.mp hb
  simpa only [ha', hb'] using List.isChain_iff_getElem.mp h n hn

private theorem joined_of_chain_local {xs : List (Seg Nat)}
    (h : xs.IsChain (fun a b => a.zigEnd = b.zigStart)) : Joined xs := by
  intro n a b ha hb
  obtain ⟨_, ha'⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hn, hb'⟩ := List.getElem?_eq_some_iff.mp hb
  simpa only [ha', hb'] using List.isChain_iff_getElem.mp h n hn

/-- **B.3 凸包共端反例（双轨版）**：4 段 `[0, 3, 1, 2, 0]` 满足底层交替、共端与全奇数块，
双轨粗化保持 `TrueJoined` 与 `SeamMonotone`，但仍不保持凸包共端 `Joined`。 -/
theorem O4Witness_dualTrack :
    Alternating o4Xs ∧ Joined o4Xs ∧ AllOddDual o4Row ∧
    TrueJoined o4Row.items ∧ SeamMonotone o4Row.items ∧ ¬ Joined o4Row.items := by
  have htj : TrueJoined o4Xs := by
    intro n a b ha hb
    obtain ⟨hn, ha'⟩ := List.getElem?_eq_some_iff.mp ha
    obtain ⟨hn1, hb'⟩ := List.getElem?_eq_some_iff.mp hb
    have hch : o4Xs.IsChain (fun x y => x.exit = y.entry) := by decide +kernel
    simpa only [ha', hb'] using List.isChain_iff_getElem.mp hch n hn1
  have htj_up : TrueJoined o4Row.items := trueJoined_of_coarsen_row o4Row htj
  refine ⟨alt_of_chain_local (by decide +kernel), joined_of_chain_local (by decide +kernel), ?_,
    htj_up, seamMonotone_of_trueJoined htj_up, ?_⟩
  · intro i hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> decide
  · intro h
    have hc := (pairedDual o4Row).mp h 0 (by decide)
    exact (by decide +kernel : ¬ (o4Row.upper ⟨0, by decide⟩).zigEnd =
      (o4Row.upper ⟨1, by decide⟩).zigStart) hc

/-- **B.3 定理四（双轨方向交替的精确充要条件）**：上层行 `r.items` 满足 `Alternating`，
当且仅当相邻两块的净方向（平端沿块首段方向）逐对互异。 -/
theorem alternating_dualTrack_iff {xs : List (Seg P)} {m : Nat} (r : CutRowDual xs m) :
    Alternating r.items ↔
      ∀ (i : Nat) (h : i + 1 < m),
        CoarseDirPolicy.dualTrack.dirOf (r.first ⟨i, by omega⟩) (r.last ⟨i, by omega⟩) ≠
        CoarseDirPolicy.dualTrack.dirOf (r.first ⟨i + 1, h⟩) (r.last ⟨i + 1, h⟩) := by
  rw [Alternating, pairedDual]
  constructor <;> intro h i hi
  · have hd0 := (coarsen_dualTrack_endpoints (r.coarsened ⟨i, by omega⟩)).2.2.2.2.2.2
    have hd1 := (coarsen_dualTrack_endpoints (r.coarsened ⟨i + 1, hi⟩)).2.2.2.2.2.2
    have := h i hi
    rw [hd0, hd1] at this
    exact this
  · have hd0 := (coarsen_dualTrack_endpoints (r.coarsened ⟨i, by omega⟩)).2.2.2.2.2.2
    have hd1 := (coarsen_dualTrack_endpoints (r.coarsened ⟨i + 1, hi⟩)).2.2.2.2.2.2
    rw [hd0, hd1]
    exact h i hi

/-- **B.3 定理五（真实共端且无平端块时的峰谷刻画）**：当底层满足 `TrueJoined xs` 且每块非平端
（`entry ≠ exit`）时，记第 `k` 个切点价为 `p k`，则上层 `Alternating r.items` 当且仅当
每个内部切点 `p (i + 1)` 都是严格局部极值（峰或谷），与块长奇偶无关。 -/
theorem alternating_dualTrack_trueJoined_nonflat_iff {xs : List (Seg P)} {m : Nat}
    (r : CutRowDual xs m) (htj : TrueJoined xs)
    (hnonflat : ∀ i : Fin m, (r.first i).entry ≠ (r.last i).exit) :
    Alternating r.items ↔
      ∀ (i : Nat) (h : i + 1 < m),
        let p0 := (r.first ⟨i, by omega⟩).entry
        let p1 := (r.first ⟨i + 1, h⟩).entry
        let p2 := (r.last ⟨i + 1, h⟩).exit
        (p0 < p1 ∧ p2 < p1) ∨ (p1 < p0 ∧ p1 < p2) := by
  rw [alternating_dualTrack_iff r]
  constructor <;> intro h i hi
  · have hseam : (r.last ⟨i, by omega⟩).exit = (r.first ⟨i + 1, hi⟩).entry := by
      have h1 := r.strict i (by omega)
      have h2 := r.strict (i + 1) hi
      have h3 := r.bounded (i + 1 + 1) (by omega)
      have he : r.cut (i + 1) - 1 + 1 = r.cut (i + 1) := by omega
      apply htj (n := r.cut (i + 1) - 1)
      · exact List.getElem?_eq_getElem (by omega)
      · rw [he]; exact List.getElem?_eq_getElem (by omega)
    have hne0 := hnonflat ⟨i, by omega⟩
    have hne1 := hnonflat ⟨i + 1, hi⟩
    have hdir := h i hi
    rw [hseam] at hne0
    unfold CoarseDirPolicy.dirOf at hdir
    rw [hseam] at hdir
    rcases lt_or_gt_of_ne hne0 with h01 | h10 <;> rcases lt_or_gt_of_ne hne1 with h12 | h21
    · simp [h01, h12] at hdir
    · exact Or.inl ⟨h01, h21⟩
    · exact Or.inr ⟨h10, h12⟩
    · simp [h10, not_lt_of_gt h10, h21, not_lt_of_gt h21] at hdir
  · have hseam : (r.last ⟨i, by omega⟩).exit = (r.first ⟨i + 1, hi⟩).entry := by
      have h1 := r.strict i (by omega)
      have h2 := r.strict (i + 1) hi
      have h3 := r.bounded (i + 1 + 1) (by omega)
      have he : r.cut (i + 1) - 1 + 1 = r.cut (i + 1) := by omega
      apply htj (n := r.cut (i + 1) - 1)
      · exact List.getElem?_eq_getElem (by omega)
      · rw [he]; exact List.getElem?_eq_getElem (by omega)
    unfold CoarseDirPolicy.dirOf
    rw [hseam]
    rcases h i hi with ⟨h01, h21⟩ | ⟨h10, h12⟩
    · simp [h01, h21, not_lt_of_gt h21]
    · simp [h10, not_lt_of_gt h10, h12]

/-- **B.3 定理六（三段成核折线块永不逆向）**：三段相邻反向、真实共端、端点取区间极值的段
若能成核（`CanSeedCenter` 公共交非空），则块首末净方向与首段方向恒同，故任何逆向折线块必至少 4 段。 -/
theorem threeSeg_zigzag_not_reversed {s0 s1 s2 : Seg P}
    (h0 : s0.entry = s0.zigStart ∧ s0.exit = s0.zigEnd)
    (h2 : s2.entry = s2.zigStart ∧ s2.exit = s2.zigEnd)
    (hdir02 : s0.dir = s2.dir)
    (hseed : (Center.seedBounds s0 s1 s2).1 ≤ (Center.seedBounds s0 s1 s2).2) :
    CoarseDirPolicy.dualTrack.dirOf s0 s2 = s0.dir := by
  have hlo0 : s0.range.lo ≤ (Center.seedBounds s0 s1 s2).1 :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have hhi0 : (Center.seedBounds s0 s1 s2).2 ≤ s0.range.hi :=
    le_trans (min_le_left _ _) (min_le_left _ _)
  have hlo2 : s2.range.lo ≤ (Center.seedBounds s0 s1 s2).1 := le_max_right _ _
  have hhi2 : (Center.seedBounds s0 s1 s2).2 ≤ s2.range.hi := min_le_right _ _
  unfold CoarseDirPolicy.dirOf
  cases hd0 : s0.dir
  · have hd2 : s2.dir = .up := hd0 ▸ hdir02.symm
    have hen : s0.entry = s0.range.lo := by simpa [Seg.zigStart, hd0] using h0.1
    have hex : s2.exit = s2.range.hi := by simpa [Seg.zigEnd, hd2] using h2.2
    have hle : s0.entry ≤ s2.exit := by
      rw [hen, hex]
      exact le_trans hlo0 (le_trans hseed hhi2)
    have hnot : ¬ s2.exit < s0.entry := not_lt_of_ge hle
    by_cases hlt : s0.entry < s2.exit <;> simp [hlt, hnot]
  · have hd2 : s2.dir = .down := hd0 ▸ hdir02.symm
    have hen : s0.entry = s0.range.hi := by simpa [Seg.zigStart, hd0] using h0.1
    have hex : s2.exit = s2.range.lo := by simpa [Seg.zigEnd, hd2] using h2.2
    have hle : s2.exit ≤ s0.entry := by
      rw [hen, hex]
      exact le_trans hlo2 (le_trans hseed hhi0)
    have hnot : ¬ s0.entry < s2.exit := not_lt_of_ge hle
    by_cases hlt : s2.exit < s0.entry <;> simp [hlt, hnot]

/-! ### B.3 规范塔反例见证（`O1` 双方向均在双轨下失效） -/

/-- 构造单层塔的辅助函数（`.dualTrack`）。 -/
def mkOneRowTowerDual (r : BlockRule.{0}) (b : AltSeq Nat)
    (c0 : CutChain b.items.length) (hanch : c0.anchoredZero)
    (hreal : (realize .dualTrack (Stage.bottom b) [c0.marks]).isSome = true) :
    LevelTower r .dualTrack b :=
  ⟨⟨[c0], by simp⟩, by intro row hr; simp at hr; subst hr; exact hanch, hreal⟩

/-- 10 段规范塔见证：全部 L0 块长为奇数（`3` 与 `7`），但在双轨下 L1 失去交替（`[.up, .up]`）。 -/
def psOddLose : List Nat := [0, 1, 0, 4, 2, 5, 3, 7, 5, 7, 6]
def altOddLose : AltSeq Nat := ⟨prices psOddLose, by decide +kernel⟩
def c0OddLose : CutChain altOddLose.items.length :=
  ⟨[0, 3, 10], by decide +kernel, by decide +kernel, by decide +kernel⟩
def towerOddLose : LevelTower rC9 .dualTrack altOddLose :=
  mkOneRowTowerDual rC9 altOddLose c0OddLose (by decide +kernel) (by decide +kernel)

/-- **B.3 反例一（全奇数块在双轨下失去交替）**：默认九段 10 段规范塔，L0 切点 `[0, 3, 10]`
（块长 `3` 与 `7` 全为奇数），因块 `#1 [3, 10)` 首段向下 `4→2` 但末价 `6 > 4` 逆向，
双轨 L1 方向为 `[.up, .up]`，违反 `Alternating`。 -/
theorem wit_allOdd_loses_alt_canonical :
    ValidDecomp towerOddLose = true ∧
    IsLocalCanonical towerOddLose = true ∧
    (∀ p ∈ c0OddLose.marks.zip c0OddLose.marks.tail, (p.2 - p.1) % 2 = 1) ∧
    ∃ levels top, towerOddLose.stages? = some (levels, top) ∧
      top.items.map Seg.dir = [.up, .up] ∧ ¬ Alternating top.items := by
  have hv : ValidDecomp towerOddLose = true := by decide +kernel
  have hc : IsLocalCanonical towerOddLose = true := by decide +kernel
  have hodd : ∀ p ∈ c0OddLose.marks.zip c0OddLose.marks.tail, (p.2 - p.1) % 2 = 1 := by decide +kernel
  obtain ⟨⟨levels, top⟩, hst⟩ := Option.isSome_iff_exists.mp towerOddLose.realized
  have hdirs : top.items.map Seg.dir = [.up, .up] := by
    have hcheck : (towerOddLose.stages?.map fun q => q.2.items.map Seg.dir) = some [.up, .up] := by
      decide +kernel
    unfold LevelTower.stages? LevelTower.cuts at hcheck
    rw [hst] at hcheck
    exact Option.some.inj hcheck
  have hnotalt : ¬ Alternating top.items := by
    intro halt
    have hlen : top.items.length = 2 := by
      have := congrArg List.length hdirs; simpa using this
    have h0 : top.items[0]? = some (top.items[0]'(by omega)) := List.getElem?_eq_getElem (by omega)
    have h1 : top.items[1]? = some (top.items[1]'(by omega)) := List.getElem?_eq_getElem (by omega)
    have hd0 : (top.items[0]'(by omega)).dir = .up := by
      have := congrArg (fun l => l[0]?) hdirs
      simpa [List.getElem?_map, h0] using this
    have hd1 : (top.items[1]'(by omega)).dir = .up := by
      have := congrArg (fun l => l[1]?) hdirs
      simpa [List.getElem?_map, h1] using this
    exact halt h0 h1 (hd0.trans hd1.symm)
  exact ⟨hv, hc, hodd, levels, top, hst, hdirs, hnotalt⟩

/-- 8 段规范塔见证：非末块 `#0 [0, 4)` 为偶数长 4（逆向），但在双轨下 L1 反而保持交替（`[.down, .up]`）。 -/
def psEvenKeep : List Nat := [6, 7, 2, 5, 0, 1, 0, 6, 3]
def altEvenKeep : AltSeq Nat := ⟨prices psEvenKeep, by decide +kernel⟩
def c0EvenKeep : CutChain altEvenKeep.items.length :=
  ⟨[0, 4, 7], by decide +kernel, by decide +kernel, by decide +kernel⟩
def towerEvenKeep : LevelTower rC9 .dualTrack altEvenKeep :=
  mkOneRowTowerDual rC9 altEvenKeep c0EvenKeep (by decide +kernel) (by decide +kernel)

/-- **B.3 反例二（含偶长非末块在双轨下反而保交替）**：默认九段 8 段规范塔，L0 切点 `[0, 4, 7]`，
块 `#0 [0, 4)` 长度 4 为偶数且逆向（`6→0`），双轨 L1 方向为 `[.down, .up]`，满足 `Alternating`
（解释为何双轨下 L1 交替率反而高于现行首段策略）。 -/
theorem wit_evenBlock_keeps_alt_canonical :
    ValidDecomp towerEvenKeep = true ∧
    IsLocalCanonical towerEvenKeep = true ∧
    (c0EvenKeep.marks[1]! - c0EvenKeep.marks[0]!) % 2 = 0 ∧
    ∃ levels top, towerEvenKeep.stages? = some (levels, top) ∧
      top.items.map Seg.dir = [.down, .up] ∧ Alternating top.items := by
  have hv : ValidDecomp towerEvenKeep = true := by decide +kernel
  have hc : IsLocalCanonical towerEvenKeep = true := by decide +kernel
  have heven : (c0EvenKeep.marks[1]! - c0EvenKeep.marks[0]!) % 2 = 0 := by decide +kernel
  obtain ⟨⟨levels, top⟩, hst⟩ := Option.isSome_iff_exists.mp towerEvenKeep.realized
  have hdirs : top.items.map Seg.dir = [.down, .up] := by
    have hcheck : (towerEvenKeep.stages?.map fun q => q.2.items.map Seg.dir) = some [.down, .up] := by
      decide +kernel
    unfold LevelTower.stages? LevelTower.cuts at hcheck
    rw [hst] at hcheck
    exact Option.some.inj hcheck
  have halt : Alternating top.items := by
    have hlen : top.items.length = 2 := by
      have := congrArg List.length hdirs; simpa using this
    intro n a b ha hb
    obtain ⟨hn, ha'⟩ := List.getElem?_eq_some_iff.mp ha
    obtain ⟨hn1, hb'⟩ := List.getElem?_eq_some_iff.mp hb
    have hn0 : n = 0 := by omega
    subst hn0
    have h0 : top.items[0]? = some a := ha
    have h1 : top.items[1]? = some b := hb
    have hd0 : a.dir = .down := by
      have := congrArg (fun l => l[0]?) hdirs
      simpa [List.getElem?_map, h0] using this
    have hd1 : b.dir = .up := by
      have := congrArg (fun l => l[1]?) hdirs
      simpa [List.getElem?_map, h1] using this
    rw [hd0, hd1]; decide
  exact ⟨hv, hc, heven, levels, top, hst, hdirs, halt⟩

end HullJoinedAndAlternating

section NucleationDirectionBlind

variable {P : Type u} [LinearOrder P]

/-- 两个段列逐项具有相同的价格区间 `range`（允许 `dir`、`source`、`entry`、`exit` 不同）。 -/
def SameRanges (xs ys : List (Seg P)) : Prop :=
  xs.map Seg.range = ys.map Seg.range

theorem sameRanges_length {xs ys : List (Seg P)} (h : SameRanges xs ys) :
    xs.length = ys.length := by
  have := congrArg List.length h; simpa using this

theorem sameRanges_getElem? {xs ys : List (Seg P)} (h : SameRanges xs ys) (i : Nat) :
    (xs[i]?).map Seg.range = (ys[i]?).map Seg.range := by
  have h1 : (xs.map Seg.range)[i]? = (ys.map Seg.range)[i]? := by rw [h]
  simpa [List.getElem?_map] using h1

theorem sameRanges_drop {xs ys : List (Seg P)} (h : SameRanges xs ys) (k : Nat) :
    SameRanges (xs.drop k) (ys.drop k) := by
  unfold SameRanges at h ⊢
  rw [List.map_drop, List.map_drop, h]

theorem sameRanges_extract {xs ys : List (Seg P)} (h : SameRanges xs ys) (i j : Nat) :
    SameRanges (xs.extract i j) (ys.extract i j) := by
  unfold SameRanges at h ⊢
  rw [List.extract_eq_take_drop, List.extract_eq_take_drop,
      List.map_take, List.map_drop, List.map_take, List.map_drop, h]

/-- **B.4 定理一**：`Center.seedBounds` 只读 `range`，与 `dir` 无关。 -/
theorem seedBounds_eq_of_sameRange {a b c a' b' c' : Seg P}
    (ha : a.range = a'.range) (hb : b.range = b'.range) (hc : c.range = c'.range) :
    Center.seedBounds a b c = Center.seedBounds a' b' c' := by
  simp [Center.seedBounds, ha, hb, hc]

/-- **B.4 定理二**：`Center.CanSeedCenter` 完全不读段方向，在 `SameRanges` 下逐点不变。 -/
theorem canSeedCenter_eq_of_sameRanges {xs ys : List (Seg P)} (h : SameRanges xs ys) (i : Nat) :
    Center.CanSeedCenter xs i = Center.CanSeedCenter ys i := by
  unfold Center.CanSeedCenter
  have h0 := sameRanges_getElem? h i
  have h1 := sameRanges_getElem? h (i + 1)
  have h2 := sameRanges_getElem? h (i + 2)
  cases hx0 : xs[i]? <;> cases hy0 : ys[i]?
  · rfl
  · rw [hx0, hy0] at h0; simp at h0
  · rw [hx0, hy0] at h0; simp at h0
  · rw [hx0, hy0] at h0; simp only [Option.map_some, Option.some.injEq] at h0
    cases hx1 : xs[i + 1]? <;> cases hy1 : ys[i + 1]?
    · rfl
    · rw [hx1, hy1] at h1; simp at h1
    · rw [hx1, hy1] at h1; simp at h1
    · rw [hx1, hy1] at h1; simp only [Option.map_some, Option.some.injEq] at h1
      cases hx2 : xs[i + 2]? <;> cases hy2 : ys[i + 2]?
      · rfl
      · rw [hx2, hy2] at h2; simp at h2
      · rw [hx2, hy2] at h2; simp at h2
      · rw [hx2, hy2] at h2; simp only [Option.map_some, Option.some.injEq] at h2
        simp [seedBounds_eq_of_sameRange h0 h1 h2]

private theorem takeWhile_overlaps_length_eq {core : Bar P} {xs ys : List (Seg P)}
    (h : SameRanges xs ys) :
    (xs.takeWhile (fun s => decide (overlaps core s.range))).length =
    (ys.takeWhile (fun s => decide (overlaps core s.range))).length := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp [SameRanges] at h
  | cons a ta ih =>
    cases ys with
    | nil => simp [SameRanges] at h
    | cons b tb =>
      simp only [SameRanges, List.map_cons, List.cons.injEq] at h
      obtain ⟨hab, hrest⟩ := h
      simp only [List.takeWhile_cons, hab]
      cases decide (overlaps core b.range)
      · rfl
      · exact congrArg Nat.succ (ih hrest)

/-- **B.4 定理三**：`extRun`（最大延伸段数）完全不读方向，在 `SameRanges` 下不变。 -/
theorem extRun_eq_of_sameRanges {xs ys : List (Seg P)} (h : SameRanges xs ys) (start : Nat) :
    extRun xs start = extRun ys start := by
  have hd := sameRanges_drop h start
  unfold extRun
  cases hx : xs.drop start with
  | nil =>
    cases hy : ys.drop start with
    | nil => rfl
    | cons _ _ => rw [hx, hy] at hd; simp [SameRanges] at hd
  | cons a ta =>
    cases hy : ys.drop start with
    | nil => rw [hx, hy] at hd; simp [SameRanges] at hd
    | cons a' ta' =>
      rw [hx, hy] at hd
      simp only [SameRanges, List.map_cons, List.cons.injEq] at hd
      obtain ⟨ha, hta⟩ := hd
      cases ta with
      | nil =>
        cases ta' with
        | nil => rfl
        | cons _ _ => simp at hta
      | cons b tb =>
        cases ta' with
        | nil => simp at hta
        | cons b' tb' =>
          simp only [List.map_cons, List.cons.injEq] at hta
          obtain ⟨hb, htb⟩ := hta
          cases tb with
          | nil =>
            cases tb' with
            | nil => rfl
            | cons _ _ => simp at htb
          | cons c tc =>
            cases tb' with
            | nil => simp at htb
            | cons c' tc' =>
              simp only [List.map_cons, List.cons.injEq] at htb
              obtain ⟨hc, htc⟩ := htb
              have hsb := seedBounds_eq_of_sameRange ha hb hc
              simp only [hsb]
              split
              · exact congrArg (3 + ·) (takeWhile_overlaps_length_eq htc)
              · rfl

private theorem forall_overlaps_iff_of_sameRanges {core : Bar P} {xs ys : List (Seg P)}
    (h : SameRanges xs ys) :
    (∀ s ∈ xs, overlaps core s.range) ↔ (∀ s ∈ ys, overlaps core s.range) := by
  have hall : (∀ s ∈ xs, overlaps core s.range) ↔ (∀ r ∈ xs.map Seg.range, overlaps core r) := by
    simp
  have hall2 : (∀ s ∈ ys, overlaps core s.range) ↔ (∀ r ∈ ys.map Seg.range, overlaps core r) := by
    simp
  rw [hall, hall2, h]

/-- **B.4 定理四**：`Center.window?` 是否成窗与中枢核心区间 `core` 完全不读方向，在 `SameRanges` 下不变。 -/
theorem window?_isSome_and_core_eq_of_sameRanges {xs ys : List (Seg P)} (h : SameRanges xs ys)
    (i j : Nat) :
    (Center.window? xs i j).isSome = (Center.window? ys i j).isSome ∧
    (Center.window? xs i j).map Center.core = (Center.window? ys i j).map Center.core := by
  have hlen := sameRanges_length h
  have hex := sameRanges_extract h i j
  unfold Center.window?
  rw [hlen]
  by_cases hcond : ys.length < j
  · simp [hcond]
  · simp only [hcond, ↓reduceIte]
    cases hx : xs.extract i j with
    | nil =>
      cases hy : ys.extract i j with
      | nil => exact ⟨rfl, rfl⟩
      | cons _ _ => rw [hx, hy] at hex; simp [SameRanges] at hex
    | cons a ta =>
      cases hy : ys.extract i j with
      | nil => rw [hx, hy] at hex; simp [SameRanges] at hex
      | cons a' ta' =>
        rw [hx, hy] at hex
        simp only [SameRanges, List.map_cons, List.cons.injEq] at hex
        obtain ⟨ha, hta⟩ := hex
        cases ta with
        | nil =>
          cases ta' with
          | nil => exact ⟨rfl, rfl⟩
          | cons _ _ => simp at hta
        | cons b tb =>
          cases ta' with
          | nil => simp at hta
          | cons b' tb' =>
            simp only [List.map_cons, List.cons.injEq] at hta
            obtain ⟨hb, htb⟩ := hta
            cases tb with
            | nil =>
              cases tb' with
              | nil => exact ⟨rfl, rfl⟩
              | cons _ _ => simp at htb
            | cons c tc =>
              cases tb' with
              | nil => simp at htb
              | cons c' tc' =>
                simp only [List.map_cons, List.cons.injEq] at htb
                obtain ⟨hc, htc⟩ := htb
                have hsb := seedBounds_eq_of_sameRange ha hb hc
                by_cases hsd : (Center.seedBounds a' b' c').1 ≤ (Center.seedBounds a' b' c').2
                · have hsd' : (Center.seedBounds a b c).1 ≤ (Center.seedBounds a b c).2 := by
                    rw [hsb]; exact hsd
                  have hcore : (⟨(Center.seedBounds a b c).1, (Center.seedBounds a b c).2, hsd'⟩ : Bar P) =
                      ⟨(Center.seedBounds a' b' c').1, (Center.seedBounds a' b' c').2, hsd⟩ :=
                    bar_ext (congrArg Prod.fst hsb) (congrArg Prod.snd hsb)
                  have hext_iff :
                      (∀ s ∈ tc, overlaps ⟨(Center.seedBounds a b c).1, (Center.seedBounds a b c).2, hsd'⟩ s.range) ↔
                      (∀ s ∈ tc', overlaps ⟨(Center.seedBounds a' b' c').1, (Center.seedBounds a' b' c').2, hsd⟩ s.range) := by
                    rw [hcore]; exact forall_overlaps_iff_of_sameRanges htc
                  simp only [hsd, hsd', ↓reduceDIte]
                  by_cases he : ∀ s ∈ tc', overlaps ⟨(Center.seedBounds a' b' c').1, (Center.seedBounds a' b' c').2, hsd⟩ s.range
                  · have he' := hext_iff.mpr he
                    rw [dite_eq_left he', dite_eq_left he]
                    exact ⟨rfl, congrArg some hcore⟩
                  · have he' : ¬ ∀ s ∈ tc, overlaps ⟨(Center.seedBounds a b c).1, (Center.seedBounds a b c).2, hsd'⟩ s.range :=
                      fun h0 => he (hext_iff.mp h0)
                    rw [dite_eq_right he', dite_eq_right he]
                    exact ⟨rfl, rfl⟩
                · have hsd' : ¬ (Center.seedBounds a b c).1 ≤ (Center.seedBounds a b c).2 := by
                    rw [hsb]; exact hsd
                  simp only [hsd, hsd', ↓reduceDIte]
                  exact ⟨trivial, trivial⟩

/-- **B.4 定理五**：`firstSeedFrom`（首个可成核起点）完全不读方向，在 `SameRanges` 下不变。 -/
theorem firstSeedFrom_eq_of_sameRanges {xs ys : List (Seg P)} (h : SameRanges xs ys) (start : Nat) :
    firstSeedFrom xs start = firstSeedFrom ys start := by
  unfold firstSeedFrom
  rw [sameRanges_length h]
  congr 1
  funext k
  exact (window?_isSome_and_core_eq_of_sameRanges h k (k + 3)).1

/-- **B.4 定理六**：双轨粗化的输出区间 `Seg.range` 仅依赖输入各段的 `Seg.range`（与段方向、端价无关）。 -/
theorem coarsen_range_eq_of_sameRanges {xs ys : List (Seg P)} (h : SameRanges xs ys) (i j : Nat) :
    (BlockRule.coarsen xs i j .dualTrack).map Seg.range =
    (BlockRule.coarsen ys i j .dualTrack).map Seg.range := by
  have hlen := sameRanges_length h
  have hex := sameRanges_extract h i j
  unfold BlockRule.coarsen
  rw [hlen]
  split
  · cases hx : xs.extract i j with
    | nil =>
      cases hy : ys.extract i j with
      | nil => rfl
      | cons _ _ => rw [hx, hy] at hex; simp [SameRanges] at hex
    | cons a ta =>
      cases hy : ys.extract i j with
      | nil => rw [hx, hy] at hex; simp [SameRanges] at hex
      | cons b tb =>
        rw [hx, hy] at hex
        simp only [SameRanges, List.map_cons, List.cons.injEq] at hex
        obtain ⟨hab, hrest⟩ := hex
        simp [hab, hrest]
  · rfl

/-- **B.4 定理七**：`nineAt` 与 `blockExtWithin` 均完全不读方向，在 `SameRanges` 下不变。 -/
theorem nineAt_and_blockExtWithin_eq_of_sameRanges {xs ys : List (Seg P)} (h : SameRanges xs ys)
    (i bound : Nat) :
    nineAt xs i = nineAt ys i ∧ blockExtWithin bound xs = blockExtWithin bound ys := by
  have hnine : ∀ k, nineAt xs k = nineAt ys k := by
    intro k
    unfold nineAt
    dsimp only
    have hw := (window?_isSome_and_core_eq_of_sameRanges h k (k + 9)).1
    have hc1 := coarsen_range_eq_of_sameRanges h k (k + 3)
    have hc2 := coarsen_range_eq_of_sameRanges h (k + 3) (k + 6)
    have hc3 := coarsen_range_eq_of_sameRanges h (k + 6) (k + 9)
    rw [hw]
    cases h1x : BlockRule.coarsen xs k (k + 3) .dualTrack <;>
    cases h1y : BlockRule.coarsen ys k (k + 3) .dualTrack
    · rfl
    · rw [h1x, h1y] at hc1; simp at hc1
    · rw [h1x, h1y] at hc1; simp at hc1
    · rw [h1x, h1y] at hc1; simp only [Option.map_some, Option.some.injEq] at hc1
      cases h2x : BlockRule.coarsen xs (k + 3) (k + 6) .dualTrack <;>
      cases h2y : BlockRule.coarsen ys (k + 3) (k + 6) .dualTrack
      · rfl
      · rw [h2x, h2y] at hc2; simp at hc2
      · rw [h2x, h2y] at hc2; simp at hc2
      · rw [h2x, h2y] at hc2; simp only [Option.map_some, Option.some.injEq] at hc2
        cases h3x : BlockRule.coarsen xs (k + 6) (k + 9) .dualTrack <;>
        cases h3y : BlockRule.coarsen ys (k + 6) (k + 9) .dualTrack
        · rfl
        · rw [h3x, h3y] at hc3; simp at hc3
        · rw [h3x, h3y] at hc3; simp at hc3
        · rw [h3x, h3y] at hc3; simp only [Option.map_some, Option.some.injEq] at hc3
          simp [hc1, hc2, hc3]
  refine ⟨hnine i, ?_⟩
  unfold blockExtWithin
  rw [sameRanges_length h]
  congr 1; funext k
  exact congrArg (fun n => decide (n ≤ bound)) (extRun_eq_of_sameRanges h k)

/-- **B.4 推论（第 1 层成核与方向取法无关）**：只要两份第 1 层段表具有相同的块凸包区间序列
（对双轨与现行首段方向策略，在同一基底与相同 L0 切点下恒成立），二者在每个起点上的
`CanSeedCenter`、`firstSeedFrom` 与 `extRun` 均逐点相等。 -/
theorem level1_nucleation_invariant_of_sameRanges {l1Curr l1Dual : List (Seg P)}
    (hr : SameRanges l1Curr l1Dual) :
    (∀ i, Center.CanSeedCenter l1Curr i = Center.CanSeedCenter l1Dual i) ∧
    (∀ start, firstSeedFrom l1Curr start = firstSeedFrom l1Dual start) ∧
    (∀ start, extRun l1Curr start = extRun l1Dual start) :=
  ⟨canSeedCenter_eq_of_sameRanges hr, firstSeedFrom_eq_of_sameRanges hr, extRun_eq_of_sameRanges hr⟩

end NucleationDirectionBlind

end Dual2493.PartB3B4
