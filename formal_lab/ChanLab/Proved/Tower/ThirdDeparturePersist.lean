module

public import ChanLab.Proved.Tower.DepartureAuto
public import ChanLab.Proved.Tower.SettledConfirm
import Chan.Proofs.CenterBasics

/-!
# 三买三卖不撤销（#2634 猜想第二批甲，猜想 3）

本模块对任意价格线性序 `P : Type u` 与任意前缀延长 `xs <+: ys`（无需 `Zigzag`）证明：
1. 固定中枢窗口 `z` 的纯几何定位 `thirdShapeAt`、`firstShapeIndex?`、正式第三类事件 `thirdAt`、
   破坏判据 `destroyed` 一旦确立（`true` / `some k`），在一切延长 `ys` 上永不撤销，无需额外长度前提；
2. 当长度满足 `z.stop + 1 < xs.length` 时（两个候选位置 `z.stop - 1`、`z.stop` 及其回试段均已落入 `xs`），
   `firstShapeIndex?`、`thirdAt`、`departureIndex?` 在 `xs` 与 `ys` 上逐位全等（包括 `none` / `false`）；
3. 以首块（或任意起点 `i`）的前枢最大窗口 `zMax = Center.window? xs seed j` 为对象：
   当 `zMax` 在 `j` 处脱核时，延长 `ys` 上 `firstSeedFrom ys i = some seed`、`Center.window? ys seed j = some zMax`
   且最大连续延伸长度 `extRun ys seed = j - seed` 不变；原序列上已确立的离开下标保持不变；
   在 `Zigzag` 上当 `seed + 4 ≤ j` 时，离开下标在 `xs` 与任意一般段列延长 `ys` 上均唯一等于 `j - 1`。
-/

namespace ChanLab.Tower

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.CenterBasics Chan.Proofs.InterfaceLaws

universe u

public section

variable {P : Type u} [LinearOrder P]

/-- 辅助引理：`z.thirdShapeAt d xs k = true` 自动蕴含 `z.stop ≤ xs.length` 与 `k + 1 < xs.length`。 -/
theorem thirdShapeAt_bounds {xs : List (Seg P)} {z : Center P} {d : Dir} {k : Nat}
    (h : z.thirdShapeAt d xs k = true) :
    z.stop ≤ xs.length ∧ k + 1 < xs.length := by
  have hcov : z.cover.length = z.stop - z.start := by simp [Center.stop]
  have hstop_ge : z.start + 3 ≤ z.stop := by simp [Center.stop, Center.cover]
  cases d with
  | up =>
    obtain ⟨hext, _, _, _, hbk, _, _⟩ := (thirdShapeAt_up_iff z xs k).mp h
    have hlen := congrArg List.length hext
    simp only [List.extract, List.length_take, List.length_drop] at hlen
    exact ⟨by omega, (List.getElem?_eq_some_iff.mp hbk).1⟩
  | down =>
    obtain ⟨hext, _, _, _, hbk, _, _⟩ := (thirdShapeAt_down_iff z xs k).mp h
    have hlen := congrArg List.length hext
    simp only [List.extract, List.length_take, List.length_drop] at hlen
    exact ⟨by omega, (List.getElem?_eq_some_iff.mp hbk).1⟩

/-- 纯几何第三类定位前缀保持（无需额外长度前提）：
一旦 `z.thirdShapeAt d xs k = true`，对一切 `xs <+: ys` 仍有 `z.thirdShapeAt d ys k = true`。 -/
theorem thirdShapeAt_prefix_true {xs ys : List (Seg P)} (hpre : xs <+: ys)
    {z : Center P} {d : Dir} {k : Nat}
    (h : z.thirdShapeAt d xs k = true) :
    z.thirdShapeAt d ys k = true := by
  obtain ⟨hstop, hk1⟩ := thirdShapeAt_bounds h
  rw [thirdShapeAt_prefix_eq hpre hstop hk1, h]

/-- 猜想 3（`firstShapeIndex?` 不撤销，无需额外长度前提）：
对固定中枢窗口 `z` 与任意 `xs <+: ys`，若 `z.firstShapeIndex? d xs = some k`，
则 `z.firstShapeIndex? d ys = some k`。 -/
theorem firstShapeIndex?_prefix {xs ys : List (Seg P)} (hpre : xs <+: ys)
    {z : Center P} {d : Dir} {k : Nat}
    (h : z.firstShapeIndex? d xs = some k) :
    z.firstShapeIndex? d ys = some k := by
  unfold Center.firstShapeIndex? at h ⊢
  simp only [List.find?_cons, List.find?_nil] at h ⊢
  cases h0 : z.thirdShapeAt d xs (z.stop - 1) with
  | true =>
    rw [h0] at h
    have hk : z.stop - 1 = k := Option.some.inj h
    subst hk
    have h0y := thirdShapeAt_prefix_true hpre h0
    simp [h0y]
  | false =>
    rw [h0] at h
    cases h1 : z.thirdShapeAt d xs z.stop with
    | false => simp [h1] at h
    | true =>
      rw [h1] at h
      have hk : z.stop = k := Option.some.inj h
      subst hk
      obtain ⟨hstop, hk1⟩ := thirdShapeAt_bounds h1
      have hstop_ge : z.start + 3 ≤ z.stop := by simp [Center.stop, Center.cover]
      have h0y : z.thirdShapeAt d ys (z.stop - 1) = false := by
        rw [thirdShapeAt_prefix_eq hpre hstop (by omega), h0]
      have h1y := thirdShapeAt_prefix_true hpre h1
      simp [h0y, h1y]

/-- 猜想 3（`firstShapeIndex?` 在充分长度下的全等保持）：
若 `xs <+: ys` 且 `z.stop + 1 < xs.length`，则 `z.firstShapeIndex? d ys = z.firstShapeIndex? d xs`。 -/
theorem firstShapeIndex?_prefix_eq {xs ys : List (Seg P)} (hpre : xs <+: ys)
    {z : Center P} {d : Dir}
    (hlen : z.stop + 1 < xs.length) :
    z.firstShapeIndex? d ys = z.firstShapeIndex? d xs := by
  have hstop_ge : z.start + 3 ≤ z.stop := by simp [Center.stop, Center.cover]
  have hstop : z.stop ≤ xs.length := by omega
  unfold Center.firstShapeIndex?
  simp only [List.find?_cons, List.find?_nil]
  rw [thirdShapeAt_prefix_eq hpre hstop (by omega),
    thirdShapeAt_prefix_eq hpre hstop hlen]

/-- 猜想 3（`thirdAt` 不撤销，无需额外长度前提）：
对固定中枢窗口 `z` 与任意 `xs <+: ys`，若 `z.thirdAt d xs k = true`，
则 `z.thirdAt d ys k = true`。 -/
theorem thirdAt_prefix {xs ys : List (Seg P)} (hpre : xs <+: ys)
    {z : Center P} {d : Dir} {k : Nat}
    (h : z.thirdAt d xs k = true) :
    z.thirdAt d ys k = true := by
  unfold Center.thirdAt at h ⊢
  simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢
  exact ⟨h.1, firstShapeIndex?_prefix hpre h.2⟩

/-- 猜想 3（`thirdAt` 在充分长度下的全等保持）：
若 `xs <+: ys` 且 `z.stop + 1 < xs.length`，则 `z.thirdAt d ys k = z.thirdAt d xs k`。 -/
theorem thirdAt_prefix_eq {xs ys : List (Seg P)} (hpre : xs <+: ys)
    {z : Center P} {d : Dir} {k : Nat}
    (hlen : z.stop + 1 < xs.length) :
    z.thirdAt d ys k = z.thirdAt d xs k := by
  unfold Center.thirdAt
  rw [firstShapeIndex?_prefix_eq hpre hlen]

/-- 猜想 3（`departureIndex?` 在充分长度下的全等保持）：
若 `xs <+: ys` 且 `z.stop + 1 < xs.length`，则 `z.departureIndex? d ys = z.departureIndex? d xs`。 -/
theorem departureIndex?_prefix_eq {xs ys : List (Seg P)} (hpre : xs <+: ys)
    {z : Center P} {d : Dir}
    (hlen : z.stop + 1 < xs.length) :
    z.departureIndex? d ys = z.departureIndex? d xs := by
  unfold Center.departureIndex?
  simp only [List.find?_cons, List.find?_nil]
  rw [thirdAt_prefix_eq hpre hlen, thirdAt_prefix_eq hpre hlen]

/-- 猜想 3（中枢破坏 `destroyed` 不撤销，无需额外长度前提）：
一旦 `z.destroyed xs = true`，对一切 `xs <+: ys` 仍有 `z.destroyed ys = true`。 -/
theorem destroyed_prefix {xs ys : List (Seg P)} (hpre : xs <+: ys)
    {z : Center P} (h : z.destroyed xs = true) :
    z.destroyed ys = true := by
  unfold Center.destroyed at h ⊢
  simp only [Bool.or_eq_true, Option.isSome_iff_exists] at h ⊢
  rcases h with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact Or.inl ⟨k, departureIndex?_prefix hpre hk⟩
  · exact Or.inr ⟨k, departureIndex?_prefix hpre hk⟩

/-- 猜想 3（以首块前枢最大窗口 `zMax` 为对象，一般段列与任意起点 `i`）：
若 `xs <+: ys`，`firstSeedFrom xs i = some seed`，`Center.window? xs seed j = some zMax` 在 `j` 处脱核，
且已有 `zMax.departureIndex? d xs = some k`，则在 `ys` 上：
1. `firstSeedFrom ys i = some seed`；
2. `Center.window? ys seed j = some zMax`（仍是同一中枢）；
3. `extRun ys seed = j - seed`（仍是最大连续延伸窗口）；
4. `zMax.departureIndex? d ys = some k`（离开下标不变）。 -/
theorem firstBlock_zMax_departure_persist {xs ys : List (Seg P)} (hpre : xs <+: ys)
    {i seed j k : Nat} {d : Dir} {zMax : Center P} {leave : Seg P}
    (hseed : firstSeedFrom xs i = some seed)
    (hw : Center.window? xs seed j = some zMax)
    (hlv : xs[j]? = some leave)
    (hnot : ¬ zMax.extendsWith leave)
    (hdep : zMax.departureIndex? d xs = some k) :
    firstSeedFrom ys i = some seed ∧
      Center.window? ys seed j = some zMax ∧
      extRun ys seed = j - seed ∧
      zMax.departureIndex? d ys = some k := by
  have hjle := (window?_info hw).2.2.2.1
  have hsy := firstSeedFrom_prefix hpre hseed
  have hwy : Center.window? ys seed j = some zMax := by
    rw [window?_prefix hpre hjle, hw]
  have hex := (extRun_eq_of_not_extendsWith hpre hw hlv hnot).2
  have hdy := departureIndex?_prefix hpre hdep
  exact ⟨hsy, hwy, hex, hdy⟩

/-- 猜想 3（`Zigzag` 上以首块脱核 `zMax` 为对象，自动推出唯一离开下标并保持）：
若 `xs : Zigzag P`，`xs.toAltSeq.items <+: ys`（任意一般段列延长），
`firstSeedFrom xs.toAltSeq.items i = some seed`，`seed + 4 ≤ j`，
`Center.window? xs.toAltSeq.items seed j = some zMax` 在 `j` 处脱核，则在 `ys` 上：
`Center.window? ys seed j = some zMax`、`extRun ys seed = j - seed`，
且向上脱核时 `zMax.departureIndex? .up xs = some (j - 1)` 与 `zMax.departureIndex? .up ys = some (j - 1)`，
向下脱核时 `zMax.departureIndex? .down xs = some (j - 1)` 与 `zMax.departureIndex? .down ys = some (j - 1)`。 -/
theorem zigzag_firstBlock_zMax_departure_persist {xs : Zigzag P} {ys : List (Seg P)}
    (hpre : xs.toAltSeq.items <+: ys) {i seed j : Nat} {zMax : Center P} {leave : Seg P}
    (hseed : firstSeedFrom xs.toAltSeq.items i = some seed)
    (hge4 : seed + 4 ≤ j)
    (hw : Center.window? xs.toAltSeq.items seed j = some zMax)
    (hlv : xs.toAltSeq.items[j]? = some leave)
    (hnot : ¬ zMax.extendsWith leave) :
    firstSeedFrom ys i = some seed ∧
      Center.window? ys seed j = some zMax ∧
      extRun ys seed = j - seed ∧
      (zMax.leavesUp leave →
        zMax.departureIndex? .up xs.toAltSeq.items = some (j - 1) ∧
        zMax.departureIndex? .up ys = some (j - 1)) ∧
      (zMax.leavesDown leave →
        zMax.departureIndex? .down xs.toAltSeq.items = some (j - 1) ∧
        zMax.departureIndex? .down ys = some (j - 1)) := by
  have hjle := (window?_info hw).2.2.2.1
  have hsy := firstSeedFrom_prefix hpre hseed
  have hwy : Center.window? ys seed j = some zMax := by
    rw [window?_prefix hpre hjle, hw]
  have hex := (extRun_eq_of_not_extendsWith hpre hw hlv hnot).2
  have hor := zigzag_departureIndex?_or_eq_some_of_ge_four xs hw hlv hnot hge4
  refine ⟨hsy, hwy, hex, ?_, ?_⟩
  · intro hup
    have hdn_none : zMax.departureIndex? .down xs.toAltSeq.items = none := by
      cases hd : zMax.departureIndex? .down xs.toAltSeq.items with
      | none => rfl
      | some kd =>
        have hkd := (zigzag_departureIndex?_eq_stop_sub_one xs hw hd).1
        rw [(window?_info hw).2.1] at hkd
        subst hkd
        have hth := (departureIndex?_eq_some_iff zMax .down xs.toAltSeq.items (j - 1)).mp hd
        have hsh := ((thirdAt_iff zMax .down xs.toAltSeq.items (j - 1)).mp hth).2.1
        obtain ⟨_, _, bk, _, hbk, _, hev⟩ := (thirdShapeAt_down_iff zMax xs.toAltSeq.items (j - 1)).mp hsh
        rw [show j - 1 + 1 = j by omega, hlv] at hbk
        injection hbk with hbk_eq
        subst hbk_eq
        exact False.elim (lt_asymm (lt_of_le_of_lt zMax.core.ordered hup)
          (lt_of_le_of_lt leave.range.ordered hev.2.2))
    cases hu : zMax.departureIndex? .up xs.toAltSeq.items with
    | none => rw [hu, hdn_none] at hor; cases hor
    | some ku =>
      rw [hu] at hor
      have hku : ku = j - 1 := Option.some.inj hor
      subst hku
      exact ⟨rfl, departureIndex?_prefix hpre hu⟩
  · intro hdn
    have hup_none : zMax.departureIndex? .up xs.toAltSeq.items = none := by
      cases hu : zMax.departureIndex? .up xs.toAltSeq.items with
      | none => rfl
      | some ku =>
        have hku := (zigzag_departureIndex?_eq_stop_sub_one xs hw hu).1
        rw [(window?_info hw).2.1] at hku
        subst hku
        have hth := (departureIndex?_eq_some_iff zMax .up xs.toAltSeq.items (j - 1)).mp hu
        have hsh := ((thirdAt_iff zMax .up xs.toAltSeq.items (j - 1)).mp hth).2.1
        obtain ⟨_, _, bk, _, hbk, _, hev⟩ := (thirdShapeAt_up_iff zMax xs.toAltSeq.items (j - 1)).mp hsh
        rw [show j - 1 + 1 = j by omega, hlv] at hbk
        injection hbk with hbk_eq
        subst hbk_eq
        exact False.elim (lt_asymm (lt_of_le_of_lt zMax.core.ordered hev.2.2)
          (lt_of_le_of_lt leave.range.ordered hdn))
    rw [hup_none] at hor
    exact ⟨hor, departureIndex?_prefix hpre hor⟩

end

end ChanLab.Tower
