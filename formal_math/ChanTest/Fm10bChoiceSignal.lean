module

public import Chan.Audit.Separation.CenterChoice
public import Chan.Defs.Signal.Points

/-!
# #2296 语义裁定第 5 项的信号与结构事件关系见证

本模块承接 `2296-witness-r1` 中的 `ChoiceSignal.lean`，直接在测试侧导入
`Chan.Defs.Signal.Points` 与 `Chan.Audit.Separation.CenterChoice`，证明正式信号
`thirdPoint`、`isThirdBuy`、`isThirdSell` 与结构事件 `Center.thirdAt`、对照读法
`fixedFirstPairThirdControl` 之间的蕴含与条件等价定理。
-/

@[expose] public section

namespace ChanTest.Fm10bChoiceSignal

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order Chan.Defs.Signal
open Chan.Audit.Separation.CenterChoice

variable {P : Type _} [LinearOrder P]

/-- 结构第三类事件谓词的公共签名。 -/
abbrev Event (P : Type _) [LinearOrder P] := Center P → Dir → List (Seg P) → Nat → Bool

/-- 以指定事件谓词 `event` 参数化的第三类信号几何条件。 -/
def geometryWith (event : Event P) (d : Decomposition P) (side : Dir) (cut : Nat) : Bool :=
  if cut < 2 then false else
    let i := cut-2
    match d.recent d.origin cut, d.prices? i with
    | some z, some (entry,_) =>
      event z side d.steps i &&
        if i == z.stop then true
        else match d.steps.extract z.start i with
          | [] => false
          | a :: prior =>
            let hull := hullInterval a.range (prior.map Seg.range)
            decide (hull.lo ≤ entry ∧ entry ≤ hull.hi)
    | _, _ => false

/-- 以指定事件谓词 `event` 参数化的第三类信号判定（几何条件加切点阶段切换）。 -/
def pointWith (event : Event P) (d : Decomposition P) (side : Dir) (cut : Nat) : Bool :=
  geometryWith event d side cut && decide (phaseAt d cut = some .departure) &&
    decide (phaseAt d (cut-2) = some .oscillation)

/-- 正式信号 `thirdPoint` 与以 `Center.thirdAt` 实例化的 `pointWith` 定义相等。 -/
theorem actual_point (d : Decomposition P) (side : Dir) (cut : Nat) :
    thirdPoint d side cut = pointWith Center.thirdAt d side cut := rfl

/-- 第 `cut - 3` 段实际终点等于第 `cut - 2` 段实际起点。 -/
def Seam (d : Decomposition P) (cut : Nat) : Prop :=
  ∃ a x b, d.prices? (cut-3) = some (a,x) ∧ d.prices? (cut-2) = some (x,b)

/-- 下标条件 `cut - 2 = z.stop` 或接缝条件 `Seam d cut`。 -/
def StartOK (d : Decomposition P) (z : Center P) (cut : Nat) : Prop :=
  cut-2 = z.stop ∨ Seam d cut

/-- 下标条件 `cut - 2 = z.stop`，或 `d.prices? (cut - 2)` 返回的实际起价落在 `d.steps.extract z.start (cut - 2)` 的凸包区间内。 -/
def EntryOK (d : Decomposition P) (z : Center P) (cut : Nat) : Prop :=
  cut-2 = z.stop ∨
    ∃ (a : Seg P) (prior : List (Seg P)) (x b : P), d.prices? (cut-2) = some (x,b) ∧
      d.steps.extract z.start (cut-2) = a :: prior ∧
      (hullInterval a.range (prior.map Seg.range)).lo ≤ x ∧
        x ≤ (hullInterval a.range (prior.map Seg.range)).hi

/-- `pointWith event d side cut = true` 蕴含存在最近中枢 `z` 使 `event z side d.steps (cut - 2) = true`。 -/
theorem A1With (event : Event P) (d : Decomposition P) (side : Dir) (cut : Nat)
    (h : pointWith event d side cut = true) :
    ∃ z, d.recent d.origin cut = some z ∧ event z side d.steps (cut-2) = true := by
  simp only [pointWith, Bool.and_eq_true] at h
  have hg : geometryWith event d side cut = true := h.1.1
  unfold geometryWith at hg
  split at hg
  · contradiction
  · cases hr : d.recent d.origin cut with
    | none => simp [hr] at hg
    | some z =>
      cases hp : d.prices? (cut-2) with
      | none => simp [hr,hp] at hg
      | some p =>
        cases p
        simp only [hr,hp,Bool.and_eq_true] at hg
        exact ⟨z,rfl,hg.1⟩

/-- `thirdPoint d side cut = true` 蕴含存在最近中枢 `z` 使 `z.thirdAt side d.steps (cut - 2) = true`。 -/
theorem A1 (d : Decomposition P) (side : Dir) (cut : Nat)
    (h : thirdPoint d side cut = true) :
    ∃ z, d.recent d.origin cut = some z ∧ z.thirdAt side d.steps (cut-2) = true :=
  A1With Center.thirdAt d side cut h

/-- `d.recent d.origin cut = some z` 蕴含 `d.origin ≤ z.start` 且 `z.start + 3 ≤ cut`。 -/
theorem recentFacts {d : Decomposition P} {z : Center P} {cut : Nat}
    (h : d.recent d.origin cut = some z) : d.origin ≤ z.start ∧ z.start+3 ≤ cut := by
  unfold Decomposition.recent at h
  obtain ⟨ys, hy⟩ := List.getLast?_eq_some_iff.mp h
  have hm : z ∈ (d.ledger.centers.filter fun x => decide (d.origin ≤ x.start ∧ x.start+3 ≤ cut)) := by
    rw [hy]
    simp
  exact decide_eq_true_eq.mp (List.mem_filter.mp hm).2

/-- 当 `d.recent d.origin cut = some z` 且 `z.start + 3 ≤ i ≤ cut` 时，在较早切点 `i` 处最近中枢仍为 `some z`。 -/
theorem recentAtEarlier {d : Decomposition P} {z : Center P} {i cut : Nat}
    (h : d.recent d.origin cut = some z) (hi : z.start+3 ≤ i) (hic : i ≤ cut) :
    d.recent d.origin i = some z := by
  have hkeep := (recentFacts h).1
  unfold Decomposition.recent at h ⊢
  let p := fun x : Center P => decide (d.origin ≤ x.start ∧ x.start+3 ≤ cut)
  let q := fun x : Center P => decide (d.origin ≤ x.start ∧ x.start+3 ≤ i)
  have hf : (d.ledger.centers.filter p).filter q = d.ledger.centers.filter q := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro a _
    cases hq : q a with
    | false => simp
    | true =>
      have hx : d.origin ≤ a.start ∧ a.start+3 ≤ i := decide_eq_true_eq.mp hq
      have hp : p a = true := decide_eq_true_eq.mpr ⟨hx.1,le_trans hx.2 hic⟩
      simp [hp]
  obtain ⟨ys, hy⟩ := List.getLast?_eq_some_iff.mp h
  change (d.ledger.centers.filter q).getLast? = some z
  change d.ledger.centers.filter p = ys ++ [z] at hy
  have hz : q z = true := decide_eq_true_eq.mpr ⟨hkeep,hi⟩
  rw [← hf, hy, List.filter_append]
  simp [hz]

/-- 若 `d.prices? i = some (a, x)`，则第 `i` 段存在且终点 `x` 落在该段值域内。 -/
theorem price_exit_in {d : Decomposition P} {i : Nat} {a x : P}
    (h : d.prices? i = some (a,x)) :
    ∃ s, d.steps[i]? = some s ∧ s.range.lo ≤ x ∧ x ≤ s.range.hi := by
  unfold Decomposition.prices? at h
  split at h
  · rename_i hi
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    have hx := (d.ledger.price ⟨i,hi⟩).exitInside
    rw [h.2] at hx
    exact ⟨d.steps[i],List.getElem?_eq_getElem hi,hx⟩
  · contradiction

/-- 对任意合法下标 `i < d.steps.length`，`d.prices? i` 返回 `some (entry, exit)`。 -/
theorem prices_some (d : Decomposition P) (i : Nat) (hi : i < d.steps.length) :
    ∃ entry exit, d.prices? i = some (entry,exit) :=
  ⟨(d.ledger.price ⟨i,hi⟩).entry, (d.ledger.price ⟨i,hi⟩).exit,
    by rw [Decomposition.prices?, dite_eq_left hi]⟩

/-- 列表 `a :: bs` 中任意区间 `b` 都包含在 `hullInterval a bs` 内。 -/
theorem hull_mem_bounds (a b : Bar P) (bs : List (Bar P)) (hm : b ∈ a :: bs) :
    (hullInterval a bs).lo ≤ b.lo ∧ b.hi ≤ (hullInterval a bs).hi := by
  induction bs generalizing a b with
  | nil =>
    have hb : b = a := List.mem_singleton.mp hm
    subst b
    exact ⟨le_rfl,le_rfl⟩
  | cons x xs ih =>
    let c : Bar P := ⟨min a.lo x.lo, max a.hi x.hi,
      le_trans (min_le_left _ _) (le_trans a.ordered (le_max_left _ _))⟩
    change (hullInterval c xs).lo ≤ b.lo ∧ b.hi ≤ (hullInterval c xs).hi
    have hc := ih c c List.mem_cons_self
    simp only [List.mem_cons] at hm
    rcases hm with rfl | rfl | hx
    · exact ⟨le_trans hc.1 (min_le_left _ _),le_trans (le_max_left _ _) hc.2⟩
    · exact ⟨le_trans hc.1 (min_le_right _ _),le_trans (le_max_right _ _) hc.2⟩
    · exact ih c b (List.mem_cons_of_mem c hx)

/-- 在 `z.start + 3 ≤ cut - 2` 下，`Seam d cut` 蕴含下标 `cut - 2` 处段的实际起价落在 `d.steps.extract z.start (cut - 2)` 的凸包内。 -/
theorem seam_entryWith (d : Decomposition P) (z : Center P) (cut : Nat)
    (ht : z.start+3 ≤ cut-2) (h : Seam d cut) :
    ∃ a prior x b, d.prices? (cut-2) = some (x,b) ∧
      d.steps.extract z.start (cut-2) = a :: prior ∧
      (hullInterval a.range (prior.map Seg.range)).lo ≤ x ∧
        x ≤ (hullInterval a.range (prior.map Seg.range)).hi := by
  obtain ⟨_, x, b, hp, hc⟩ := h
  obtain ⟨s, hs, hlo, hhi⟩ := price_exit_in hp
  have hbnd : z.start ≤ cut-3 := by omega
  have hlt : cut-3 < cut-2 := by omega
  have hm : s ∈ d.steps.extract z.start (cut-2) := by
    obtain ⟨_, hs'⟩ := List.getElem?_eq_some_iff.mp ((extract_get hbnd hlt).trans hs)
    exact hs' ▸ List.getElem_mem ..
  cases hv : d.steps.extract z.start (cut-2) with
  | nil => simp [hv] at hm
  | cons a prior =>
    have hm' : s.range ∈ a.range :: prior.map Seg.range := by
      rw [hv] at hm
      exact List.mem_map_of_mem hm
    have hh := hull_mem_bounds a.range s.range (prior.map Seg.range) hm'
    exact ⟨a,prior,x,b,hc,rfl,le_trans hh.1 hlo,le_trans hhi hh.2⟩

/-- 在 `z.start + 3 ≤ cut - 2` 下，`StartOK d z cut` 蕴含 `EntryOK d z cut`。 -/
theorem start_entryOK (d : Decomposition P) (z : Center P) (cut : Nat)
    (ht : z.start+3 ≤ cut-2) (h : StartOK d z cut) : EntryOK d z cut :=
  h.imp id (seam_entryWith d z cut ht)

/-- 在最近中枢、事件谓词、时序下界、纯几何条件与 `EntryOK` 同时满足时，`pointWith event d side cut = true`。 -/
theorem A2With (event : Event P) (d : Decomposition P) (side : Dir) (cut : Nat) (z : Center P)
    (hr : d.recent d.origin cut = some z) (he : event z side d.steps (cut-2) = true)
    (ht : z.start+3 ≤ cut-2) (hg : z.thirdShapeAt side d.steps (cut-2) = true)
    (hj : EntryOK d z cut) : pointWith event d side cut = true := by
  obtain ⟨_,_,back,hl,hb,hpos,_,_,ha⟩ := (geom_spec z side d.steps (cut-2)).mp hg
  have hlook := recentFacts hr
  have hbnd : cut ≤ d.steps.length := by
    have hlen := (List.getElem?_eq_some_iff.mp hb).1
    omega
  have hic : cut-2 ≤ cut := by omega
  have hri := recentAtEarlier hr ht hic
  have hstop : cut-2 ≤ z.stop ∧ z.stop < cut := by
    rcases hpos with hp | ⟨hp,_⟩ <;> omega
  have hback : d.steps[cut-1]? = some back := by
    rw [show cut-1 = cut-2+1 by omega]
    exact hb
  have hp0 : phaseAt d (cut-2) = some .oscillation := by
    have hno1 : ¬ (cut-2 < d.origin) := by omega
    have hno2 : ¬ (d.steps.length < cut-2) := by omega
    simp [phaseAt,hno1,hno2,hri,hstop.1]
  have hp1 : phaseAt d cut = some .departure := by
    have hno1 : ¬ (cut < d.origin) := by omega
    have hno2 : ¬ (d.steps.length < cut) := by omega
    have hno3 : ¬ (cut ≤ z.stop) := by omega
    have hn := away_disjoint ha
    simp [phaseAt,hno1,hno2,hr,hno3,hback,hn]
  have hn2 : ¬ (cut < 2) := by omega
  have hg' : geometryWith event d side cut = true := by
    rcases hj with hgap | hseam
    · have hlb := (List.getElem?_eq_some_iff.mp hl).1
      obtain ⟨entry,exit,hpr⟩ := prices_some d _ hlb
      simp only [geometryWith, ite_eq_right hn2, hr, hpr]
      change (event z side d.steps (cut-2) && _) = true
      rw [he]
      simp [hgap]
    · obtain ⟨a,prior,x,b,hp,hv,hlo,hhi⟩ := hseam
      simp [geometryWith,hn2,hr,hp,he,hv,hlo,hhi]
  simp [pointWith,hg',hp0,hp1]

/-- 在最近中枢为 `z`、`z.thirdAt side d.steps (cut - 2) = true` 与 `StartOK d z cut` 下，`thirdPoint d side cut = true`。 -/
theorem A2Minimal (d : Decomposition P) (side : Dir) (cut : Nat) (z : Center P)
    (hr : d.recent d.origin cut = some z)
    (he : z.thirdAt side d.steps (cut-2) = true)
    (hj : StartOK d z cut) : thirdPoint d side cut = true :=
  A2With Center.thirdAt d side cut z hr he (F0_spec.mp he).1
    (first_implies_geom (F0_spec.mp he).2) (start_entryOK d z cut (F0_spec.mp he).1 hj)

/-- 在最近中枢为 `z`、`z.thirdAt side d.steps (cut - 2) = true` 与 `EntryOK d z cut` 下，`thirdPoint d side cut = true`。 -/
theorem A2Hull (d : Decomposition P) (side : Dir) (cut : Nat) (z : Center P)
    (hr : d.recent d.origin cut = some z)
    (he : z.thirdAt side d.steps (cut-2) = true)
    (hj : EntryOK d z cut) : thirdPoint d side cut = true :=
  A2With Center.thirdAt d side cut z hr he (F0_spec.mp he).1
    (first_implies_geom (F0_spec.mp he).2) hj

/-- 在最近中枢为 `z` 下，`thirdPoint d side cut = true` 蕴含 `EntryOK d z cut`。 -/
theorem entry_necessary (d : Decomposition P) (side : Dir) (cut : Nat) (z : Center P)
    (hr : d.recent d.origin cut = some z) (h : thirdPoint d side cut = true) :
    EntryOK d z cut := by
  by_cases hgap : cut-2 = z.stop
  · exact Or.inl hgap
  · right
    rw [actual_point] at h
    simp only [pointWith,Bool.and_eq_true] at h
    have hg := h.1.1
    unfold geometryWith at hg
    split at hg
    · contradiction
    · cases hp : d.prices? (cut-2) with
      | none => simp [hr,hp] at hg
      | some p =>
        obtain ⟨x,b⟩ := p
        cases hv : d.steps.extract z.start (cut-2) with
        | nil => simp [hr,hp,hgap,hv] at hg
        | cons a prior =>
          simp [hr,hp,hgap,hv] at hg
          exact ⟨a,prior,x,b,rfl,rfl,hg.2⟩

/-- 在最近中枢为 `z` 且 `z.thirdAt side d.steps (cut - 2) = true` 下，`thirdPoint d side cut = true` 当且仅当 `EntryOK d z cut`。 -/
theorem exact_entry (d : Decomposition P) (side : Dir) (cut : Nat) (z : Center P)
    (hr : d.recent d.origin cut = some z) (he : z.thirdAt side d.steps (cut-2) = true) :
    thirdPoint d side cut = true ↔ EntryOK d z cut :=
  ⟨entry_necessary d side cut z hr, A2Hull d side cut z hr he⟩

/-- 带显式切点界参数的 `A2Minimal` 版本。 -/
theorem A2 (d : Decomposition P) (side : Dir) (cut : Nat) (z : Center P)
    (hr : d.recent d.origin cut = some z)
    (he : z.thirdAt side d.steps (cut-2) = true)
    (_hcut : 2 ≤ cut ∧ cut ≤ d.steps.length)
    (hj : StartOK d z cut) : thirdPoint d side cut = true :=
  A2Minimal d side cut z hr he hj

/-- 在最近中枢为 `z`、`StartOK d z cut` 与 `0 < d.depth` 下（另带证明中未使用的切点界参数 `_hcut`），`isThirdBuy` 与 `isThirdSell` 分别等价于对应方向的 `z.thirdAt`。 -/
theorem A3 (d : Decomposition P) (cut : Nat) (z : Center P)
    (hr : d.recent d.origin cut = some z)
    (_hcut : 2 ≤ cut ∧ cut ≤ d.steps.length)
    (hj : StartOK d z cut) (hd : 0 < d.depth) :
    (isThirdBuy d cut = true ↔ z.thirdAt .up d.steps (cut-2) = true) ∧
    (isThirdSell d cut = true ↔ z.thirdAt .down d.steps (cut-2) = true) := by
  have h (side : Dir) : thirdPoint d side cut = true ↔ z.thirdAt side d.steps (cut-2) = true := by
    constructor
    · intro hp
      obtain ⟨w, hw, he⟩ := A1 d side cut hp
      rw [hr] at hw
      cases hw
      exact he
    · exact fun he => A2Minimal d side cut z hr he hj
  simpa only [isThirdBuy,isThirdSell,decide_eq_true_eq,Bool.and_eq_true,hd,true_and] using
    And.intro (h .up) (h .down)

/-- 对照谓词的 `A1` 版本：`pointWith fixedFirstPairThirdControl d side cut = true` 蕴含最近中枢处该对照谓词为真。 -/
theorem S4_A1_F1 (d : Decomposition P) (side : Dir) (cut : Nat)
    (h : pointWith fixedFirstPairThirdControl d side cut = true) :
    ∃ z, d.recent d.origin cut = some z ∧ fixedFirstPairThirdControl z side d.steps (cut-2) = true :=
  A1With fixedFirstPairThirdControl d side cut h

/-- 对照谓词的 `A2` 版本：在最近中枢、对照谓词为真与 `StartOK` 下（另带证明中未使用的切点界参数 `_hcut`），`pointWith fixedFirstPairThirdControl d side cut = true`。 -/
theorem S4_A2_F1 (d : Decomposition P) (side : Dir) (cut : Nat) (z : Center P)
    (hr : d.recent d.origin cut = some z) (he : fixedFirstPairThirdControl z side d.steps (cut-2) = true)
    (_hcut : 2 ≤ cut ∧ cut ≤ d.steps.length)
    (hj : StartOK d z cut) : pointWith fixedFirstPairThirdControl d side cut = true :=
  A2With fixedFirstPairThirdControl d side cut z hr he (F1_spec.mp he).1 (F1_spec.mp he).2.2
    (start_entryOK d z cut (F1_spec.mp he).1 hj)

/-- 在最近中枢、对照谓词 `fixedFirstPairThirdControl` 为真与 `StartOK` 下，正式信号 `thirdPoint d side cut = true`。 -/
theorem S4_actual_A2_F1 (d : Decomposition P) (side : Dir) (cut : Nat) (z : Center P)
    (hr : d.recent d.origin cut = some z) (he : fixedFirstPairThirdControl z side d.steps (cut-2) = true)
    (hj : StartOK d z cut) : thirdPoint d side cut = true :=
  A2Minimal d side cut z hr (fixed_implies_first z side d.steps (cut-2) he) hj

end ChanTest.Fm10bChoiceSignal
