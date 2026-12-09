module

public import Chan.Defs.Signal.RhythmTimeline
public import Chan.Proofs.DirectionReadersStructure
import Chan.Proofs.CenterBasics
import Chan.Proofs.DirectionReadersDefs
import Chan.Proofs.SecondPointCandidatesDefs
import Chan.Proofs.SecondPointCandidatesMirror
import Chan.Proofs.OrderIntervals
import Chan.Proofs.InterfaceLaws

/-! # 买卖点谓词族基础性质

本文件收录 `Chan/Defs/Signal/` 买卖点谓词族的定理，主题包括分解与阶段不变量、各类买卖点之间的蕴含与互斥、单层买卖镜像，以及结构完备性的两种读法与二类点最强档在另一视角上的三类点条件。
各条的前提以签名为准。 -/

namespace Chan.Proofs.SignalBasics

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal
open Chan.Proofs.DirectionReadersStructure

universe u

@[expose] public section

/-- 三阶段节奏的镜像映射：底与顶互换，中间保持不变。 -/
def rhythmDual : Rhythm → Rhythm
  | .bottom => .top
  | .middle => .middle
  | .top => .bottom

/-- 结构完备性读法 R1（价格类型 `P : Type`）：对分解 `d` 中每个 `classifyTrend b ≠ none` 的完成块 `b` 及其每个端点 `e ∈ {b.first, b.stop}`，
只要 `d.marks.head? ≠ some e`，便存在某个观察起点 `o` 使 `d.reorigin? o = some d'`，
以及某个力度判定 `judge` 与方向 `side`，使 `d'` 在切点 `e` 处满足 `firstPoint`、`secondStrength?` 有值、
`thirdPoint` 或在线震荡点 `oscillationPoint` 之一。 -/
def StructuralCompletenessR1 {P : Type} [LinearOrder P] (d : Decomposition P) : Prop :=
  ∀ b ∈ d.ledger.completed, classifyTrend b ≠ none →
    ∀ e, (e = b.first ∨ e = b.stop) → d.marks.head? ≠ some e →
      ∃ o d', d.reorigin? o = some d' ∧ ∃ (judge : StrengthJudge P) (side : Dir),
        firstPoint d' judge side e = true ∨ (secondStrength? d' judge side e).isSome = true ∨
        thirdPoint d' side e = true ∨ oscillationPoint d' side e = true

/-- 结构完备性读法 R2（价格类型 `P : Type`）：对分解 `d` 中每个 `classifyTrend b ≠ none` 的完成块 `b`，
存在与 `d` 同段表（`d'.steps = d.steps`）的分解 `d'`、力度判定 `judge` 与方向 `side`，
使 `d'` 在完成块终点 `b.stop` 处满足 `firstPoint`、`secondStrength?` 有值、
`thirdPoint` 或在线震荡点 `oscillationPoint` 之一。 -/
def StructuralCompletenessR2 {P : Type} [LinearOrder P] (d : Decomposition P) : Prop :=
  ∀ b ∈ d.ledger.completed, classifyTrend b ≠ none →
    ∃ d' : Decomposition P, d'.steps = d.steps ∧ ∃ (judge : StrengthJudge P) (side : Dir),
      firstPoint d' judge side b.stop = true ∨ (secondStrength? d' judge side b.stop).isSome = true ∨
      thirdPoint d' side b.stop = true ∨ oscillationPoint d' side b.stop = true

end

public section

section Invariants

variable {P : Type u} [LinearOrder P]

/-- 若 `d.recent since cut = some z`，则 `z` 在账本中枢表内，满足起点与三段成核边界，且与 `d.steps` 切片一致。 -/
theorem recent_spec (d : Decomposition P) (since cut : Nat) (z : Center P)
    (h : d.recent since cut = some z) :
    z ∈ d.ledger.centers ∧
    since ≤ z.start ∧
    z.start + 3 ≤ cut ∧
    z.stop ≤ d.steps.length ∧
    d.steps.extract z.start z.stop = z.cover := by
  unfold Decomposition.recent at h
  have hmem := List.mem_of_getLast? h
  rw [List.mem_filter] at hmem
  obtain ⟨hcz, hpred⟩ := hmem
  simp only [decide_eq_true_eq] at hpred
  obtain ⟨hstop, hex⟩ := d.ledger.actual z hcz
  exact ⟨hcz, hpred.1, hpred.2, hstop, hex⟩

private theorem pairwise_getLast?_eq_or_rel {α : Type _} {R : α → α → Prop} {l : List α} {x y : α}
    (hp : l.Pairwise R) (hx : x ∈ l) (hy : l.getLast? = some y) :
    x = y ∨ R x y := by
  obtain ⟨init, rfl⟩ := List.getLast?_eq_some_iff.mp hy
  rw [List.mem_append, List.mem_singleton] at hx
  rcases hx with hinit | rfl
  · right
    exact (List.pairwise_append.mp hp).2.2 x hinit y List.mem_cons_self
  · exact Or.inl rfl

/-- 固定观察起点 `since`，当 `cut₁ ≤ cut₂` 且 `d.recent since cut₁ = some z₁`、
`d.recent since cut₂ = some z₂` 时，必有 `z₁ = z₂` 或 `z₁.stop ≤ z₂.start`。 -/
theorem recent_mono (d : Decomposition P) (since cut₁ cut₂ : Nat) (z₁ z₂ : Center P)
    (hle : cut₁ ≤ cut₂)
    (h₁ : d.recent since cut₁ = some z₁)
    (h₂ : d.recent since cut₂ = some z₂) :
    z₁ = z₂ ∨ z₁.stop ≤ z₂.start := by
  obtain ⟨hmem₁, hsince₁, hcut₁, _, _⟩ := recent_spec d since cut₁ z₁ h₁
  have hpw : (d.ledger.centers.filter fun w => decide (since ≤ w.start ∧ w.start + 3 ≤ cut₂)).Pairwise
      (fun a b => a.stop ≤ b.start) :=
    d.ledger.chronological.sublist (List.filter_sublist)
  have hmem₂ : z₁ ∈ d.ledger.centers.filter fun w => decide (since ≤ w.start ∧ w.start + 3 ≤ cut₂) := by
    rw [List.mem_filter]
    exact ⟨hmem₁, by simp only [decide_eq_true_eq]; omega⟩
  exact pairwise_getLast?_eq_or_rel hpw hmem₂ h₂

/-- `d.prices? i` 有值当且仅当下标 `i` 严格小于 `d.steps.length`。 -/
theorem prices?_isSome_iff (d : Decomposition P) (i : Nat) :
    (d.prices? i).isSome = true ↔ i < d.steps.length := by
  by_cases hi : i < d.steps.length <;> simp [Decomposition.prices?, hi]

/-- 若 `d.prices? i = some (en, ex)`，则存在对应段 `s`，使 `(en, ex)` 等于 `(s.entry, s.exit)` 且落在 `s.range` 内。 -/
theorem prices?_eq_some_spec (d : Decomposition P) (i : Nat) (en ex : P)
    (h : d.prices? i = some (en, ex)) :
    ∃ s, d.steps[i]? = some s ∧
      en = s.entry ∧ ex = s.exit ∧
      s.range.lo ≤ en ∧ en ≤ s.range.hi ∧
      s.range.lo ≤ ex ∧ ex ≤ s.range.hi := by
  unfold Decomposition.prices? at h
  by_cases hi : i < d.steps.length
  · simp only [hi, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    let p := d.ledger.price ⟨i, hi⟩
    refine ⟨d.steps[i]'hi, List.getElem?_eq_getElem hi, p.bound.1, p.bound.2,
      p.entryInside.1, p.entryInside.2, p.exitInside.1, p.exitInside.2⟩
  · simp [hi] at h

/-- `phaseAt d cut` 有值当且仅当切点 `cut` 落在 `[d.origin, d.steps.length]` 内。 -/
theorem phaseAt_isSome_iff (d : Decomposition P) (cut : Nat) :
    (phaseAt d cut).isSome = true ↔ d.origin ≤ cut ∧ cut ≤ d.steps.length := by
  unfold phaseAt
  by_cases hbound : cut < d.origin ∨ d.steps.length < cut
  · have hcond : (cut < d.origin || d.steps.length < cut) = true := by
      simpa [Bool.or_eq_true, decide_eq_true_eq] using hbound
    simp only [hcond, ↓reduceIte, Option.isSome_none, Bool.false_eq_true]
    exact ⟨False.elim, fun h => by omega⟩
  · have hle : d.origin ≤ cut ∧ cut ≤ d.steps.length := by omega
    have hcond : (cut < d.origin || d.steps.length < cut) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    cases hr : d.recent d.origin cut with
    | none => simp [hle]
    | some z =>
      by_cases hcz : cut ≤ z.stop
      · simp [hcz, hle]
      · have hzspec := recent_spec d d.origin cut z hr
        have hlt : cut - 1 < d.steps.length := by omega
        simp only [hcz, ↓reduceIte, List.getElem?_eq_getElem hlt]
        by_cases he : z.extendsWith (d.steps[cut - 1]'hlt) <;> simp [he, hle]

/-- 在分解的观察起点 `d.origin` 处，`phaseAt` 恒返回 `some .transition`。 -/
theorem phaseAt_origin (d : Decomposition P) :
    phaseAt d d.origin = some .transition := by
  have hrec : d.recent d.origin d.origin = none := by
    unfold Decomposition.recent
    have hnil : (d.ledger.centers.filter fun z =>
        decide (d.origin ≤ z.start ∧ z.start + 3 ≤ d.origin)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro z _
      simp only [decide_eq_true_eq]
      omega
    rw [hnil]
    rfl
  simp [phaseAt, hrec, d.ledger.originBounded]

/-- 对价格类型 `P : Type` 上的任意分解 `d`、力度判定 `judge` 与方向 `side`，在切点 `0` 处 `firstPoint`、
`thirdPoint` 与在线震荡点 `oscillationPoint` 均为 `false`，且 `secondStrength?` 为 `none`。 -/
theorem cut_zero_no_signal {P : Type} [LinearOrder P]
    (d : Decomposition P) (judge : StrengthJudge P) (side : Dir) :
    firstPoint d judge side 0 = false ∧
    secondStrength? d judge side 0 = none ∧
    thirdPoint d side 0 = false ∧
    oscillationPoint d side 0 = false := by
  refine ⟨?_, by simp [secondStrength?], by simp [thirdPoint, thirdGeometry], by simp [oscillationPoint]⟩
  unfold firstPoint
  rw [Bool.and_eq_false_iff]
  right
  rw [List.any_eq_false]
  intro b _
  cases hrev : b.centers.reverse with
  | nil => simp
  | cons z rest =>
    cases rest with
    | nil => simp
    | cons prev _ =>
      cases d.closingDir? 0 <;> cases d.prices? 0 <;> simp

end Invariants

section ThirdPointImplications

variable {P : Type u} [LinearOrder P]

/-- `thirdPoint d side cut = true` 蕴含 `2 ≤ cut`、切点 `cut` 处于离开阶段（`some .departure`）、
切点 `cut - 2` 处于震荡阶段（`some .oscillation`），
且存在中枢 `z` 使 `d.recent d.origin cut = some z` 且 `z.thirdAt side d.steps (cut - 2) = true`。 -/
theorem thirdPoint_implies_thirdAt (d : Decomposition P) (side : Dir) (cut : Nat)
    (h : thirdPoint d side cut = true) :
    2 ≤ cut ∧
    phaseAt d cut = some .departure ∧
    phaseAt d (cut - 2) = some .oscillation ∧
    ∃ z, d.recent d.origin cut = some z ∧ z.thirdAt side d.steps (cut - 2) = true := by
  unfold thirdPoint at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hgeom, hdep⟩, hosc⟩ := h
  unfold thirdGeometry at hgeom
  by_cases hlt : cut < 2
  · simp [hlt] at hgeom
  · simp only [hlt, ↓reduceIte] at hgeom
    cases hr : d.recent d.origin cut with
    | none => simp [hr] at hgeom
    | some z =>
      cases hp : d.prices? (cut - 2) with
      | none => simp [hr, hp] at hgeom
      | some pr =>
        rcases pr with ⟨entry, _⟩
        simp only [hr, hp, Bool.and_eq_true] at hgeom
        exact ⟨by omega, hdep, hosc, z, rfl, hgeom.1⟩

/-- 正式第三类买点为真蕴含正深度、`2 ≤ cut`，且最近中枢在 `cut - 2` 处满足向上 `thirdAt`。 -/
theorem isThirdBuy_implies_thirdAt (d : Decomposition P) (cut : Nat)
    (h : isThirdBuy d cut = true) :
    0 < d.depth ∧ 2 ≤ cut ∧
    ∃ z, d.recent d.origin cut = some z ∧ z.thirdAt .up d.steps (cut - 2) = true := by
  unfold isThirdBuy at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hcut, _, _, hz⟩ := thirdPoint_implies_thirdAt d .up cut h.2
  exact ⟨h.1, hcut, hz⟩

/-- 正式第三类卖点为真蕴含正深度、`2 ≤ cut`，且最近中枢在 `cut - 2` 处满足向下 `thirdAt`。 -/
theorem isThirdSell_implies_thirdAt (d : Decomposition P) (cut : Nat)
    (h : isThirdSell d cut = true) :
    0 < d.depth ∧ 2 ≤ cut ∧
    ∃ z, d.recent d.origin cut = some z ∧ z.thirdAt .down d.steps (cut - 2) = true := by
  unfold isThirdSell at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hcut, _, _, hz⟩ := thirdPoint_implies_thirdAt d .down cut h.2
  exact ⟨h.1, hcut, hz⟩

/-- 类第三类买点为真蕴含零深度、`2 ≤ cut`，且最近中枢在 `cut - 2` 处满足向上 `thirdAt`。 -/
theorem isPseudoThirdBuy_implies_thirdAt (d : Decomposition P) (cut : Nat)
    (h : isPseudoThirdBuy d cut = true) :
    d.depth = 0 ∧ 2 ≤ cut ∧
    ∃ z, d.recent d.origin cut = some z ∧ z.thirdAt .up d.steps (cut - 2) = true := by
  unfold isPseudoThirdBuy at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hcut, _, _, hz⟩ := thirdPoint_implies_thirdAt d .up cut h.2
  exact ⟨h.1, hcut, hz⟩

/-- 类第三类卖点为真蕴含零深度、`2 ≤ cut`，且最近中枢在 `cut - 2` 处满足向下 `thirdAt`。 -/
theorem isPseudoThirdSell_implies_thirdAt (d : Decomposition P) (cut : Nat)
    (h : isPseudoThirdSell d cut = true) :
    d.depth = 0 ∧ 2 ≤ cut ∧
    ∃ z, d.recent d.origin cut = some z ∧ z.thirdAt .down d.steps (cut - 2) = true := by
  unfold isPseudoThirdSell at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hcut, _, _, hz⟩ := thirdPoint_implies_thirdAt d .down cut h.2
  exact ⟨h.1, hcut, hz⟩

/-- 在同侧与同切点上，正式三类点与类三类点按深度互斥，且两者之并恰等于 `thirdPoint`。 -/
theorem thirdPoint_depth_partition (d : Decomposition P) (cut : Nat) :
    (isThirdBuy d cut = true ∨ isPseudoThirdBuy d cut = true ↔ thirdPoint d .up cut = true) ∧
    ¬ (isThirdBuy d cut = true ∧ isPseudoThirdBuy d cut = true) ∧
    (isThirdSell d cut = true ∨ isPseudoThirdSell d cut = true ↔ thirdPoint d .down cut = true) ∧
    ¬ (isThirdSell d cut = true ∧ isPseudoThirdSell d cut = true) := by
  unfold isThirdBuy isPseudoThirdBuy isThirdSell isPseudoThirdSell
  cases d.depth <;> simp

end ThirdPointImplications

section FirstAndSecondImplications

variable {P : Type u} [LinearOrder P]

private theorem center_stop_ge_start_add_three (z : Center P) : z.start + 3 ≤ z.stop := by
  unfold Center.stop Center.cover
  simp only [List.length_cons]
  omega

/-- 一类点为真蕴含切点等于观察起点、处于中阴且不少于 `8`，并存在完成的反向趋势块、最后两枢、收笔与出核条件以及使 `judge` 为真的连接段。 -/
theorem firstPoint_implies_structure_and_judge (d : Decomposition P) (judge : StrengthJudge P)
    (side : Dir) (cut : Nat) (h : firstPoint d judge side cut = true) :
    cut = d.origin ∧
    phaseAt d cut = some .transition ∧
    8 ≤ cut ∧
    ∃ b ∈ d.ledger.completed,
      b.stop = cut ∧
      classifyTrend b = some (match side with | .up => .downtrend | .down => .uptrend) ∧
      ∃ z prev rest entry lastPrice,
        b.centers.reverse = z :: prev :: rest ∧
        d.closingDir? (cut - 1) = some side.flip ∧
        d.prices? (cut - 1) = some (entry, lastPrice) ∧
        z.stop < cut ∧ prev.stop < z.start ∧
        firstExit z side.flip lastPrice = true ∧
        ∃ i connector,
          prev.stop ≤ i ∧ i < z.start ∧
          d.steps[i]? = some connector ∧
          connector.dir = side.flip ∧
          judge d z i (cut - 1) = true := by
  unfold firstPoint at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  obtain ⟨⟨horig, hphase⟩, b, hb, ⟨hbstop, hct⟩, hbody⟩ := h
  cases hrev : b.centers.reverse with
  | nil => simp [hrev] at hbody
  | cons z tail =>
    cases tail with
    | nil => simp [hrev] at hbody
    | cons prev rest =>
      cases hcl : d.closingDir? (cut - 1) with
      | none => simp [hrev, hcl] at hbody
      | some closing =>
        cases hp : d.prices? (cut - 1) with
        | none => simp [hrev, hcl, hp] at hbody
        | some pr =>
          rcases pr with ⟨entry, lastPrice⟩
          simp only [hrev, hcl, hp, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hbody
          obtain ⟨⟨⟨hzstop, hprevstop, hclose⟩, hexit⟩, n, hn, hconn⟩ := hbody
          rw [List.mem_range] at hn
          cases hget : d.steps[prev.stop + n]? with
          | none => simp [hget] at hconn
          | some connector =>
            simp only [hget, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at hconn
            have hz3 := center_stop_ge_start_add_three z
            have hp3 := center_stop_ge_start_add_three prev
            subst hclose
            refine ⟨horig, hphase, by omega, b, hb, hbstop, by cases side <;> exact hct,
              z, prev, rest, entry, lastPrice, hrev, rfl, rfl, hzstop, hprevstop, hexit,
              prev.stop + n, connector, by omega, by omega, hget, hconn.1, hconn.2⟩

/-- 对价格类型 `P : Type`，`secondStrength? d judge side cut = some st` 蕴含 `3 ≤ cut`、`10 ≤ cut`、
`10 ≤ d.steps.length`、`cut = d.origin + 2`、切点 `cut` 处于中阴，且切点 `cut - 2` 处同侧 `firstPoint` 为真。 -/
theorem secondStrength_some_implies_firstPoint {P : Type} [LinearOrder P]
    (d : Decomposition P) (judge : StrengthJudge P)
    (side : Dir) (cut : Nat) (st : SecondStrength)
    (h : secondStrength? d judge side cut = some st) :
    3 ≤ cut ∧
    10 ≤ cut ∧
    10 ≤ d.steps.length ∧
    cut = d.origin + 2 ∧
    firstPoint d judge side (cut - 2) = true ∧
    phaseAt d cut = some .transition := by
  have hfp : firstPoint d judge side (cut - 2) = true := by
    cases hf : firstPoint d judge side (cut - 2) with
    | true => rfl
    | false =>
      rw [Chan.Proofs.SecondPointCandidatesDefs.main_none_of_not_firstPoint d judge side cut hf] at h
      cases h
  have hcut3 : 3 ≤ cut := by
    by_contra hlt
    have hlt' : cut < 3 := by omega
    simp [secondStrength?, hlt'] at h
  have hphase : phaseAt d cut = some .transition := by
    by_contra hne
    have hne' : (phaseAt d cut != some .transition) = true := by
      simp [bne_iff_ne, hne]
    simp [secondStrength?, hne'] at h
  obtain ⟨horig, _, h8, _⟩ := firstPoint_implies_structure_and_judge d judge side (cut - 2) hfp
  have hlen : cut ≤ d.steps.length :=
    ((phaseAt_isSome_iff d cut).mp (by simp [hphase])).2
  exact ⟨hcut3, by omega, by omega, by omega, hfp, hphase⟩

/-- 对价格类型 `P : Type`，`isSecondBuy d judge cut = true` 蕴含 `3 ≤ cut` 且切点 `cut - 2` 处 `isFirstBuy` 为真。 -/
theorem isSecondBuy_implies_isFirstBuy {P : Type} [LinearOrder P]
    (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat)
    (h : isSecondBuy d judge cut = true) :
    3 ≤ cut ∧ isFirstBuy d judge (cut - 2) = true := by
  obtain ⟨st, hst⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨h3, _, _, _, hfp, _⟩ := secondStrength_some_implies_firstPoint d judge .up cut st hst
  exact ⟨h3, hfp⟩

/-- 对价格类型 `P : Type`，
`isSecondSell d judge cut = true` 蕴含 `3 ≤ cut` 且切点 `cut - 2` 处 `isFirstSell` 为真。 -/
theorem isSecondSell_implies_isFirstSell {P : Type} [LinearOrder P]
    (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat)
    (h : isSecondSell d judge cut = true) :
    3 ≤ cut ∧ isFirstSell d judge (cut - 2) = true := by
  obtain ⟨st, hst⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨h3, _, _, _, hfp, _⟩ := secondStrength_some_implies_firstPoint d judge .down cut st hst
  exact ⟨h3, hfp⟩

/-- 对价格类型 `P : Type`，
`secondStrength? d judge side cut = some .strongest` 蕴含存在中枢 `z`（`d.recent 0 (cut - 2) = some z`）与段 `rebound`（下标 `cut - 2`，
方向 `side`）、`test`（下标 `cut - 1`，方向 `side.flip`），
满足 `ahead side (edge side.flip test.range) (edge side z.core) = true`（回试全段严格越过 `z.core` 对应边界），
且 `z.start + 3 ≤ cut - 2` 与 `z.stop < cut - 2`。 -/
theorem secondStrength_strongest_implies_departure_ge_seed_add_three {P : Type} [LinearOrder P]
    (d : Decomposition P) (judge : StrengthJudge P) (side : Dir) (cut : Nat)
    (h : secondStrength? d judge side cut = some .strongest) :
    ∃ z rebound test,
      d.recent 0 (cut - 2) = some z ∧
      d.steps[cut - 2]? = some rebound ∧
      d.steps[cut - 1]? = some test ∧
      rebound.dir = side ∧
      test.dir = side.flip ∧
      ahead side (edge side.flip test.range) (edge side z.core) = true ∧
      z.start + 3 ≤ cut - 2 ∧
      z.stop < cut - 2 := by
  have h1 := secondStrength_some_implies_firstPoint d judge side cut .strongest h
  obtain ⟨hcut3, _, _, _, hfp, hphase⟩ := h1
  unfold secondStrength? at h
  have hguard : (decide (cut < 3) || !firstPoint d judge side (cut - 2) ||
      (phaseAt d cut != some .transition)) = false := by
    simp [hfp, hphase]; omega
  simp only [hguard, Bool.false_eq_true, ↓reduceIte] at h
  cases hr : d.steps[cut - 2]? with
  | none => simp [hr] at h
  | some rebound =>
    cases ht : d.steps[cut - 1]? with
    | none => simp [hr, ht] at h
    | some test =>
      cases hp1 : d.prices? (cut - 3) with
      | none => simp [hr, ht, hp1] at h
      | some pr1 =>
        cases hp2 : d.prices? (cut - 1) with
        | none => simp [hr, ht, hp1, hp2] at h
        | some pr2 =>
          cases hz : d.recent 0 (cut - 2) with
          | none => simp [hr, ht, hp1, hp2, hz] at h
          | some z =>
            simp [hr, ht, hp1, hp2, hz] at h
            obtain ⟨hdirs, ha⟩ := h
            have hahead : ahead side (edge side.flip test.range) (edge side z.core) = true := by
              cases h0 : ahead side (edge side.flip test.range) (edge side z.core) with
              | true => rfl
              | false =>
                have hbad := ha h0
                split at hbad <;> cases hbad
            obtain ⟨hzMem, _, hzStart3, _, _⟩ := recent_spec d 0 (cut - 2) z hz
            obtain ⟨_, _, _, b, hb, hbstop, _, z₀, prev, rest, _, _, hrev, _, _, hz₀stop, _⟩ :=
              firstPoint_implies_structure_and_judge d judge side (cut - 2) hfp
            have hpairMem : (b.first, b.stop) ∈ d.marks.zip d.marks.tail := by
              rw [← d.ledger.aligned]
              exact List.mem_map.mpr ⟨b, hb, rfl⟩
            have hbfirstMem : b.first ∈ d.marks := (List.of_mem_zip hpairMem).1
            have hbstopMem : b.stop ∈ d.marks := List.mem_of_mem_tail (List.of_mem_zip hpairMem).2
            have hzStopLe : z.stop ≤ b.stop := by
              rcases d.ledger.respectsCuts z hzMem b.stop hbstopMem with hle | hle
              · omega
              · exact hle
            have hz₀InB : z₀ ∈ b.centers := by
              have : z₀ ∈ b.centers.reverse := by rw [hrev]; exact List.mem_cons_self
              exact List.mem_reverse.mp this
            have hz₀Inside := b.inside z₀ hz₀InB
            have hz₀Mem : z₀ ∈ d.ledger.centers := by
              have hacc := d.ledger.accounts b hb
              rw [← hacc] at hz₀InB
              exact (List.mem_filter.mp hz₀InB).1
            have hz₀3 := center_stop_ge_start_add_three z₀
            have hz3 := center_stop_ge_start_add_three z
            have hzStartGe : b.first ≤ z.start := by
              rcases d.ledger.respectsCuts z hzMem b.first hbfirstMem with hle | hle
              · exact hle
              · exfalso
                have hpw : (d.ledger.centers.filter fun w =>
                    decide (0 ≤ w.start ∧ w.start + 3 ≤ cut - 2)).Pairwise
                    (fun u v => u.stop ≤ v.start) :=
                  d.ledger.chronological.sublist List.filter_sublist
                have hz₀F : z₀ ∈ d.ledger.centers.filter fun w =>
                    decide (0 ≤ w.start ∧ w.start + 3 ≤ cut - 2) := by
                  rw [List.mem_filter]
                  exact ⟨hz₀Mem, by simp only [decide_eq_true_eq]; omega⟩
                rcases pairwise_getLast?_eq_or_rel hpw hz₀F hz with rfl | hrel
                · omega
                · omega
            have hzInB : z ∈ b.centers := by
              rw [← d.ledger.accounts b hb, List.mem_filter]
              exact ⟨hzMem, by simp only [decide_eq_true_eq]; exact ⟨hzStartGe, hzStopLe⟩⟩
            have hlast : b.centers.getLast? = some z₀ := by
              rw [← List.head?_reverse, hrev]; rfl
            have hzStopLt : z.stop < cut - 2 := by
              rcases pairwise_getLast?_eq_or_rel b.ordered hzInB hlast with rfl | hrel
              · exact hz₀stop
              · omega
            exact ⟨z, rebound, test, rfl, rfl, rfl, hdirs.1, hdirs.2, hahead, hzStart3, hzStopLt⟩

end FirstAndSecondImplications

section OverlapAndDisjointness

variable {P : Type u} [LinearOrder P]

/-- 对价格类型 `P : Type`，同一分解 `d` 同一切点 `cut` 上，若 `firstPoint d judge₁ s₁ cut = true`，
则对任意力度判定 `judge₂` 与方向 `s₂` 有 `secondStrength? d judge₂ s₂ cut = none`。 -/
theorem firstPoint_secondStrength_disjoint {P : Type} [LinearOrder P] (d : Decomposition P)
    (judge₁ judge₂ : StrengthJudge P) (s₁ s₂ : Dir) (cut : Nat)
    (h : firstPoint d judge₁ s₁ cut = true) :
    secondStrength? d judge₂ s₂ cut = none := by
  cases hs : secondStrength? d judge₂ s₂ cut with
  | none => rfl
  | some st =>
    exfalso
    have h1 := (firstPoint_implies_structure_and_judge d judge₁ s₁ cut h).1
    have h2 := (secondStrength_some_implies_firstPoint d judge₂ s₂ cut st hs).2.2.2.1
    omega

/-- 同一分解同一切点上，一类点与三类点互斥。 -/
theorem firstPoint_thirdPoint_disjoint (d : Decomposition P) (judge : StrengthJudge P)
    (s₁ s₂ : Dir) (cut : Nat) (h : firstPoint d judge s₁ cut = true) :
    thirdPoint d s₂ cut = false := by
  have hphase := (firstPoint_implies_structure_and_judge d judge s₁ cut h).2.1
  simp [thirdPoint, hphase]

/-- 对价格类型 `P : Type`，同一分解 `d` 同一切点 `cut` 上，若 `secondStrength? d judge s₁ cut = some st`，
则对任意方向 `s₂` 有 `thirdPoint d s₂ cut = false`。 -/
theorem secondStrength_thirdPoint_disjoint {P : Type} [LinearOrder P]
    (d : Decomposition P) (judge : StrengthJudge P)
    (s₁ s₂ : Dir) (cut : Nat) (st : SecondStrength)
    (h : secondStrength? d judge s₁ cut = some st) :
    thirdPoint d s₂ cut = false := by
  have hphase := (secondStrength_some_implies_firstPoint d judge s₁ cut st h).2.2.2.2.2
  simp [thirdPoint, hphase]

/-- 对价格类型 `P : Type`，同一分解 `d` 同一切点 `cut` 上，若 `secondStrength? d judge s₁ cut = some st`，
则对任意方向 `s₂` 有在线震荡点 `oscillationPoint d s₂ cut = false`。 -/
theorem secondStrength_oscillationPoint_disjoint {P : Type} [LinearOrder P]
    (d : Decomposition P) (judge : StrengthJudge P)
    (s₁ s₂ : Dir) (cut : Nat) (st : SecondStrength)
    (h : secondStrength? d judge s₁ cut = some st) :
    oscillationPoint d s₂ cut = false := by
  have hphase := (secondStrength_some_implies_firstPoint d judge s₁ cut st h).2.2.2.2.2
  simp [oscillationPoint, hphase]

/-- 同一分解 `d` 同一切点 `cut` 上，三类点 `thirdPoint` 与在线震荡点 `oscillationPoint` 互斥（不要求两侧方向相同）。 -/
theorem thirdPoint_oscillationPoint_disjoint (d : Decomposition P)
    (s₁ s₂ : Dir) (cut : Nat) (h : thirdPoint d s₁ cut = true) :
    oscillationPoint d s₂ cut = false := by
  have hphase := (thirdPoint_implies_thirdAt d s₁ cut h).2.1
  simp [oscillationPoint, hphase]

/-- 对价格类型 `P : Type`，同一分解 `d` 同一切点 `cut` 上，若买侧 `secondStrength? d judge₁ .up cut = some st`，
则对任意力度判定 `judge₂` 有卖侧 `secondStrength? d judge₂ .down cut = none`。 -/
theorem secondStrength_buy_sell_disjoint {P : Type} [LinearOrder P] (d : Decomposition P)
    (judge₁ judge₂ : StrengthJudge P) (cut : Nat) (st : SecondStrength)
    (h : secondStrength? d judge₁ .up cut = some st) :
    secondStrength? d judge₂ .down cut = none := by
  have hrebound : ∃ rebound, d.steps[cut - 2]? = some rebound ∧ rebound.dir = .up := by
    unfold secondStrength? at h
    split at h
    · cases h
    · cases hr : d.steps[cut - 2]? with
      | none => simp [hr] at h
      | some rebound =>
        cases ht : d.steps[cut - 1]? with
        | none => simp [hr, ht] at h
        | some test =>
          cases hp1 : d.prices? (cut - 3) with
          | none => simp [hr, ht, hp1] at h
          | some pr1 =>
            cases hp2 : d.prices? (cut - 1) with
            | none => simp [hr, ht, hp1, hp2] at h
            | some pr2 =>
              cases hz : d.recent 0 (cut - 2) with
              | none => simp [hr, ht, hp1, hp2, hz] at h
              | some z =>
                simp [hr, ht, hp1, hp2, hz] at h
                exact ⟨rebound, rfl, h.1.1⟩
  obtain ⟨rebound, hr, hdir⟩ := hrebound
  unfold secondStrength?
  split
  · rfl
  · cases d.steps[cut - 1]? <;> cases d.prices? (cut - 3) <;>
      cases d.prices? (cut - 1) <;> cases d.recent 0 (cut - 2) <;>
      simp [hr, hdir]

/-- 同一分解同一切点上，向上第三类点与向下第三类点互斥。 -/
theorem thirdPoint_buy_sell_disjoint (d : Decomposition P) (cut : Nat)
    (h : thirdPoint d .up cut = true) :
    thirdPoint d .down cut = false := by
  cases hd : thirdPoint d .down cut with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨_, _, _, z₁, hz₁, ht₁⟩ := thirdPoint_implies_thirdAt d .up cut h
    obtain ⟨_, _, _, z₂, hz₂, ht₂⟩ := thirdPoint_implies_thirdAt d .down cut hd
    rw [hz₁] at hz₂
    cases hz₂
    exact Chan.Proofs.CenterBasics.thirdAt_up_down_exclusive z₁ d.steps (cut - 2) (cut - 2) ⟨ht₁, ht₂⟩

/-- 对价格类型 `P : Type`，当 `secondStrength? d judge side cut = some .strongest` 时，
对满足 `d.recent 0 (cut - 2) = some z` 的中枢 `z`，必有 `z.thirdAt side d.steps (cut - 2) = false`。 -/
theorem strongest_not_same_center_thirdAt {P : Type} [LinearOrder P]
    (d : Decomposition P) (judge : StrengthJudge P)
    (side : Dir) (cut : Nat)
    (h : secondStrength? d judge side cut = some .strongest) :
    ∀ z, d.recent 0 (cut - 2) = some z → z.thirdAt side d.steps (cut - 2) = false := by
  intro z hz
  obtain ⟨z', _, _, hz', _, _, _, _, _, _, hstop⟩ :=
    secondStrength_strongest_implies_departure_ge_seed_add_three d judge side cut h
  rw [hz'] at hz
  cases hz
  cases ht : z.thirdAt side d.steps (cut - 2) with
  | false => rfl
  | true =>
    exfalso
    have hpos := Chan.Proofs.CenterBasics.thirdShapeAt_position
      (Chan.Proofs.CenterBasics.thirdAt_imp_thirdShapeAt ht)
    omega

end OverlapAndDisjointness

section MirrorSymmetry

variable {P : Type u} [LinearOrder P]

private theorem dualDecomp_prices? {d : Decomposition P} {d' : Decomposition (OrderDual P)}
    (h : IsDualDecomp d d') (i : Nat) :
    d'.prices? i = (d.prices? i).map (fun p => (OrderDual.toDual p.1, OrderDual.toDual p.2)) := by
  unfold Decomposition.prices?
  have hlen : d'.steps.length = d.steps.length := by rw [h.stepsEq, List.length_map]
  by_cases hi : i < d.steps.length
  · have hi' : i < d'.steps.length := by omega
    simp only [hi, hi', ↓reduceDIte, Option.map_some]
    have hbd := (d.ledger.price ⟨i, hi⟩).bound
    have hbd' := (d'.ledger.price ⟨i, hi'⟩).bound
    have hget : d'.steps[i]'hi' = dualSeg (d.steps[i]'hi) := by
      simp [h.stepsEq]
    rw [hbd.1, hbd.2, hbd'.1, hbd'.2, hget]
    rfl
  · have hi' : ¬ i < d'.steps.length := by omega
    simp [hi, hi']

private theorem dualDecomp_recent {d : Decomposition P} {d' : Decomposition (OrderDual P)}
    (h : IsDualDecomp d d') (since cut : Nat) :
    d'.recent since cut = (d.recent since cut).map Center.dual := by
  unfold Decomposition.recent
  rw [h.centersEq, List.filter_map]
  have hcomp : (fun z : Center (OrderDual P) => decide (since ≤ z.start ∧ z.start + 3 ≤ cut)) ∘ Center.dual =
      (fun z : Center P => decide (since ≤ z.start ∧ z.start + 3 ≤ cut)) := by
    funext z; rfl
  rw [hcomp, List.getLast?_map]

private theorem dualDecomp_phaseAt {d : Decomposition P} {d' : Decomposition (OrderDual P)}
    (h : IsDualDecomp d d') (cut : Nat) :
    phaseAt d' cut = phaseAt d cut := by
  unfold phaseAt
  have hlen : d'.steps.length = d.steps.length := by rw [h.stepsEq, List.length_map]
  rw [h.originEq, hlen, dualDecomp_recent h]
  split
  · rfl
  · cases d.recent d.origin cut with
    | none => rfl
    | some z =>
      simp only [Option.map_some, Chan.Proofs.InterfaceLaws.dual_stop]
      split
      · rfl
      · rw [h.stepsEq, List.getElem?_map]
        cases d.steps[cut - 1]? with
        | none => rfl
        | some s =>
          simp only [Option.map_some]
          by_cases he : z.extendsWith s
          · have he' : z.dual.extendsWith (dualSeg s) :=
              (Chan.Proofs.CenterBasics.extendsWith_dual z s).mpr he
            simp [he, he']
          · have he' : ¬ z.dual.extendsWith (dualSeg s) :=
              fun hc => he ((Chan.Proofs.CenterBasics.extendsWith_dual z s).mp hc)
            simp [he, he']

/-- 在单层成对镜像分解 `IsDualDecomp d d'` 下，`thirdGeometry` 满足买卖侧镜像等变。 -/
theorem thirdGeometry_mirror {d : Decomposition P} {d' : Decomposition (OrderDual P)}
    (h : IsDualDecomp d d') (side : Dir) (cut : Nat) :
    thirdGeometry d' side.flip cut = thirdGeometry d side cut := by
  unfold thirdGeometry
  by_cases hlt : cut < 2
  · simp [hlt]
  · simp only [hlt, ↓reduceIte, h.originEq, dualDecomp_recent h, dualDecomp_prices? h]
    cases d.recent d.origin cut with
    | none => rfl
    | some z =>
      cases d.prices? (cut - 2) with
      | none => rfl
      | some pr =>
        rcases pr with ⟨entry, ex⟩
        simp only [Option.map_some, h.stepsEq, Chan.Proofs.InterfaceLaws.dual_stop,
          Chan.Proofs.InterfaceLaws.thirdAt_dual, dir_flip_flip]
        congr 1
        by_cases hstop : (cut - 2 == z.stop) = true
        · simp [hstop]
        · simp only [hstop, Bool.false_eq_true, ↓reduceIte]
          have hex : (d.steps.map dualSeg).extract z.dual.start (cut - 2) =
              (d.steps.extract z.start (cut - 2)).map dualSeg := by
            simp [List.extract, Chan.Proofs.InterfaceLaws.dual_start]
          rw [h.stepsEq, hex]
          cases d.steps.extract z.start (cut - 2) with
          | nil => rfl
          | cons a prior =>
            simp only [List.map_cons, List.map_map]
            have hmap : (Seg.range ∘ dualSeg : Seg P → Bar (OrderDual P)) =
                Chan.Defs.Path.dualBar ∘ Seg.range := by
              funext s; rfl
            have hhull : hullInterval (dualSeg a).range (prior.map (Seg.range ∘ dualSeg)) =
                Chan.Defs.Path.dualBar (hullInterval a.range (prior.map Seg.range)) := by
              rw [hmap, ← List.map_map]
              exact Chan.Proofs.InterfaceLaws.dualBar_hullInterval a.range (prior.map Seg.range)
            rw [hhull]
            simp only [Chan.Defs.Path.dualBar, OrderDual.toDual_le_toDual]
            by_cases h1 : (hullInterval a.range (prior.map Seg.range)).lo ≤ entry <;>
              by_cases h2 : entry ≤ (hullInterval a.range (prior.map Seg.range)).hi <;>
              simp [h1, h2]

/-- 在单层成对镜像分解 `IsDualDecomp d d'` 下，`thirdPoint` 满足买卖侧镜像等变。 -/
theorem thirdPoint_mirror {d : Decomposition P} {d' : Decomposition (OrderDual P)}
    (h : IsDualDecomp d d') (side : Dir) (cut : Nat) :
    thirdPoint d' side.flip cut = thirdPoint d side cut := by
  unfold thirdPoint
  rw [thirdGeometry_mirror h side cut, dualDecomp_phaseAt h cut, dualDecomp_phaseAt h (cut - 2)]

/-- 在单层成对镜像分解 `IsDualDecomp d d'` 下，正式第三类买点 `isThirdBuy` 与正式第三类卖点 `isThirdSell` 互为镜像。 -/
theorem isThirdBuy_mirror {d : Decomposition P} {d' : Decomposition (OrderDual P)}
    (h : IsDualDecomp d d') (cut : Nat) :
    isThirdSell d' cut = isThirdBuy d cut ∧ isThirdBuy d' cut = isThirdSell d cut := by
  unfold isThirdBuy isThirdSell
  rw [h.depthEq]
  exact ⟨congrArg _ (thirdPoint_mirror h .up cut), congrArg _ (thirdPoint_mirror h .down cut)⟩

/-- 在单层成对镜像分解 `IsDualDecomp d d'` 下，类第三类买点 `isPseudoThirdBuy` 与类第三类卖点 `isPseudoThirdSell` 互为镜像。 -/
theorem isPseudoThirdBuy_mirror {d : Decomposition P} {d' : Decomposition (OrderDual P)}
    (h : IsDualDecomp d d') (cut : Nat) :
    isPseudoThirdSell d' cut = isPseudoThirdBuy d cut ∧
    isPseudoThirdBuy d' cut = isPseudoThirdSell d cut := by
  unfold isPseudoThirdBuy isPseudoThirdSell
  rw [h.depthEq]
  exact ⟨congrArg _ (thirdPoint_mirror h .up cut), congrArg _ (thirdPoint_mirror h .down cut)⟩

/-- 在单层成对镜像分解 `IsDualDecomp d d'` 下，
确认版震荡买点 `isConfirmedOscillationBuy` 与确认版震荡卖点 `isConfirmedOscillationSell` 互为镜像。 -/
theorem isConfirmedOscillation_mirror {d : Decomposition P} {d' : Decomposition (OrderDual P)}
    (h : IsDualDecomp d d') (cut : Nat) :
    isConfirmedOscillationSell d' cut = isConfirmedOscillationBuy d cut ∧
    isConfirmedOscillationBuy d' cut = isConfirmedOscillationSell d cut := by
  have hosc : ∀ side, oscillationPoint d' side.flip cut = oscillationPoint d side cut := by
    intro side
    rw [← Chan.Proofs.DirectionReadersDefs.oscillationPointWith_main_eq,
      ← Chan.Proofs.DirectionReadersDefs.oscillationPointWith_main_eq]
    exact oscillationPointWith_mirror readOpen_mirror h side cut
  have hstep : ∀ side, (d'.steps[cut]?).any (fun s => s.dir == side.flip) =
      (d.steps[cut]?).any (fun s => s.dir == side) := by
    intro side
    rw [h.stepsEq, List.getElem?_map]
    cases d.steps[cut]? with
    | none => rfl
    | some s =>
      simp only [Option.map_some, Option.any_some, dualSeg]
      cases s.dir <;> cases side <;> rfl
  unfold isConfirmedOscillationSell isConfirmedOscillationBuy isOscillationSell isOscillationBuy
  exact ⟨by simpa [Dir.flip] using congrArg₂ (· && ·) (hosc .up) (hstep .up),
    by simpa [Dir.flip] using congrArg₂ (· && ·) (hosc .down) (hstep .down)⟩

private theorem dualSeg_inj : Function.Injective (dualSeg (P := P)) := by
  intro s₁ s₂ h
  cases s₁ with
  | mk d₁ r₁ sp₁ en₁ ex₁ he₁ hx₁ =>
    cases s₂ with
    | mk d₂ r₂ sp₂ en₂ ex₂ he₂ hx₂ =>
      cases r₁; cases r₂
      simp only [dualSeg, Chan.Defs.Path.dualBar, Seg.mk.injEq] at h
      obtain ⟨hd, hbar, hsp, hen, hex⟩ := h
      have hd' := dir_flip_inj hd
      have hhi' := OrderDual.toDual.injective (congrArg Bar.lo hbar)
      have hlo' := OrderDual.toDual.injective (congrArg Bar.hi hbar)
      have hen' := OrderDual.toDual.injective hen
      have hex' := OrderDual.toDual.injective hex
      subst hd'; subst hhi'; subst hlo'; subst hsp; subst hen'; subst hex'
      rfl

private theorem center_dual_inj : Function.Injective (Center.dual (P := P)) := by
  intro z₁ z₂ h
  cases z₁ with
  | mk st₁ a₁ b₁ c₁ m₁ sd₁ ex₁ =>
    cases z₂ with
    | mk st₂ a₂ b₂ c₂ m₂ sd₂ ex₂ =>
      simp only [Center.dual, Center.mk.injEq] at h
      obtain ⟨hst, ha, hb, hc, hm⟩ := h
      have ha' := dualSeg_inj ha
      have hb' := dualSeg_inj hb
      have hc' := dualSeg_inj hc
      have hm' := List.map_injective_iff.mpr dualSeg_inj hm
      subst hst; subst ha'; subst hb'; subst hc'; subst hm'
      rfl

/-- 在单层成对镜像分解 `IsDualDecomp d d'` 与对应力度回调 `hj` 下，`constructionOutcome?` 满足买卖侧镜像等变。 -/
theorem constructionOutcome?_mirror {d : Decomposition P} {d' : Decomposition (OrderDual P)}
    (h : IsDualDecomp d d') {jP : StrengthJudge P} {jD : StrengthJudge (OrderDual P)}
    (hj : ∀ z i k, jD d' z.dual i k = jP d z i k) (side : Dir) (cut : Nat) :
    constructionOutcome? d' jD side.flip cut = constructionOutcome? d jP side cut := by
  unfold constructionOutcome?
  have hlen : d'.steps.length = d.steps.length := by rw [h.stepsEq, List.length_map]
  rw [h.originEq, hlen, Chan.Proofs.SecondPointCandidatesMirror.firstPoint_mirror h hj]
  split
  · rfl
  · have hhead : (d'.ledger.centers.filter fun z => decide (d.origin ≤ z.start)).head? =
        ((d.ledger.centers.filter fun z => decide (d.origin ≤ z.start)).head?).map Center.dual := by
      rw [h.centersEq, List.filter_map]
      have hcomp : (fun z : Center (OrderDual P) => decide (d.origin ≤ z.start)) ∘ Center.dual =
          (fun z : Center P => decide (d.origin ≤ z.start)) := by
        funext z; rfl
      rw [hcomp, List.head?_map]
    rw [hhead]
    cases (d.ledger.centers.filter fun z => decide (d.origin ≤ z.start)).head? with
    | none => rfl
    | some z =>
      simp only [Option.map_some, Option.some.injEq]
      congr 1
      apply Chan.Proofs.InterfaceLaws.findSome?_congr
      intro offset _
      have hrec : (d'.recent d.origin (d.origin + offset) = some z.dual) ↔
          (d.recent d.origin (d.origin + offset) = some z) := by
        rw [dualDecomp_recent h]
        cases d.recent d.origin (d.origin + offset) with
        | none => simp
        | some w =>
          simp only [Option.map_some, Option.some.injEq]
          exact ⟨fun heq => center_dual_inj heq, congrArg Center.dual⟩
      have hdec : decide (d'.recent d.origin (d.origin + offset) = some z.dual) =
          decide (d.recent d.origin (d.origin + offset) = some z) := by
        by_cases hr : d.recent d.origin (d.origin + offset) = some z
        · simp [hr, hrec.mpr hr]
        · simp [hr, mt hrec.mp hr]
      rw [hdec]
      cases side <;>
        simp only [h.depthEq, Dir.flip, (isThirdBuy_mirror h _).1, (isThirdBuy_mirror h _).2,
          (isPseudoThirdBuy_mirror h _).1, (isPseudoThirdBuy_mirror h _).2]

/-- 在单层成对镜像分解 `IsDualDecomp d d'` 与对应力度回调 `hj` 下，`rhythmAt?` 经 `Option.map rhythmDual` 映射（互换底与顶，
保持中间阶段与 `none`）。 -/
theorem rhythmAt?_mirror {d : Decomposition P} {d' : Decomposition (OrderDual P)}
    (h : IsDualDecomp d d') {jP : StrengthJudge P} {jD : StrengthJudge (OrderDual P)}
    (hj : ∀ z i k, jD d' z.dual i k = jP d z i k) (cut : Nat) :
    rhythmAt? d' jD cut = (rhythmAt? d jP cut).map rhythmDual := by
  have hup : constructionOutcome? d' jD .up cut = constructionOutcome? d jP .down cut :=
    constructionOutcome?_mirror h hj .down cut
  have hdn : constructionOutcome? d' jD .down cut = constructionOutcome? d jP .up cut :=
    constructionOutcome?_mirror h hj .up cut
  unfold rhythmAt?
  rw [hup, hdn]
  cases constructionOutcome? d jP .up cut with
  | none =>
    cases constructionOutcome? d jP .down cut with
    | none => rfl
    | some v => cases v <;> rfl
  | some u =>
    cases constructionOutcome? d jP .down cut with
    | none => cases u <;> rfl
    | some v => cases u <;> cases v <;> rfl

end MirrorSymmetry

section ReviewAdditions

private def r2Seg0 : Seg ℤ := ⟨.up, ⟨0, 1, by decide⟩, ⟨0, 1, by decide⟩, 0, 1, by decide, by decide⟩
private def r2Seg1 : Seg ℤ := ⟨.down, ⟨0, 1, by decide⟩, ⟨1, 2, by decide⟩, 1, 0, by decide, by decide⟩
private def r2Seg2 : Seg ℤ := ⟨.up, ⟨0, 3, by decide⟩, ⟨2, 3, by decide⟩, 0, 3, by decide, by decide⟩
private def r2Seg3 : Seg ℤ := ⟨.down, ⟨2, 3, by decide⟩, ⟨3, 4, by decide⟩, 3, 2, by decide, by decide⟩

private def r2Steps : List (Seg ℤ) := [r2Seg0, r2Seg1, r2Seg2, r2Seg3]

private def r2Center : Center ℤ :=
  ⟨0, r2Seg0, r2Seg1, r2Seg2, [], by decide, by intro _ h; cases h⟩

private def r2Rule : BlockRule.{0} where
  rank _ xs _ i j := if decide (i = 0 ∧ j = 4 ∧ j ≤ xs.length) then some 0 else none
  confirmed _ xs _ i j := decide (i = 0 ∧ j = 4 ∧ j ≤ xs.length)

private def r2Finished : Finished r2Steps where
  first := 0
  stop := 4
  bounded := by decide +kernel
  centers := [r2Center]
  inside := by decide +kernel
  ordered := by decide +kernel
  accounted := by decide +kernel

private def r2Stage : Decomposition ℤ where
  depth := 1
  rule := r2Rule
  steps := r2Steps
  marks := [0, 4]
  ledger :=
    { validMarks := by decide +kernel
      price := fun i => DirectedEndpoints.fromSeg r2Steps[i.val]
      legal := by decide +kernel
      completed := [r2Finished]
      aligned := rfl
      centers := [r2Center]
      chronological := r2Finished.ordered
      actual := by decide +kernel
      respectsCuts := by decide +kernel
      accounts := by
        intro b hb
        have he := List.mem_singleton.mp hb
        subst b
        decide +kernel
      origin := 0
      originBounded := by decide +kernel }
  closingDir? := fun i => r2Steps[i]?.map Seg.dir
  closingAtBase := fun h => by cases h

private theorem r2_no_signal_at_4 (d' : Decomposition ℤ) (hd' : d'.steps = r2Steps)
    (judge : StrengthJudge ℤ) (side : Dir) :
    ¬ (firstPoint d' judge side 4 = true ∨ (secondStrength? d' judge side 4).isSome = true ∨
      thirdPoint d' side 4 = true ∨ oscillationPoint d' side 4 = true) := by
  rintro (h1 | h2 | h3 | h4)
  · have h8 := (firstPoint_implies_structure_and_judge d' judge side 4 h1).2.2.1
    omega
  · obtain ⟨st, hst⟩ := Option.isSome_iff_exists.mp h2
    have h10 := (secondStrength_some_implies_firstPoint d' judge side 4 st hst).2.1
    omega
  · obtain ⟨_, _, _, z, _, ht⟩ := thirdPoint_implies_thirdAt d' side 4 h3
    have hge := Chan.Proofs.CenterBasics.thirdAt_imp_start_add_three_le ht
    omega
  · unfold oscillationPoint at h4
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
    have hbody := h4.2
    cases hr : d'.recent d'.origin 4 with
    | none => simp [hr] at hbody
    | some z =>
      cases ha : d'.steps[3]? with
      | none => simp [hr, ha] at hbody
      | some a =>
        cases hp : d'.prices? 3 with
        | none => simp [hr, ha, hp] at hbody
        | some pr =>
          simp only [hr, ha, hp, Bool.and_eq_true, decide_eq_true_eq] at hbody
          have hext : z.extendsWith a := hbody.1.2
          obtain ⟨_, _, hz3, hstopLe, hex⟩ := recent_spec d' d'.origin 4 z hr
          rw [hd'] at ha hstopLe hex
          have haeq : a = r2Seg3 := by
            simp [r2Steps] at ha
            exact ha.symm
          subst haeq
          have hst3 := center_stop_ge_start_add_three z
          have hlen4 : r2Steps.length = 4 := rfl
          have hcases : (z.start = 0 ∧ z.stop = 3) ∨ (z.start = 0 ∧ z.stop = 4) ∨
              (z.start = 1 ∧ z.stop = 4) := by omega
          rcases hcases with ⟨hs0, he3⟩ | ⟨hs0, he4⟩ | ⟨hs1, he4⟩
          · rw [hs0, he3] at hex
            have hcov : [r2Seg0, r2Seg1, r2Seg2] = z.a :: z.b :: z.c :: z.more := hex
            simp only [List.cons.injEq] at hcov
            obtain ⟨ha', hb', hc', _⟩ := hcov
            have hcore : z.core = r2Center.core := by
              unfold Center.core r2Center
              congr 1 <;> simp [← ha', ← hb', ← hc']
            rw [Center.extendsWith, hcore] at hext
            exact absurd hext (by decide +kernel)
          · rw [hs0, he4] at hex
            have hcov : [r2Seg0, r2Seg1, r2Seg2, r2Seg3] = z.a :: z.b :: z.c :: z.more := hex
            simp only [List.cons.injEq] at hcov
            obtain ⟨ha', hb', hc', _⟩ := hcov
            have hcore : z.core = r2Center.core := by
              unfold Center.core r2Center
              congr 1 <;> simp [← ha', ← hb', ← hc']
            rw [Center.extendsWith, hcore] at hext
            exact absurd hext (by decide +kernel)
          · rw [hs1, he4] at hex
            have hcov : [r2Seg1, r2Seg2, r2Seg3] = z.a :: z.b :: z.c :: z.more := hex
            simp only [List.cons.injEq] at hcov
            obtain ⟨ha', hb', hc', _⟩ := hcov
            have hseed := z.seed
            rw [← ha', ← hb', ← hc'] at hseed
            exact absurd hseed (by decide +kernel)

/-- 存在整数价格分解 `d : Decomposition ℤ` 使结构完备性读法 `StructuralCompletenessR1 d` 不成立（即在 `StructuralCompletenessR1` 所规定的「同账本任取观察起点、
任取力度判定与方向，检查完成块非首切点端点是否落在 `firstPoint`、`secondStrength?`、
`thirdPoint` 或在线震荡点 `oscillationPoint` 之一」读法下，并非对所有合法分解成立）。 -/
theorem structuralCompletenessR1_false :
    ∃ d : Decomposition ℤ, ¬ StructuralCompletenessR1 d := by
  refine ⟨r2Stage, fun hR1 => ?_⟩
  have hct : classifyTrend r2Finished ≠ none := by decide +kernel
  have hhead : r2Stage.marks.head? ≠ some 4 := by decide +kernel
  obtain ⟨o, d', hre, judge, side, hsig⟩ :=
    hR1 r2Finished List.mem_cons_self hct 4 (Or.inr rfl) hhead
  have hsteps : d'.steps = r2Steps := by
    unfold Decomposition.reorigin? at hre
    split at hre <;> cases hre
    rfl
  exact r2_no_signal_at_4 d' hsteps judge side hsig

/-- 存在整数价格分解 `d : Decomposition ℤ` 使结构完备性读法 `StructuralCompletenessR2 d` 不成立（即在 `StructuralCompletenessR2` 所规定的「允许换成同段表的任一合法分解 `d'`、
任取力度判定与方向，检查有类型完成块终点 `b.stop` 是否落在 `firstPoint`、`secondStrength?`、
`thirdPoint` 或在线震荡点 `oscillationPoint` 之一」读法下，并非对所有合法分解成立）。 -/
theorem structuralCompletenessR2_false :
    ∃ d : Decomposition ℤ, ¬ StructuralCompletenessR2 d := by
  refine ⟨r2Stage, fun hR2 => ?_⟩
  have hct : classifyTrend r2Finished ≠ none := by decide +kernel
  obtain ⟨d', hsteps, judge, side, hsig⟩ := hR2 r2Finished List.mem_cons_self hct
  exact r2_no_signal_at_4 d' hsteps judge side hsig

private theorem getElem?_extract_of_lt {α : Type _} (xs : List α) (s e j : Nat)
    (hj : s + j < e) : (xs.extract s e)[j]? = xs[s + j]? := by
  simp only [List.extract, List.getElem?_take, List.getElem?_drop]
  have hj' : j < e - s := by omega
  simp [hj']

/-- 对价格类型 `P : Type`，
若分解 `d` 在切点 `cut` 处满足 `secondStrength? d judge side cut = some .strongest` 且 `d.recent 0 (cut - 2) = some z`，
同段表分解 `d'`（`d'.steps = d.steps`）满足 `d'.recent d'.origin cut = some z'`、`z'.start = z.start`、
`z'.stop + 1 = cut`，且 `d.steps` 下标 `cut - 3`、`cut - 2`、`cut - 1` 的段 `c`、`rebound`、
`test` 满足 `c.exit = rebound.entry` 与 `rebound.exit = test.entry`，
则 `thirdPoint d' side cut = true`。 -/
theorem strongest_thirdPoint_on_extended_view {P : Type} [LinearOrder P]
    (d d' : Decomposition P) (judge : StrengthJudge P) (side : Dir) (cut : Nat)
    (z z' : Center P) (c rebound test : Seg P)
    (h : secondStrength? d judge side cut = some .strongest)
    (hz : d.recent 0 (cut - 2) = some z)
    (hsteps : d'.steps = d.steps)
    (hz' : d'.recent d'.origin cut = some z')
    (hstart : z'.start = z.start) (hstop : z'.stop + 1 = cut)
    (hc : d.steps[cut - 3]? = some c) (hr : d.steps[cut - 2]? = some rebound)
    (ht : d.steps[cut - 1]? = some test)
    (hcr : c.exit = rebound.entry) (hrt : rebound.exit = test.entry) :
    thirdPoint d' side cut = true := by
  have h10 : 10 ≤ cut := (secondStrength_some_implies_firstPoint d judge side cut .strongest h).2.1
  obtain ⟨z1, r1, t1, hz1, hr1, ht1, _, htdir, hahead, hzge, _⟩ :=
    secondStrength_strongest_implies_departure_ge_seed_add_three d judge side cut h
  rw [hz] at hz1; cases hz1
  rw [hr] at hr1; cases hr1
  rw [ht] at ht1; cases ht1
  obtain ⟨_, _, _, _, hexZ⟩ := recent_spec d 0 (cut - 2) z hz
  obtain ⟨hz'Mem, horigLe, _, _, hexZ'⟩ := recent_spec d' d'.origin cut z' hz'
  have hz3 := center_stop_ge_start_add_three z
  have hz'3 := center_stop_ge_start_add_three z'
  have hcutLeLen : cut ≤ d'.steps.length := by
    have hlt := (List.getElem?_eq_some_iff.mp ht).1
    rw [hsteps]; omega
  have hgetZ : ∀ j, j < 3 → z.cover[j]? = d.steps[z.start + j]? := by
    intro j hj
    rw [← hexZ, getElem?_extract_of_lt d.steps z.start z.stop j (by omega)]
  have hgetZ' : ∀ j, j < 3 → z'.cover[j]? = d.steps[z.start + j]? := by
    intro j hj
    rw [← hexZ', hsteps, hstart, getElem?_extract_of_lt d.steps z.start z'.stop j (by omega)]
  have haEq : z'.a = z.a := by
    have h0 := (hgetZ' 0 (by omega)).trans (hgetZ 0 (by omega)).symm
    simpa [Center.cover] using h0
  have hbEq : z'.b = z.b := by
    have h1 := (hgetZ' 1 (by omega)).trans (hgetZ 1 (by omega)).symm
    simpa [Center.cover] using h1
  have hcEq : z'.c = z.c := by
    have h2 := (hgetZ' 2 (by omega)).trans (hgetZ 2 (by omega)).symm
    simpa [Center.cover] using h2
  have hcore : z'.core = z.core :=
    Chan.Proofs.InterfaceLaws.bar_ext
      (by simp [Center.core, haEq, hbEq, hcEq])
      (by simp [Center.core, haEq, hbEq, hcEq])
  have hhr' : d'.steps[cut - 2]? = some rebound := by rw [hsteps]; exact hr
  have hht' : d'.steps[cut - 1]? = some test := by rw [hsteps]; exact ht
  have hhc' : d'.steps[cut - 3]? = some c := by rw [hsteps]; exact hc
  have hnotExt : ¬ z'.extendsWith test := by
    rw [Chan.Proofs.CenterBasics.not_extendsWith_iff]
    cases side with
    | up =>
      left
      simp only [ahead, edge, Dir.flip] at hahead
      show z'.core.hi < test.range.lo
      rw [hcore]; exact of_decide_eq_true hahead
    | down =>
      right
      simp only [ahead, edge, Dir.flip] at hahead
      show test.range.hi < z'.core.lo
      rw [hcore]; exact of_decide_eq_true hahead
  have hthirdAt : z'.thirdAt side d'.steps (cut - 2) = true := by
    rw [Chan.Proofs.CenterBasics.thirdAt_iff]
    refine ⟨by omega, ?_, Or.inl (by omega)⟩
    have hsucc : cut - 2 + 1 = cut - 1 := by omega
    cases side with
    | up =>
      rw [Chan.Proofs.CenterBasics.thirdShapeAt_up_iff]
      simp only [ahead, edge, Dir.flip] at hahead
      have hhi : z'.core.hi < test.range.lo := by rw [hcore]; exact of_decide_eq_true hahead
      have hleave : z'.core.hi < rebound.range.hi :=
        lt_of_lt_of_le hhi
          (le_trans test.entryInside.1 (by rw [← hrt]; exact rebound.exitInside.2))
      exact ⟨hexZ', rebound, test, hhr', by rw [hsucc]; exact hht', Or.inl (by omega),
        ⟨hleave, htdir, hhi⟩⟩
    | down =>
      rw [Chan.Proofs.CenterBasics.thirdShapeAt_down_iff]
      simp only [ahead, edge, Dir.flip] at hahead
      have hlo : test.range.hi < z'.core.lo := by rw [hcore]; exact of_decide_eq_true hahead
      have hleave : rebound.range.lo < z'.core.lo :=
        lt_of_le_of_lt
          (le_trans rebound.exitInside.1 (by rw [hrt]; exact test.entryInside.2)) hlo
      exact ⟨hexZ', rebound, test, hhr', by rw [hsucc]; exact hht', Or.inl (by omega),
        ⟨hleave, htdir, hlo⟩⟩
  have hpr' : d'.prices? (cut - 2) = some (rebound.entry, rebound.exit) := by
    have his : (d'.prices? (cut - 2)).isSome = true :=
      (prices?_isSome_iff d' (cut - 2)).mpr (by omega)
    obtain ⟨⟨en, ex⟩, hpeq⟩ := Option.isSome_iff_exists.mp his
    obtain ⟨s, hs, hen, hex, _⟩ := prices?_eq_some_spec d' (cut - 2) en ex hpeq
    rw [hhr'] at hs; cases hs
    rw [hen, hex] at hpeq
    exact hpeq
  have hgeom : thirdGeometry d' side cut = true := by
    unfold thirdGeometry
    have hnotlt : ¬ cut < 2 := by omega
    have hne : (cut - 2 == z'.stop) = false := by
      simp only [beq_eq_false_iff_ne]; omega
    simp only [hnotlt, ↓reduceIte, hz', hpr', hthirdAt, hne, Bool.true_and, Bool.false_eq_true]
    have hcAt : (d'.steps.extract z'.start (cut - 2))[cut - 3 - z'.start]? = some c := by
      rw [getElem?_extract_of_lt d'.steps z'.start (cut - 2) (cut - 3 - z'.start) (by omega)]
      have hidx : z'.start + (cut - 3 - z'.start) = cut - 3 := by omega
      rw [hidx]; exact hhc'
    cases hexp : d'.steps.extract z'.start (cut - 2) with
    | nil => simp [hexp] at hcAt
    | cons hd prior =>
      rw [hexp] at hcAt
      have hcMem : c ∈ hd :: prior := List.mem_of_getElem? hcAt
      have hcont : (hullInterval hd.range (prior.map Seg.range)).contains c.range := by
        rcases List.mem_cons.mp hcMem with hca | hmem
        · rw [hca]
          exact Chan.Proofs.OrderIntervals.hullInterval_contains_head hd.range (prior.map Seg.range)
        · exact Chan.Proofs.OrderIntervals.hullInterval_contains_mem hd.range (prior.map Seg.range)
            (List.mem_map.mpr ⟨c, hmem, rfl⟩)
      simp only [decide_eq_true_eq]
      rw [← hcr]
      exact ⟨le_trans hcont.1 c.exitInside.1, le_trans c.exitInside.2 hcont.2⟩
  have hdep : phaseAt d' cut = some .departure := by
    unfold phaseAt
    have hcond : (cut < d'.origin || d'.steps.length < cut) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    have hnotle : ¬ cut ≤ z'.stop := by omega
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, hz', hnotle, hht', hnotExt]
  have hrec2 : d'.recent d'.origin (cut - 2) = some z' := by
    let L := d'.ledger.centers.filter fun w => decide (d'.origin ≤ w.start ∧ w.start + 3 ≤ cut - 2)
    have hz'InL : z' ∈ L := by
      rw [List.mem_filter]
      exact ⟨hz'Mem, by simp only [decide_eq_true_eq]; omega⟩
    have hne : L ≠ [] := by
      intro hem; rw [hem] at hz'InL; cases hz'InL
    cases hw : L.getLast? with
    | none => exact False.elim (hne (List.getLast?_eq_none_iff.mp hw))
    | some w =>
      have hwRec : d'.recent d'.origin (cut - 2) = some w := hw
      have hw3 := center_stop_ge_start_add_three w
      have hpw : L.Pairwise (fun u v => u.stop ≤ v.start) :=
        d'.ledger.chronological.sublist List.filter_sublist
      have h1 := pairwise_getLast?_eq_or_rel hpw hz'InL hw
      have h2 := recent_mono d' d'.origin (cut - 2) cut w z' (by omega) hwRec hz'
      have hweq : w = z' := by
        rcases h1 with rfl | h1
        · rfl
        · rcases h2 with rfl | h2
          · rfl
          · omega
      rw [hwRec, hweq]
  have hosc : phaseAt d' (cut - 2) = some .oscillation := by
    unfold phaseAt
    have hcond : (cut - 2 < d'.origin || d'.steps.length < cut - 2) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    have hle : cut - 2 ≤ z'.stop := by omega
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, hrec2, hle]
  simp [thirdPoint, hgeom, hdep, hosc]

end ReviewAdditions

end

end Chan.Proofs.SignalBasics
