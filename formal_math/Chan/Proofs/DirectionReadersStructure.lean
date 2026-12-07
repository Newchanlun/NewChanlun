module

public import Chan.Defs.Base.Segment
public import Chan.Proofs.RealEndpoints
public import Chan.Proofs.InterfaceLaws
public import Chan.Proofs.TowerCloseout
public import Chan.Proofs.DirectionReadersDefs

/-!
# 方向读取的镜像等变、深度 0 一致、塔上奇偶律与下界定理（#2555，Refs #2570）

本模块收纳票 #2555 研究稿 `Structure.lean` 与独审补证 `Agreement.lean`、`Bounds.lean`、
`More.lean`、`Mirror9.lean` 中的全部一般性结构定理，分为五个部分：

1. **镜像等变（`OrderDual` 对偶）**：在成对镜像分解 `Chan.Proofs.DirectionReadersStructure.IsDualDecomp` 下，
   七个单段方向读取器（C1 至 C7）满足 `Chan.Proofs.DirectionReadersStructure.ReaderMirrorEquiv`；
   连接窗整段净方向 `Chan.Proofs.DirectionReadersDefs.net` 满足 `Chan.Proofs.DirectionReadersStructure.net_mirror`；
   在成对镜像分解上，触边读取器等变足以推出震荡点（`Chan.Proofs.DirectionReadersDefs.oscillationPointWith`）等变。
   对参数化一类点（`Chan.Proofs.DirectionReadersDefs.firstPointWith`），定理假设离开与连接读取器等变；
   C8（`Chan.Proofs.DirectionReadersDefs.firstPointNoConnDir`）的读取器假设只涉及离开读取器；
   C9（`Chan.Proofs.DirectionReadersDefs.c9`）固定离开收笔与整窗净向，取 `P : Type`。
   三条一类点镜像定理另假设两侧力度在对应分解、对偶中枢及相同下标上相等。在这些前提下，各自判定等变。
   复用主干 `Chan.Proofs.InterfaceLaws.dir_flip_inj`、`Chan.Proofs.InterfaceLaws.dual_core`、
   `Chan.Proofs.InterfaceLaws.dual_stop`、`Chan.Proofs.InterfaceLaws.zZone_dual` 与
   `Chan.Proofs.InterfaceLaws.dualBar_overlaps`。
   平端偏多反例见 `ChanTest.Fm2555StructureWitnesses.readPriceBiasUp_not_mirror` 与
   `ChanTest.Fm2555StructureWitnesses.readPriceBiasUp_not_mirrorEquiv`。
2. **深度 0 一致**：在任意深度 0 分解上，起笔与收笔及起收一致三者相等
   （`Chan.Proofs.DirectionReadersStructure.depth0_close_eq_open`、
   `Chan.Proofs.DirectionReadersStructure.depth0_openClose_eq_open`）；
   若全部段满足 `Seg.priceDir? = some Seg.dir`（由 `Chan.Defs.Base.Segment.toSeg` 构造的段自动满足，
   见 `Chan.Proofs.DirectionReadersStructure.segment_toSeg_priceDir?`），则 C1 至 C7 全部一致
   （`Chan.Proofs.DirectionReadersStructure.depth0_all_seven_agree_of_aligned`）。
3. **逐对一致域精确表**：对任意分解上起笔与收笔均有值的位置，`Chan.Proofs.DirectionReadersStructure.agreement_exactRow`
   按收笔同异及净价同向、反向或无值分六类给出 C1 至 C7 的完整取值向量。
4. **塔上奇偶律与衔接交替律**：对任意线性序价格、任意块规则、任意交替基底 `AltSeq P` 与
   `LevelTower r .firstSegment base`，只要在正深度 `n + 1` 经 `Chan.Defs.Signal.Decomposition.ofTowerStage?`
   成功提取分解（不要求规范塔或共端折线），有效段上起笔等于收笔当且仅当对应两切点差为奇数
   （`Chan.Proofs.DirectionReadersStructure.tower_open_close_iff_odd`），相邻两有效段满足前段收笔等于后段起笔反向
   （`Chan.Proofs.DirectionReadersStructure.tower_seam_alternates`）；
   奇数块长并附加净价与起笔同向时七者一致
   （`Chan.Proofs.DirectionReadersStructure.tower_all_seven_agree_on_odd_aligned`）。
   与 `ChanTest.Fm10bParity.O1`（单行非末块奇偶刻画上层起笔交替）和 `ChanTest.Fm10bParity.O2`（底层奇长切片首末同向）
   相比，本组定理将底层两端绑定到经塔提取的正深度分解与收笔函数，并覆盖末块与跨块收起接缝。
   奇数块上起收相同但净价不同或无值的反例见 `ChanTest.Fm2555StructureWitnesses`。
5. **底层段数下界**：在深度 1 经塔提取且首行相邻切点间距至少为 3（`Chan.Proofs.DirectionReadersStructure.RowMin`）
   的范围内，存在有效段至少需 3 段（`Chan.Proofs.DirectionReadersStructure.min_base_len_block_three`），
   起收不同至少需 4 段（`Chan.Proofs.DirectionReadersStructure.min_base_len_open_ne_close_block`），
   存在震荡买卖点至少需 9 段（`Chan.Proofs.DirectionReadersStructure.min_base_len_oscillation_nine`），
   震荡切点 `3 ≤ cut ≤ d.steps.length` 且触边段起收不同至少需 10 段
   （`Chan.Proofs.DirectionReadersStructure.min_base_len_oscillation_open_ne_close`）。
   四个下界均不含更深塔或单条规则各自的最优长度。
-/

@[expose] public section

namespace Chan.Proofs.DirectionReadersStructure

open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Base
open Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.RealEndpoints Chan.Proofs.InterfaceLaws Chan.Proofs.DirectionReadersDefs

universe u

/-! ### 1. 镜像等变（OrderDual 对偶） -/

section MirrorEquivariance

variable {P : Type u} [LinearOrder P]

/-- 两个分解（原序与对偶序）满足结构镜像对应关系：层深、切点标记、起点相同，
段表逐段对偶，中枢列表逐个对偶，完成块的首尾与中枢列表对偶匹配，收笔方向逐下标翻转。 -/
structure IsDualDecomp (d : Decomposition P) (d' : Decomposition (OrderDual P)) : Prop where
  depthEq : d'.depth = d.depth
  stepsEq : d'.steps = d.steps.map dualSeg
  marksEq : d'.marks = d.marks
  originEq : d'.origin = d.origin
  centersEq : d'.ledger.centers = d.ledger.centers.map Center.dual
  completedEq : d'.ledger.completed.map (fun b => (b.first, b.stop, b.centers)) =
    d.ledger.completed.map (fun b => (b.first, b.stop, b.centers.map Center.dual))
  closingEq : ∀ i, d'.closingDir? i = (d.closingDir? i).map Dir.flip

/-- 方向读取器的镜像等变性：对任意满足 `Chan.Proofs.DirectionReadersStructure.IsDualDecomp` 的成对分解，
对偶侧读数等于原侧读数经 `Dir.flip` 翻转。 -/
def ReaderMirrorEquiv (rP : DirReader P) (rD : DirReader (OrderDual P)) : Prop :=
  ∀ (d : Decomposition P) (d' : Decomposition (OrderDual P)),
    IsDualDecomp d d' → ∀ i, rD d' i = (rP d i).map Dir.flip

/-- 来源研究稿 `Research2555/Structure.lean`（`dir_flip_flip`）。方向翻转两次还原。
公开 `dir_flip_flip` 与测试道 `ChanTest.Fm10bParity` 私有 `flip_flip` 同题异名（证明道不导入测试道）。 -/
theorem dir_flip_flip (x : Dir) : x.flip.flip = x := by cases x <;> rfl

/-- 来源：研究稿 `Research2555/Structure.lean` 第 46 行，原名 `Research2555.Structure.dir_flip_inj`。
`Chan.Proofs.DirectionReadersStructure.dir_flip_inj` 取主干等价式 `Chan.Proofs.InterfaceLaws.dir_flip_inj` 的 `.mp`，
由翻转后相等推出原方向相等。 -/
theorem dir_flip_inj {x y : Dir} (h : x.flip = y.flip) : x = y :=
  (Chan.Proofs.InterfaceLaws.dir_flip_inj x y).mp h

/-- 来源研究稿 `Research2555/Structure.lean`（`readOpen_mirror`）。C1（起笔方向）镜像等变。 -/
theorem readOpen_mirror : ReaderMirrorEquiv (readOpen (P := P)) (readOpen (P := OrderDual P)) := by
  intro d d' h i
  unfold readOpen
  rw [h.stepsEq, List.getElem?_map]
  cases d.steps[i]? with
  | none => rfl
  | some s => rfl

/-- 来源研究稿 `Research2555/Structure.lean`（`readClose_mirror`）。C2（收笔方向）镜像等变。 -/
theorem readClose_mirror : ReaderMirrorEquiv (readClose (P := P)) (readClose (P := OrderDual P)) := by
  intro d d' h i
  exact h.closingEq i

/-- 来源研究稿 `Research2555/Structure.lean`（`readPrice_mirror`）。C3（净价格方向）镜像等变。 -/
theorem readPrice_mirror : ReaderMirrorEquiv (readPrice (P := P)) (readPrice (P := OrderDual P)) := by
  intro d d' h i
  unfold readPrice
  rw [h.stepsEq, List.getElem?_map]
  cases d.steps[i]? with
  | none => rfl
  | some s =>
    simp only [Option.map_some, Option.bind_some]
    exact priceDir?_dualSeg s

private theorem option_map_eq_some_iff_flip (o : Option Dir) (x : Dir) :
    o.map Dir.flip = some x.flip ↔ o = some x := by
  cases o with
  | none => simp
  | some y =>
    simp only [Option.map_some, Option.some.injEq]
    exact ⟨dir_flip_inj, congrArg Dir.flip⟩

/-- 来源研究稿 `Research2555/Structure.lean`（`readOpenClose_mirror`）。C4（起收一致）镜像等变。 -/
theorem readOpenClose_mirror :
    ReaderMirrorEquiv (readOpenClose (P := P)) (readOpenClose (P := OrderDual P)) := by
  intro d d' h i
  unfold readOpenClose
  rw [readOpen_mirror d d' h i, readClose_mirror d d' h i]
  cases readOpen d i with
  | none => simp
  | some a =>
    cases readClose d i with
    | none => simp
    | some b => cases a <;> cases b <;> rfl

/-- 来源研究稿 `Research2555/Structure.lean`（`readOpenPrice_mirror`）。C5（起价一致）镜像等变。 -/
theorem readOpenPrice_mirror :
    ReaderMirrorEquiv (readOpenPrice (P := P)) (readOpenPrice (P := OrderDual P)) := by
  intro d d' h i
  unfold readOpenPrice
  rw [readOpen_mirror d d' h i, readPrice_mirror d d' h i]
  cases readOpen d i with
  | none => simp
  | some a =>
    cases readPrice d i with
    | none => simp
    | some c => cases a <;> cases c <;> rfl

/-- 来源研究稿 `Research2555/Structure.lean`（`readClosePrice_mirror`）。C6（收价一致）镜像等变。 -/
theorem readClosePrice_mirror :
    ReaderMirrorEquiv (readClosePrice (P := P)) (readClosePrice (P := OrderDual P)) := by
  intro d d' h i
  unfold readClosePrice
  rw [readClose_mirror d d' h i, readPrice_mirror d d' h i]
  cases readClose d i with
  | none => simp
  | some b =>
    cases readPrice d i with
    | none => simp
    | some c => cases b <;> cases c <;> rfl

/-- 来源研究稿 `Research2555/Structure.lean`（`readAllThree_mirror`）。C7（三者全一致）镜像等变。 -/
theorem readAllThree_mirror :
    ReaderMirrorEquiv (readAllThree (P := P)) (readAllThree (P := OrderDual P)) := by
  intro d d' h i
  unfold readAllThree
  rw [readOpen_mirror d d' h i, readClose_mirror d d' h i, readPrice_mirror d d' h i]
  cases readOpen d i with
  | none => simp
  | some a =>
    cases readClose d i with
    | none => simp
    | some b =>
      cases readPrice d i with
      | none => simp
      | some c => cases a <;> cases b <;> cases c <;> rfl

private theorem ahead_dual (side : Dir) (x y : P) :
    ahead side.flip (OrderDual.toDual x) (OrderDual.toDual y) = ahead side x y := by
  cases side <;> simp [ahead, Dir.flip, OrderDual.toDual_lt_toDual]

private theorem edge_dual (side : Dir) (b : Bar P) :
    edge side.flip (dualBar b) = OrderDual.toDual (edge side b) := by
  cases side <;> rfl

private theorem dualCenter_extendsWith (z : Center P) (s : Seg P) :
    z.dual.extendsWith (dualSeg s) ↔ z.extendsWith s := by
  unfold Center.extendsWith
  rw [dual_core]
  exact dualBar_overlaps z.core s.range

private theorem decide_eq_of_iff {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    decide p = decide q := by
  by_cases hp : p
  · simp [hp, h.mp hp]
  · simp [hp, mt h.mpr hp]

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
      simp only [Option.map_some, dual_stop]
      split
      · rfl
      · rw [h.stepsEq, List.getElem?_map]
        cases d.steps[cut - 1]? with
        | none => rfl
        | some s =>
          simp only [Option.map_some]
          by_cases he : z.extendsWith s
          · have he' : z.dual.extendsWith (dualSeg s) := (dualCenter_extendsWith z s).mpr he
            simp [he, he']
          · have he' : ¬ z.dual.extendsWith (dualSeg s) := fun hc => he ((dualCenter_extendsWith z s).mp hc)
            simp [he, he']

/-- 来源研究稿 `Research2555/Structure.lean`（`oscillationPointWith_mirror`）。
在成对镜像分解 `Chan.Proofs.DirectionReadersStructure.IsDualDecomp` 与镜像等变触边读取器下，
`Chan.Proofs.DirectionReadersDefs.oscillationPointWith` 严格镜像等变。 -/
theorem oscillationPointWith_mirror {rP : DirReader P} {rD : DirReader (OrderDual P)}
    (hr : ReaderMirrorEquiv rP rD)
    {d : Decomposition P} {d' : Decomposition (OrderDual P)} (h : IsDualDecomp d d')
    (side : Dir) (cut : Nat) :
    oscillationPointWith rD d' side.flip cut = oscillationPointWith rP d side cut := by
  unfold oscillationPointWith
  rw [dualDecomp_phaseAt h, h.originEq, dualDecomp_recent h, h.stepsEq, List.getElem?_map,
      dualDecomp_prices? h]
  congr 1
  cases d.recent d.origin cut with
  | none => rfl
  | some z =>
    cases d.steps[cut - 1]? with
    | none => rfl
    | some a =>
      cases d.prices? (cut - 1) with
      | none => rfl
      | some pr =>
        rcases pr with ⟨en, ex⟩
        simp only [Option.map_some]
        have hdir : (rD d' (cut - 1) = some side.flip.flip) ↔ (rP d (cut - 1) = some side.flip) := by
          rw [hr d d' h (cut - 1)]
          exact option_map_eq_some_iff_flip (rP d (cut - 1)) side.flip
        have hext : z.dual.extendsWith (dualSeg a) ↔ z.extendsWith a := dualCenter_extendsWith z a
        have hedge : edge side.flip.flip z.dual.core = OrderDual.toDual (edge side.flip z.core) := by
          rw [dual_core, dir_flip_flip]
          cases side <;> rfl
        have hahead : ahead side.flip (OrderDual.toDual ex) (edge side.flip.flip z.dual.core) =
            ahead side ex (edge side.flip z.core) := by
          rw [hedge, ahead_dual]
        rw [hahead]
        congr 1
        exact decide_eq_of_iff (and_congr hdir hext)

private theorem dualCenter_zZone_hull (z : Center P) :
    z.dual.zZone.hull = dualBar z.zZone.hull := by
  rw [zZone_dual]
  rfl

private theorem gapUp_dualBar (a b : Bar P) :
    gapUp (dualBar a) (dualBar b) ↔ gapDown a b := by
  simp [gapUp, gapDown, dualBar, OrderDual.toDual_lt_toDual]

private theorem gapDown_dualBar (a b : Bar P) :
    gapDown (dualBar a) (dualBar b) ↔ gapUp a b := by
  simp [gapUp, gapDown, dualBar, OrderDual.toDual_lt_toDual]

private theorem classifyTrend_dual {xs : List (Seg P)} {xs' : List (Seg (OrderDual P))}
    (b : Finished xs) (b' : Finished xs')
    (hcs : b'.centers = b.centers.map Center.dual) :
    classifyTrend b' = (classifyTrend b).map TrendKind.dual := by
  unfold classifyTrend
  rw [hcs]
  cases hbc : b.centers with
  | nil => rfl
  | cons c1 rest =>
    cases rest with
    | nil => rfl
    | cons c2 rest2 =>
      let pairs := (c1 :: c2 :: rest2).zip (c2 :: rest2)
      let pairs' := (c1.dual :: c2.dual :: rest2.map Center.dual).zip (c2.dual :: rest2.map Center.dual)
      have hzip : pairs' = pairs.map (fun p => (p.1.dual, p.2.dual)) := by
        show (List.map Center.dual (c1 :: c2 :: rest2)).zip (List.map Center.dual (c2 :: rest2)) = _
        exact List.zip_map
      have hallUp : pairs'.all (fun p => decide (gapUp p.1.zZone.hull p.2.zZone.hull)) =
          pairs.all (fun p => decide (gapDown p.1.zZone.hull p.2.zZone.hull)) := by
        rw [hzip, List.all_map]
        congr 1; funext p
        simp only [Function.comp_apply, dualCenter_zZone_hull]
        exact decide_eq_of_iff (gapUp_dualBar p.1.zZone.hull p.2.zZone.hull)
      have hallDn : pairs'.all (fun p => decide (gapDown p.1.zZone.hull p.2.zZone.hull)) =
          pairs.all (fun p => decide (gapUp p.1.zZone.hull p.2.zZone.hull)) := by
        rw [hzip, List.all_map]
        congr 1; funext p
        simp only [Function.comp_apply, dualCenter_zZone_hull]
        exact decide_eq_of_iff (gapDown_dualBar p.1.zZone.hull p.2.zZone.hull)
      change (if pairs'.all (fun p => decide (gapUp p.1.zZone.hull p.2.zZone.hull)) then some .uptrend
        else if pairs'.all (fun p => decide (gapDown p.1.zZone.hull p.2.zZone.hull)) then some .downtrend
        else none) =
        Option.map TrendKind.dual
          (if pairs.all (fun p => decide (gapUp p.1.zZone.hull p.2.zZone.hull)) then some .uptrend
           else if pairs.all (fun p => decide (gapDown p.1.zZone.hull p.2.zZone.hull)) then some .downtrend
           else none)
      rw [hallUp, hallDn]
      by_cases hu : pairs.all (fun p => decide (gapUp p.1.zZone.hull p.2.zZone.hull)) = true
      · have hnotd : pairs.all (fun p => decide (gapDown p.1.zZone.hull p.2.zZone.hull)) = false := by
          have hmem := List.all_eq_true.mp hu (c1, c2) (by simp [pairs])
          simp only [decide_eq_true_eq] at hmem
          have hnd : ¬ gapDown c1.zZone.hull c2.zZone.hull := by
            unfold gapUp at hmem; unfold gapDown
            have h1 := c1.zZone.hull.ordered; have h2 := c2.zZone.hull.ordered
            exact not_lt_of_ge (le_trans (le_trans h1 (le_of_lt hmem)) h2)
          rw [List.all_eq_false]
          exact ⟨(c1, c2), by simp [pairs], by simp [hnd]⟩
        rw [hu, hnotd]; rfl
      · simp only [Bool.not_eq_true] at hu
        by_cases hd : pairs.all (fun p => decide (gapDown p.1.zZone.hull p.2.zZone.hull)) = true
        · rw [hu, hd]; rfl
        · simp only [Bool.not_eq_true] at hd
          rw [hu, hd]; rfl

private theorem any_eq_of_map_eq {α β γ : Type _} (xs : List α) (ys : List β)
    (f : α → γ) (g : β → γ) (p : α → Bool) (q : β → Bool)
    (hm : xs.map f = ys.map g) (hpq : ∀ a b, f a = g b → p a = q b) :
    xs.any p = ys.any q := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hm
  | cons a as ih =>
    cases ys with
    | nil => simp at hm
    | cons b bs =>
      simp only [List.map_cons, List.cons.injEq] at hm
      simp only [List.any_cons]
      rw [hpq a b hm.1, ih bs hm.2]

/-- 来源研究稿 `Research2555/Structure.lean`（`firstPointWith_mirror`）。
在成对镜像分解 `Chan.Proofs.DirectionReadersStructure.IsDualDecomp`、镜像等变离开与连接读取器，
以及两侧力度在对应分解、对偶中枢和相同下标上相等的前提下，`Chan.Proofs.DirectionReadersDefs.firstPointWith` 严格镜像等变。 -/
theorem firstPointWith_mirror
    {rLP rCP : DirReader P} {rLD rCD : DirReader (OrderDual P)}
    (hrL : ReaderMirrorEquiv rLP rLD) (hrC : ReaderMirrorEquiv rCP rCD)
    {d : Decomposition P} {d' : Decomposition (OrderDual P)} (h : IsDualDecomp d d')
    {jP : StrengthJudge P} {jD : StrengthJudge (OrderDual P)}
    (hj : ∀ z i k, jD d' z.dual i k = jP d z i k)
    (side : Dir) (cut : Nat) :
    firstPointWith rLD rCD d' jD side.flip cut = firstPointWith rLP rCP d jP side cut := by
  unfold firstPointWith
  dsimp only
  rw [h.originEq, dualDecomp_phaseAt h]
  congr 1
  apply any_eq_of_map_eq d'.ledger.completed d.ledger.completed
    (fun b => (b.first, b.stop, b.centers))
    (fun b => (b.first, b.stop, b.centers.map Center.dual)) _ _ h.completedEq
  intro b' b hbb
  simp only [Prod.mk.injEq] at hbb
  obtain ⟨_, hstop, hcs⟩ := hbb
  have htr : (classifyTrend b' = some (match side.flip with | .up => TrendKind.downtrend | .down => TrendKind.uptrend)) ↔
      (classifyTrend b = some (match side with | .up => TrendKind.downtrend | .down => TrendKind.uptrend)) := by
    rw [classifyTrend_dual b b' hcs]
    cases hct : classifyTrend b with
    | none => cases side <;> simp [Dir.flip]
    | some v => cases v <;> cases side <;> simp [TrendKind.dual, Dir.flip]
  have hstop_iff : b'.stop = cut ↔ b.stop = cut := by rw [hstop]
  congr 1
  · cases side <;> exact decide_eq_of_iff (and_congr hstop_iff (by simpa [Dir.flip] using htr))
  rw [hcs, ← List.map_reverse, hrL d d' h (cut - 1), dualDecomp_prices? h (cut - 1)]
  cases b.centers.reverse with
  | nil => rfl
  | cons z rest =>
    cases rest with
    | nil => rfl
    | cons prev rest2 =>
      cases rLP d (cut - 1) with
      | none => rfl
      | some closing =>
        cases d.prices? (cut - 1) with
        | none => rfl
        | some pr =>
          rcases pr with ⟨en, ex⟩
          simp only [List.map_cons, Option.map_some, dual_stop]
          have hcl : (closing.flip = side.flip.flip) ↔ (closing = side.flip) :=
            ⟨dir_flip_inj, congrArg Dir.flip⟩
          have hexit : firstExit z.dual side.flip.flip (OrderDual.toDual ex) = firstExit z side.flip ex := by
            unfold firstExit
            rw [dual_core, edge_dual, ahead_dual]
          have hcond : decide (z.stop < cut ∧ prev.stop < z.dual.start ∧ closing.flip = side.flip.flip) =
              decide (z.stop < cut ∧ prev.stop < z.start ∧ closing = side.flip) :=
            decide_eq_of_iff (and_congr Iff.rfl (and_congr Iff.rfl hcl))
          change (decide (z.stop < cut ∧ prev.stop < z.dual.start ∧ closing.flip = side.flip.flip) &&
              firstExit z.dual side.flip.flip (OrderDual.toDual ex) &&
              (List.range (z.dual.start - prev.stop)).any fun n =>
                Option.any (fun _ => decide (rCD d' (prev.stop + n) = some closing.flip) && jD d' z.dual (prev.stop + n) (cut - 1))
                  d'.steps[prev.stop + n]?) = _
          rw [hcond, hexit]
          congr 1
          apply congrArg (List.any (List.range (z.start - prev.stop)))
          funext n
          rw [h.stepsEq, List.getElem?_map]
          cases d.steps[prev.stop + n]? with
          | none => rfl
          | some _ =>
            simp only [Option.map_some, Option.any_some]
            rw [hrC d d' h (prev.stop + n), hj z (prev.stop + n) (cut - 1)]
            congr 1
            exact decide_eq_of_iff (option_map_eq_some_iff_flip (rCP d (prev.stop + n)) closing)

/-- 来源研究稿 `Research2555/Structure.lean`（`firstPointNoConnDir_mirror`）。
在成对镜像分解 `Chan.Proofs.DirectionReadersStructure.IsDualDecomp`、镜像等变离开读取器，
以及两侧力度在对应分解、对偶中枢和相同下标上相等的前提下，C8（`Chan.Proofs.DirectionReadersDefs.firstPointNoConnDir`）严格镜像等变。 -/
theorem firstPointNoConnDir_mirror
    {rLP : DirReader P} {rLD : DirReader (OrderDual P)}
    (hrL : ReaderMirrorEquiv rLP rLD)
    {d : Decomposition P} {d' : Decomposition (OrderDual P)} (h : IsDualDecomp d d')
    {jP : StrengthJudge P} {jD : StrengthJudge (OrderDual P)}
    (hj : ∀ z i k, jD d' z.dual i k = jP d z i k)
    (side : Dir) (cut : Nat) :
    firstPointNoConnDir rLD d' jD side.flip cut = firstPointNoConnDir rLP d jP side cut := by
  unfold firstPointNoConnDir
  dsimp only
  rw [h.originEq, dualDecomp_phaseAt h]
  congr 1
  apply any_eq_of_map_eq d'.ledger.completed d.ledger.completed
    (fun b => (b.first, b.stop, b.centers))
    (fun b => (b.first, b.stop, b.centers.map Center.dual)) _ _ h.completedEq
  intro b' b hbb
  simp only [Prod.mk.injEq] at hbb
  obtain ⟨_, hstop, hcs⟩ := hbb
  have htr : (classifyTrend b' = some (match side.flip with | .up => TrendKind.downtrend | .down => TrendKind.uptrend)) ↔
      (classifyTrend b = some (match side with | .up => TrendKind.downtrend | .down => TrendKind.uptrend)) := by
    rw [classifyTrend_dual b b' hcs]
    cases hct : classifyTrend b with
    | none => cases side <;> simp [Dir.flip]
    | some v => cases v <;> cases side <;> simp [TrendKind.dual, Dir.flip]
  have hstop_iff : b'.stop = cut ↔ b.stop = cut := by rw [hstop]
  congr 1
  · cases side <;> exact decide_eq_of_iff (and_congr hstop_iff (by simpa [Dir.flip] using htr))
  rw [hcs, ← List.map_reverse, hrL d d' h (cut - 1), dualDecomp_prices? h (cut - 1)]
  cases b.centers.reverse with
  | nil => rfl
  | cons z rest =>
    cases rest with
    | nil => rfl
    | cons prev rest2 =>
      cases rLP d (cut - 1) with
      | none => rfl
      | some closing =>
        cases d.prices? (cut - 1) with
        | none => rfl
        | some pr =>
          rcases pr with ⟨en, ex⟩
          simp only [List.map_cons, Option.map_some, dual_stop]
          have hcl : (closing.flip = side.flip.flip) ↔ (closing = side.flip) :=
            ⟨dir_flip_inj, congrArg Dir.flip⟩
          have hexit : firstExit z.dual side.flip.flip (OrderDual.toDual ex) = firstExit z side.flip ex := by
            unfold firstExit
            rw [dual_core, edge_dual, ahead_dual]
          have hcond : decide (z.stop < cut ∧ prev.stop < z.dual.start ∧ closing.flip = side.flip.flip) =
              decide (z.stop < cut ∧ prev.stop < z.start ∧ closing = side.flip) :=
            decide_eq_of_iff (and_congr Iff.rfl (and_congr Iff.rfl hcl))
          change (decide (z.stop < cut ∧ prev.stop < z.dual.start ∧ closing.flip = side.flip.flip) &&
              firstExit z.dual side.flip.flip (OrderDual.toDual ex) &&
              (List.range (z.dual.start - prev.stop)).any fun n =>
                Option.any (fun _ => jD d' z.dual (prev.stop + n) (cut - 1)) d'.steps[prev.stop + n]?) = _
          rw [hcond, hexit]
          congr 1
          apply congrArg (List.any (List.range (z.start - prev.stop)))
          funext n
          rw [h.stepsEq, List.getElem?_map]
          cases d.steps[prev.stop + n]? with
          | none => rfl
          | some _ => simp only [Option.map_some, Option.any_some, hj]

end MirrorEquivariance

section MirrorC9

variable {P : Type} [LinearOrder P]

/-- 来源独审补证 `More.lean`（`Audit2555.More.netMirror`）。
对 `P : Type` 上的成对镜像分解 `Chan.Proofs.DirectionReadersStructure.IsDualDecomp`，
连接窗整段净方向 `Chan.Proofs.DirectionReadersDefs.net` 逐区间翻转。 -/
theorem net_mirror {d : Decomposition P} {dd : Decomposition (OrderDual P)}
    (h : IsDualDecomp d dd) (i j : Nat) :
    net dd i j = (net d i j).map Dir.flip := by
  unfold net
  rw [h.stepsEq]
  by_cases hij : i < j
  · cases ha : d.steps[i]? with
    | none => simp [hij, List.getElem?_map, ha]
    | some a =>
      cases hb : d.steps[j - 1]? with
      | none => simp [hij, List.getElem?_map, ha, hb]
      | some b =>
        rcases lt_trichotomy a.entry b.exit with H | H | H
        · simp [hij, List.getElem?_map, ha, hb, dualSeg, OrderDual.toDual_lt_toDual, H, not_lt_of_gt H, Dir.flip]
        · simp [hij, List.getElem?_map, ha, hb, dualSeg, H]
        · simp [hij, List.getElem?_map, ha, hb, dualSeg, OrderDual.toDual_lt_toDual, H, not_lt_of_gt H, Dir.flip]
  · simp [hij]

/-- 来源独审补证 `Mirror9.lean`（`Audit2555.Mirror9.c9Mirror`）。
对 `P : Type` 上的成对镜像分解 `Chan.Proofs.DirectionReadersStructure.IsDualDecomp`，
在两侧力度于对应分解、对偶中枢和相同下标上相等的前提下，固定离开收笔与整窗净向的候选 C9（`Chan.Proofs.DirectionReadersDefs.c9`）严格镜像等变。 -/
theorem c9_mirror
    {d : Decomposition P} {d' : Decomposition (OrderDual P)} (h : IsDualDecomp d d')
    {jP : StrengthJudge P} {jD : StrengthJudge (OrderDual P)}
    (hj : ∀ z i k, jD d' z.dual i k = jP d z i k)
    (side : Dir) (cut : Nat) :
    c9 d' jD side.flip cut = c9 d jP side cut := by
  unfold c9
  dsimp only
  rw [h.originEq, dualDecomp_phaseAt h]
  congr 1
  apply any_eq_of_map_eq d'.ledger.completed d.ledger.completed
    (fun b => (b.first, b.stop, b.centers))
    (fun b => (b.first, b.stop, b.centers.map Center.dual)) _ _ h.completedEq
  intro b' b hbb
  simp only [Prod.mk.injEq] at hbb
  obtain ⟨_, hstop, hcs⟩ := hbb
  have htr : (classifyTrend b' = some (match side.flip with | .up => TrendKind.downtrend | .down => TrendKind.uptrend)) ↔
      (classifyTrend b = some (match side with | .up => TrendKind.downtrend | .down => TrendKind.uptrend)) := by
    rw [classifyTrend_dual b b' hcs]
    cases hct : classifyTrend b with
    | none => cases side <;> simp [Dir.flip]
    | some v => cases v <;> cases side <;> simp [TrendKind.dual, Dir.flip]
  have hstop_iff : b'.stop = cut ↔ b.stop = cut := by rw [hstop]
  congr 1
  · cases side <;> exact decide_eq_of_iff (and_congr hstop_iff (by simpa [Dir.flip] using htr))
  rw [hcs, ← List.map_reverse, readClose_mirror d d' h (cut - 1), dualDecomp_prices? h (cut - 1)]
  cases b.centers.reverse with
  | nil => rfl
  | cons z rest =>
    cases rest with
    | nil => rfl
    | cons prev rest2 =>
      cases readClose d (cut - 1) with
      | none => rfl
      | some closing =>
        cases d.prices? (cut - 1) with
        | none => rfl
        | some pr =>
          rcases pr with ⟨en, ex⟩
          simp only [List.map_cons, Option.map_some, dual_stop]
          have hcl : (closing.flip = side.flip.flip) ↔ (closing = side.flip) :=
            ⟨dir_flip_inj, congrArg Dir.flip⟩
          have hexit : firstExit z.dual side.flip.flip (OrderDual.toDual ex) = firstExit z side.flip ex := by
            unfold firstExit
            rw [dual_core, edge_dual, ahead_dual]
          have hcond : decide (z.stop < cut ∧ prev.stop < z.dual.start ∧ closing.flip = side.flip.flip) =
              decide (z.stop < cut ∧ prev.stop < z.start ∧ closing = side.flip) :=
            decide_eq_of_iff (and_congr Iff.rfl (and_congr Iff.rfl hcl))
          change (decide (z.stop < cut ∧ prev.stop < z.dual.start ∧ closing.flip = side.flip.flip) &&
              firstExit z.dual side.flip.flip (OrderDual.toDual ex) &&
              decide (net d' prev.stop z.dual.start = some closing.flip) &&
              (List.range (z.dual.start - prev.stop)).any fun n =>
                Option.any (fun _ => jD d' z.dual (prev.stop + n) (cut - 1)) d'.steps[prev.stop + n]?) = _
          have hn : decide (net d' prev.stop z.dual.start = some closing.flip) =
              decide (net d prev.stop z.start = some closing) := by
            rw [net_mirror h prev.stop z.dual.start]
            exact decide_eq_of_iff (option_map_eq_some_iff_flip _ _)
          rw [hcond, hexit, hn]
          congr 1
          apply congrArg (List.any (List.range (z.start - prev.stop)))
          funext n
          rw [h.stepsEq, List.getElem?_map]
          cases d.steps[prev.stop + n]? with
          | none => rfl
          | some _ => simp only [Option.map_some, Option.any_some, hj]

end MirrorC9

/-! ### 2. 深度 0 一致定理 -/

section DepthZero

variable {P : Type u} [LinearOrder P]

/-- 来源研究稿 `Research2555/Structure.lean`（`depth0_close_eq_open`）。
深度 0 上，收笔方向恒等于起笔方向（直接来自 `Chan.Defs.Signal.Decomposition.closingAtBase`）。 -/
theorem depth0_close_eq_open (d : Decomposition P) (h0 : d.depth = 0) (i : Nat) :
    readClose d i = readOpen d i :=
  d.closingAtBase h0 i

/-- 来源研究稿 `Research2555/Structure.lean`（`depth0_openClose_eq_open`）。
深度 0 上，起收一致读法恒等于起笔方向。 -/
theorem depth0_openClose_eq_open (d : Decomposition P) (h0 : d.depth = 0) (i : Nat) :
    readOpenClose d i = readOpen d i := by
  unfold readOpenClose
  rw [depth0_close_eq_open d h0 i]
  cases readOpen d i with
  | none => rfl
  | some a => simp

/-- 来源研究稿 `Research2555/Structure.lean`（`seg_priceDir?_eq_open_iff`）。
单段净价格方向等于起笔方向的精确充要条件：起笔向上时 `s.entry < s.exit`，向下时 `s.exit < s.entry`。 -/
theorem seg_priceDir?_eq_open_iff (s : Seg P) :
    s.priceDir? = some s.dir ↔
      (s.dir = .up → s.entry < s.exit) ∧ (s.dir = .down → s.exit < s.entry) := by
  unfold Seg.priceDir?
  cases hd : s.dir with
  | up =>
    constructor
    · intro h
      refine ⟨fun _ => ?_, fun hc => nomatch hc⟩
      by_cases h1 : s.entry < s.exit
      · exact h1
      · by_cases h2 : s.exit < s.entry <;> simp [h1, h2] at h
    · intro h
      have h1 : s.entry < s.exit := h.1 rfl
      simp [h1]
  | down =>
    constructor
    · intro h
      refine ⟨(fun hc => nomatch hc), fun _ => ?_⟩
      by_cases h1 : s.entry < s.exit
      · simp [h1] at h
      · by_cases h2 : s.exit < s.entry
        · exact h2
        · simp [h1, h2] at h
    · intro h
      have h2 : s.exit < s.entry := h.2 rfl
      have h1 : ¬ s.entry < s.exit := not_lt_of_gt h2
      simp [h1, h2]

/-- 来源研究稿 `Research2555/Structure.lean`（`segment_toSeg_priceDir?`）。
由主干线段 `Chan.Defs.Base.Segment` 转换而来的基底段满足净价格方向等于起笔方向（由 `Segment.forward` 保证）。 -/
theorem segment_toSeg_priceDir? (s : Segment P) :
    s.toSeg.priceDir? = some s.toSeg.dir := by
  apply (seg_priceDir?_eq_open_iff s.toSeg).mpr
  have hf := s.forward
  unfold advances at hf
  unfold Segment.toSeg
  dsimp only
  cases hd : s.a.dir with
  | up =>
    simp [hd] at hf
    exact ⟨fun _ => hf, (fun hc => nomatch hc)⟩
  | down =>
    simp [hd] at hf
    exact ⟨(fun hc => nomatch hc), fun _ => hf⟩

/-- 来源研究稿 `Research2555/Structure.lean`（`depth0_all_seven_agree_of_aligned`）。
深度 0 上，若 `d.steps` 中每段均满足 `s.priceDir? = some s.dir`，则 C1 至 C7 全部读取器逐点相等。 -/
theorem depth0_all_seven_agree_of_aligned (d : Decomposition P) (h0 : d.depth = 0)
    (halign : ∀ s ∈ d.steps, s.priceDir? = some s.dir) (i : Nat) :
    readClose d i = readOpen d i ∧
    readPrice d i = readOpen d i ∧
    readOpenClose d i = readOpen d i ∧
    readOpenPrice d i = readOpen d i ∧
    readClosePrice d i = readOpen d i ∧
    readAllThree d i = readOpen d i := by
  have hc : readClose d i = readOpen d i := depth0_close_eq_open d h0 i
  have hp : readPrice d i = readOpen d i := by
    unfold readPrice readOpen
    cases hget : d.steps[i]? with
    | none => rfl
    | some s =>
      have hmem : s ∈ d.steps := List.mem_of_getElem? hget
      simp [halign s hmem]
  refine ⟨hc, hp, ?_, ?_, ?_, ?_⟩
  · unfold readOpenClose; rw [hc]; cases readOpen d i <;> simp
  · unfold readOpenPrice; rw [hp]; cases readOpen d i <;> simp
  · unfold readClosePrice; rw [hc, hp]; cases readOpen d i <;> simp
  · unfold readAllThree; rw [hc, hp]; cases readOpen d i <;> simp

end DepthZero

/-! ### 3. 七读取器逐对一致域精确表 -/

section PairwiseAgreement

variable {P : Type u} [LinearOrder P]

/-- 来源独审补证 `Agreement.lean`（`Audit2555.Agreement.vector`）。
给定分解 `d` 与下标 `i`，按 C1 至 C7 顺序排成七元读数向量。 -/
def readerVector (d : Decomposition P) (i : Nat) : List (Option Dir) :=
  [readOpen d i, readClose d i, readPrice d i, readOpenClose d i,
   readOpenPrice d i, readClosePrice d i, readAllThree d i]

/-- 来源独审补证 `Agreement.lean`（`Audit2555.Agreement.row`）。
在起笔为 `some a`、收笔为 `some b`、净价为 `p` 时，按收笔同异与净价同向、反向或无值分六类给出七读取器的理论向量。 -/
def agreementRow (a b : Dir) (p : Option Dir) : List (Option Dir) :=
  let A := some a
  let B := some a.flip
  let N : Option Dir := none
  if a = b then
    if p = A then [A, A, A, A, A, A, A]
    else if p = B then [A, A, B, A, N, N, N]
    else [A, A, N, A, N, N, N]
  else
    if p = A then [A, B, A, N, A, N, N]
    else if p = B then [A, B, B, N, N, B, N]
    else [A, B, N, N, N, N, N]

/-- 来源独审补证 `Agreement.lean`（`Audit2555.Agreement.exactRow`）。
对任意分解上起笔 `readOpen d i = some a` 与收笔 `readClose d i = some b` 均有值的位置，
C1 至 C7 的实际读数向量精确等于六类表项 `agreementRow a b (readPrice d i)`。
特别地，当 `a ≠ b` 时（如经塔提取的偶数块上），C1 与 C2 相反且 C4 为 `none`，C5 与 C6 仍可随净价方向取有值。 -/
theorem agreement_exactRow (d : Decomposition P) (i : Nat) (a b : Dir)
    (ho : readOpen d i = some a) (hc : readClose d i = some b) :
    readerVector d i = agreementRow a b (readPrice d i) := by
  cases hp : readPrice d i with
  | none =>
    cases a <;> cases b <;>
      simp [readerVector, agreementRow, readOpenClose, readClosePrice, readOpenPrice, readAllThree,
        ho, hc, hp, Dir.flip]
  | some p =>
    cases p <;> cases a <;> cases b <;>
      simp [readerVector, agreementRow, readOpenClose, readClosePrice, readOpenPrice, readAllThree,
        ho, hc, hp, Dir.flip]

end PairwiseAgreement

/-! ### 4. 塔上奇偶充要定理、衔接交替律与四个底层段数下界 -/

section TowerAgreement

variable {P : Type u} [LinearOrder P]

private theorem altSeq_dir_period (base : AltSeq P) (i n : Nat) (h : i + n < base.items.length) :
    (base.items[i + n]'h).dir =
      if n % 2 = 0 then (base.items[i]'(by omega)).dir else (base.items[i]'(by omega)).dir.flip := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : i + n < base.items.length := by omega
    have hch := List.isChain_iff_getElem.mp base.alternating (i + n) h
    have hch' : (base.items[i + n]'hn).dir ≠ (base.items[i + (n + 1)]'h).dir := by
      simpa only [Nat.add_assoc] using hch
    have he : (base.items[i + (n + 1)]'h).dir = (base.items[i + n]'hn).dir.flip := by
      cases ha : (base.items[i + n]'hn).dir <;> cases hb : (base.items[i + (n + 1)]'h).dir
      · rw [ha, hb] at hch'; exact absurd rfl hch'
      · rfl
      · rfl
      · rw [ha, hb] at hch'; exact absurd rfl hch'
    rw [he, ih hn]
    by_cases hp : n % 2 = 0
    · have hs : (n + 1) % 2 ≠ 0 := by omega
      simp [hp, hs]
    · have hs : (n + 1) % 2 = 0 := by omega
      simp [hp, hs, dir_flip_flip]

/-- 某层段表与底层切点及起笔方向对齐的辅助谓词。 -/
private def StageDirAligned (base : AltSeq P) (st : Stage P) : Prop :=
  ∃ hal : StageEndpointsAligned base st,
    ∀ (k : Nat) (hk : k < st.items.length),
      ∃ (h0 : st.raw[k]'(by obtain ⟨hlen, _⟩ := hal; omega) < base.items.length),
        st.items[k].dir = (base.items[st.raw[k]'(by obtain ⟨hlen, _⟩ := hal; omega)]'h0).dir

private theorem mapM_coarsen_len_get {xs ys : List (Seg P)} {pairs : List (Nat × Nat)}
    (hm : pairs.mapM (fun p => BlockRule.coarsen xs p.1 p.2 .firstSegment) = some ys) :
    ∃ hlen : ys.length = pairs.length,
      ∀ (k : Nat) (hk : k < pairs.length),
        BlockRule.coarsen xs pairs[k].1 pairs[k].2 .firstSegment = some (ys[k]'(by omega)) := by
  induction pairs generalizing ys with
  | nil => simp at hm; subst ys; exact ⟨rfl, fun k hk => by simp at hk⟩
  | cons p ps ih =>
    simp only [List.mapM_cons, bind, Option.bind] at hm
    cases hc : BlockRule.coarsen xs p.1 p.2 .firstSegment with
    | none => simp [hc] at hm
    | some u =>
      rw [hc] at hm
      cases hr : ps.mapM (fun q => BlockRule.coarsen xs q.1 q.2 .firstSegment) with
      | none => simp [hr] at hm
      | some us =>
        rw [hr] at hm; simp only [pure, Option.some.injEq] at hm; subst ys
        obtain ⟨hl, hg⟩ := ih hr
        refine ⟨by simp [hl], fun k hk => ?_⟩
        cases k with
        | zero => exact hc
        | succ k' => exact hg k' (by simp at hk; omega)

private theorem stage_ascend_dir_aligned {base : AltSeq P} {st up : Stage P} {marks localCuts : List Nat}
    (hda : StageDirAligned base st)
    (hasc : st.ascend .firstSegment marks = some (localCuts, up)) :
    StageDirAligned base up := by
  obtain ⟨hal, hdir⟩ := hda
  have hup_al := stage_ascend_aligned hal hasc
  refine ⟨hup_al, ?_⟩
  obtain ⟨hst_len, hst_pw, hst_bnd, _⟩ := hal
  unfold Stage.ascend at hasc
  split at hasc
  · contradiction
  · rename_i hok
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or, not_lt,
      Bool.not_eq_false] at hok
    have hsub : ∀ m ∈ marks, m ∈ st.raw := fun m hm => by
      simpa using List.all_eq_true.mp hok.2 m hm
    simp only [bind, Option.bind] at hasc
    set lc := marks.map (fun j => st.raw.idxOf j)
    cases hm : (lc.zip lc.tail).mapM (fun p => BlockRule.coarsen st.items p.1 p.2 .firstSegment) with
    | none => simp [hm] at hasc
    | some ys =>
      rw [hm] at hasc
      simp only [Option.some.injEq, Prod.mk.injEq] at hasc
      obtain ⟨_, hup⟩ := hasc
      subst up
      obtain ⟨hylen, hget_coarsen⟩ := mapM_coarsen_len_get hm
      intro k hk
      change k < ys.length at hk
      have hkp : k < (lc.zip lc.tail).length := by omega
      have hck := hget_coarsen k hkp
      have hlc_len : lc.length = marks.length := List.length_map _
      have hpair_len : (lc.zip lc.tail).length = marks.length - 1 := by
        simp [List.length_zip, List.length_tail, hlc_len]
      have hk1 : k + 1 < lc.length := by omega
      have hpair_k : (lc.zip lc.tail)[k]'hkp = (lc[k]'(by omega), lc[k + 1]'hk1) := by
        simp [List.getElem_zip, List.getElem_tail]
      rw [hpair_k] at hck
      obtain ⟨hi_st, _, _, _, _, _, hd_u⟩ := coarsen_first_endpoints hck
      set i0 := lc[k]'(by omega)
      have hk_marks : k < marks.length := by
        have : marks.length = ys.length + 1 := hup_al.1
        omega
      have hraw_i0 : st.raw[i0]'(by omega) = marks[k]'hk_marks := by
        simp only [i0, lc, List.getElem_map]
        exact List.getElem_idxOf (List.idxOf_lt_length_of_mem (hsub _ (List.getElem_mem hk_marks)))
      obtain ⟨hb0, hst_d⟩ := hdir i0 hi_st
      refine ⟨hraw_i0 ▸ hb0, ?_⟩
      change ys[k].dir = _
      rw [hd_u]
      change (st.items[i0]'hi_st).dir = _
      rw [hst_d]
      simp only [hraw_i0]

private theorem realize_len_eq {st top : Stage P} {cuts : List (List Nat)}
    {levels : List (Stage P × List Nat)}
    (hreal : realize .firstSegment st cuts = some (levels, top)) :
    levels.length = cuts.length := by
  induction cuts generalizing st levels with
  | nil => simp [realize] at hreal; obtain ⟨rfl, _⟩ := hreal; rfl
  | cons row rows ih =>
    unfold realize at hreal
    cases ha : st.ascend .firstSegment row with
    | none => simp [ha] at hreal
    | some p =>
      simp only [ha, bind, Option.bind] at hreal
      cases hr : realize .firstSegment p.2 rows with
      | none => simp [hr] at hreal
      | some q =>
        obtain ⟨q1, q2⟩ := q
        simp only [hr, Option.some.injEq, Prod.mk.injEq] at hreal
        obtain ⟨rfl, rfl⟩ := hreal
        simp [ih hr]

private theorem ascend_raw_eq {st up : Stage P} {row localCuts : List Nat}
    (ha : st.ascend .firstSegment row = some (localCuts, up)) :
    up.raw = row := by
  unfold Stage.ascend at ha
  split at ha
  · contradiction
  · set lc := row.map (fun j => st.raw.idxOf j)
    cases hm : (lc.zip lc.tail).mapM (fun p => BlockRule.coarsen st.items p.1 p.2 .firstSegment) with
    | none => simp [lc, hm] at ha
    | some ys =>
      simp only [lc, hm, bind, Option.bind, Option.some.injEq, Prod.mk.injEq] at ha
      exact (congrArg Stage.raw ha.2).symm

private theorem realize_dir_aligned {base : AltSeq P} {st top : Stage P} {cuts : List (List Nat)}
    {levels : List (Stage P × List Nat)}
    (hda : StageDirAligned base st)
    (hreal : realize .firstSegment st cuts = some (levels, top)) :
    (∀ (n : Nat) (hn : n < levels.length),
      StageDirAligned base levels[n].1 ∧
      (∀ (hpos : 0 < n), levels[n].1.raw = cuts[n - 1]'(by have := realize_len_eq hreal; omega))) ∧
    StageDirAligned base top ∧
    (∀ (hpos : 0 < cuts.length), top.raw = cuts[cuts.length - 1]'(by omega)) := by
  induction cuts generalizing st levels with
  | nil =>
    simp [realize] at hreal
    obtain ⟨rfl, rfl⟩ := hreal
    exact ⟨fun n hn => by simp at hn, hda, fun h => by simp at h⟩
  | cons row rows ih =>
    unfold realize at hreal
    cases ha : st.ascend .firstSegment row with
    | none => simp [ha] at hreal
    | some p =>
      obtain ⟨lc, up⟩ := p
      simp only [ha, bind, Option.bind] at hreal
      cases hr : realize .firstSegment up rows with
      | none => simp [hr] at hreal
      | some q =>
        obtain ⟨more, last⟩ := q
        simp only [hr, Option.some.injEq, Prod.mk.injEq] at hreal
        obtain ⟨rfl, rfl⟩ := hreal
        have hup_raw : up.raw = row := ascend_raw_eq ha
        obtain ⟨hmore, htop_da, htop_raw⟩ := ih (stage_ascend_dir_aligned hda ha) hr
        refine ⟨?_, htop_da, ?_⟩
        · intro n hn
          cases n with
          | zero => exact ⟨hda, fun h => by omega⟩
          | succ m =>
            have hm : m < more.length := by simp at hn; omega
            obtain ⟨hdam, hrawm⟩ := hmore m hm
            refine ⟨hdam, ?_⟩
            intro _
            cases m with
            | zero =>
              cases rows with
              | nil => simp [realize] at hr; obtain ⟨rfl, _⟩ := hr; simp at hm
              | cons r2 rs2 =>
                unfold realize at hr
                cases ha2 : up.ascend .firstSegment r2 with
                | none => simp [ha2] at hr
                | some p2 =>
                  simp only [ha2, bind, Option.bind] at hr
                  cases hr2 : realize .firstSegment p2.2 rs2 with
                  | none => simp [hr2] at hr
                  | some q2 =>
                    simp only [hr2, Option.some.injEq, Prod.mk.injEq] at hr
                    obtain ⟨rfl, _⟩ := hr
                    exact hup_raw
            | succ m' =>
              exact hrawm (by omega)
        · intro _
          cases rows with
          | nil =>
            simp [realize] at hr
            obtain ⟨_, rfl⟩ := hr
            exact hup_raw
          | cons r2 rs2 =>
            exact htop_raw (by simp)

/-- 来源研究稿 `Research2555/Structure.lean`（`tower_open_close_iff_odd`）。
对任意线性序价格、任意块规则、任意交替基底与塔，在正深度 `n + 1` 经
`Chan.Defs.Signal.Decomposition.ofTowerStage?` 成功提取分解 `d`（不要求规范塔或价格共端），
有效下标 `i < d.steps.length` 处给出切点行 `row = t.cuts[n]` 的对应区间 `[r0, r1)`，使得：
起笔方向等于底层 `base.items[r0].dir`，收笔方向等于底层 `base.items[r1 - 1].dir`，
且起笔等于收笔当且仅当 `r1 - r0` 为奇数。
其中 `d.closingDir? = t.closingDir? (n + 1)` 亦由 `Chan.Proofs.TowerCloseout.ofTowerStage_closingDir_eq` 给出。 -/
theorem tower_open_close_iff_odd {r : BlockRule.{u}} {base : AltSeq P}
    (t : LevelTower r .firstSegment base) (n : Nat) (cert) (d : Decomposition P)
    (hext : Decomposition.ofTowerStage? t (n + 1) cert = some d)
    {i : Nat} (hi : i < d.steps.length) :
    ∃ (row : List Nat) (_hrow : t.cuts[n]? = some row)
      (hri : i < row.length) (hri1 : i + 1 < row.length)
      (h0 : row[i]'hri < base.items.length)
      (h1 : row[i + 1]'hri1 - 1 < base.items.length),
      row[i]'hri < row[i + 1]'hri1 ∧
      readOpen d i = some (base.items[row[i]'hri]'h0).dir ∧
      readClose d i = some (base.items[row[i + 1]'hri1 - 1]'h1).dir ∧
      (readOpen d i = readClose d i ↔ (row[i + 1]'hri1 - row[i]'hri) % 2 = 1) := by
  have hcl_eq := Chan.Proofs.TowerCloseout.ofTowerStage_closingDir_eq t (n + 1) cert d hext
  unfold Decomposition.ofTowerStage? at hext
  split at hext
  · contradiction
  · rename_i levels top hs
    split at hext
    · contradiction
    · rename_i stage marks hst
      split at hext
      · contradiction
      · rename_i led hcert
        cases hext
        have hbot_da : StageDirAligned base (Stage.bottom base) := by
          refine ⟨⟨by simp [Stage.bottom], by simp [Stage.bottom, List.pairwise_lt_range],
            fun r hr => by simp [Stage.bottom] at hr; omega,
            fun k hk => ⟨by simp [Stage.bottom]; exact hk, by simp [Stage.bottom]; exact hk,
              by simp [Stage.bottom], by simp [Stage.bottom], by simp [Stage.bottom]⟩⟩,
            fun k hk => ⟨by simp [Stage.bottom]; exact hk, by simp [Stage.bottom]⟩⟩
        obtain ⟨hlev, htop_da, htop_raw⟩ := realize_dir_aligned hbot_da hs
        have hlen_cuts : levels.length = t.cuts.length := realize_len_eq hs
        have hstage_info : StageDirAligned base stage ∧
            ∃ (hn_lt : n < t.cuts.length), stage.raw = t.cuts[n]'hn_lt := by
          by_cases htop_eq : n + 1 = levels.length
          · simp only [htop_eq, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hst
            obtain ⟨rfl, rfl⟩ := hst
            have hpos : 0 < t.cuts.length := by omega
            refine ⟨htop_da, by omega, ?_⟩
            have hidx : t.cuts.length - 1 = n := by omega
            simpa only [hidx] using htop_raw hpos
          · have hneq : (n + 1 == levels.length) = false := beq_false_of_ne htop_eq
            simp only [hneq] at hst
            have hn1 : n + 1 < levels.length := (List.getElem?_eq_some_iff.mp hst).1
            have hget := (List.getElem?_eq_some_iff.mp hst).2
            obtain ⟨hdn, hrawn⟩ := hlev (n + 1) hn1
            have hst_eq : stage = levels[n + 1].1 := (congrArg Prod.fst hget).symm
            subst hst_eq
            exact ⟨hdn, by omega, hrawn (by omega)⟩
        obtain ⟨⟨hal_s, hdir_s⟩, hn_lt, hraw_eq⟩ := hstage_info
        obtain ⟨hlen_s, hpw_s, hbnd_s, hal_k⟩ := hal_s
        change i < stage.items.length at hi
        have hlen_row : (t.cuts[n]'hn_lt).length = stage.items.length + 1 := by
          rw [← hraw_eq]; exact hlen_s
        have hri : i < (t.cuts[n]'hn_lt).length := by omega
        have hri1 : i + 1 < (t.cuts[n]'hn_lt).length := by omega
        obtain ⟨h0_s, h1_s, hlt_s, _, _⟩ := hal_k i hi
        obtain ⟨h0_d, hdir_i⟩ := hdir_s i hi
        have h0 : (t.cuts[n]'hn_lt)[i]'hri < base.items.length := by simpa [hraw_eq] using h0_s
        have h1 : (t.cuts[n]'hn_lt)[i + 1]'hri1 - 1 < base.items.length := by simpa [hraw_eq] using h1_s
        have hlt : (t.cuts[n]'hn_lt)[i]'hri < (t.cuts[n]'hn_lt)[i + 1]'hri1 := by simpa [hraw_eq] using hlt_s
        have hopen : readOpen ⟨n + 1, r, stage.items, marks, led, t.closingDir? (n + 1), fun h => nomatch h⟩ i =
            some (base.items[(t.cuts[n]'hn_lt)[i]'hri]'h0).dir := by
          unfold readOpen
          dsimp only
          rw [List.getElem?_eq_getElem hi]
          simp only [Option.map_some, Option.some.injEq]
          rw [hdir_i]
          simp only [hraw_eq]
        have hclose : readClose ⟨n + 1, r, stage.items, marks, led, t.closingDir? (n + 1), fun h => nomatch h⟩ i =
            some (base.items[(t.cuts[n]'hn_lt)[i + 1]'hri1 - 1]'h1).dir := by
          unfold readClose
          rw [hcl_eq]
          unfold LevelTower.closingDir?
          dsimp only
          rw [List.getElem?_eq_getElem hn_lt]
          simp only [bind, Option.bind]
          rw [List.getElem?_eq_getElem hri1]
          dsimp only
          unfold closingDirBefore?
          obtain ⟨m, hm⟩ : ∃ m, (t.cuts[n]'hn_lt)[i + 1]'hri1 = m + 1 :=
            ⟨(t.cuts[n]'hn_lt)[i + 1]'hri1 - 1, by omega⟩
          have hm1 : (t.cuts[n]'hn_lt)[i + 1]'hri1 - 1 = m := by omega
          have hm_lt : m < base.items.length := hm1 ▸ h1
          conv_lhs => rw [hm]
          dsimp only
          rw [List.getElem?_eq_getElem hm_lt]
          simp only [Option.map_some, hm1]
        refine ⟨t.cuts[n]'hn_lt, List.getElem?_eq_getElem hn_lt, hri, hri1, h0, h1, hlt, hopen, hclose, ?_⟩
        rw [hopen, hclose]
        simp only [Option.some.injEq]
        set r0 := (t.cuts[n]'hn_lt)[i]'hri
        set r1 := (t.cuts[n]'hn_lt)[i + 1]'hri1
        change (base.items[r0]'h0).dir = (base.items[r1 - 1]'h1).dir ↔ (r1 - r0) % 2 = 1
        have hsum : r0 + (r1 - r0 - 1) = r1 - 1 := by omega
        have hper := altSeq_dir_period base r0 (r1 - r0 - 1) (by omega)
        have hper' : (base.items[r1 - 1]'h1).dir =
            if (r1 - r0 - 1) % 2 = 0 then (base.items[r0]'h0).dir else (base.items[r0]'h0).dir.flip := by
          simpa [hsum] using hper
        rw [hper']
        by_cases hodd : (r1 - r0) % 2 = 1
        · have heven : (r1 - r0 - 1) % 2 = 0 := by omega
          simp [hodd, heven]
        · have hne : (r1 - r0 - 1) % 2 ≠ 0 := by omega
          have hnf : (base.items[r0]'h0).dir ≠ (base.items[r0]'h0).dir.flip := by
            cases (base.items[r0]'h0).dir <;> decide
          simp [hodd, hne, hnf]

/-- 来源研究稿 `Research2555/Structure.lean`（`tower_seam_alternates`）。
塔上衔接交替律：在任意正深度 `n + 1` 经 `Chan.Defs.Signal.Decomposition.ofTowerStage?` 成功提取的分解上，
任意相邻两个有效上层段 `i` 与 `i + 1` 满足前段收笔等于后段起笔的反向，与块长奇偶无关，
不要求规范塔或价格共端。 -/
theorem tower_seam_alternates {r : BlockRule.{u}} {base : AltSeq P}
    (t : LevelTower r .firstSegment base) (n : Nat) (cert) (d : Decomposition P)
    (hext : Decomposition.ofTowerStage? t (n + 1) cert = some d)
    {i : Nat} (hi1 : i + 1 < d.steps.length) :
    readClose d i = (readOpen d (i + 1)).map Dir.flip := by
  obtain ⟨row, hrow, hri, hri1, h0, h1, hlt, _, hcl, _⟩ :=
    tower_open_close_iff_odd t n cert d hext (by omega : i < d.steps.length)
  obtain ⟨row', hrow', hri1', hri2', h0', _, _, hop', _, _⟩ :=
    tower_open_close_iff_odd t n cert d hext hi1
  rw [hrow] at hrow'
  cases hrow'
  rw [hcl, hop']
  simp only [Option.map_some, Option.some.injEq]
  have hch := List.isChain_iff_getElem.mp base.alternating (row[i + 1]'hri1 - 1) (by omega)
  have hsucc : row[i + 1]'hri1 - 1 + 1 = row[i + 1]'hri1 := by omega
  have hneq : (base.items[row[i + 1]'hri1 - 1]'h1).dir ≠ (base.items[row[i + 1]'hri1]'h0').dir := by
    simpa [hsucc] using hch
  cases ha : (base.items[row[i + 1]'hri1 - 1]'h1).dir <;>
    cases hb : (base.items[row[i + 1]'hri1]'h0').dir <;> simp_all [Dir.flip]

/-- 来源研究稿 `Research2555/Structure.lean`（`tower_all_seven_agree_on_odd_aligned`）。
塔上七候选一致域充分定理：在正深度 `n + 1` 经塔提取的分解上，若第 `i` 块含奇数个底层段，
且该粗化段额外满足净价格方向与起笔方向一致，则 C1 至 C7 在该位置全部相等。
仅有奇数块长不足以推出净价同向（反例见 `ChanTest.Fm2555StructureWitnesses.odd3_zigzag_flat_price_ne_open`
与 `ChanTest.Fm2555StructureWitnesses.odd5_zigzag_lead_price_opp_open`）。 -/
theorem tower_all_seven_agree_on_odd_aligned {r : BlockRule.{u}} {base : AltSeq P}
    (t : LevelTower r .firstSegment base) (n : Nat) (cert) (d : Decomposition P)
    (hext : Decomposition.ofTowerStage? t (n + 1) cert = some d)
    {i : Nat} (hi : i < d.steps.length)
    (hodd : ∀ row, t.cuts[n]? = some row → ∀ (hri : i < row.length) (hri1 : i + 1 < row.length),
      (row[i + 1]'hri1 - row[i]'hri) % 2 = 1)
    (hprice : (d.steps[i]'hi).priceDir? = some (d.steps[i]'hi).dir) :
    readClose d i = readOpen d i ∧
    readPrice d i = readOpen d i ∧
    readOpenClose d i = readOpen d i ∧
    readOpenPrice d i = readOpen d i ∧
    readClosePrice d i = readOpen d i ∧
    readAllThree d i = readOpen d i := by
  obtain ⟨row, hrow, hri, hri1, _, _, _, _, _, hiff⟩ :=
    tower_open_close_iff_odd t n cert d hext hi
  have hc : readClose d i = readOpen d i := (hiff.mpr (hodd row hrow hri hri1)).symm
  have hp : readPrice d i = readOpen d i := by
    unfold readPrice readOpen
    rw [List.getElem?_eq_getElem hi]
    simp [hprice]
  refine ⟨hc, hp, ?_, ?_, ?_, ?_⟩
  · unfold readOpenClose; rw [hc]; cases readOpen d i <;> simp
  · unfold readOpenPrice; rw [hp]; cases readOpen d i <;> simp
  · unfold readClosePrice; rw [hc, hp]; cases readOpen d i <;> simp
  · unfold readAllThree; rw [hc, hp]; cases readOpen d i <;> simp

/-- 来源独审补证 `Bounds.lean`（`Audit2555.Bounds.RowMin`）。
塔首行切点 `t.cuts[0]` 上每对相邻切点间距至少为 3 的行条件。 -/
abbrev RowMin {r : BlockRule.{u}} {b : AltSeq P} (t : LevelTower r .firstSegment b) : Prop :=
  ∀ row, t.cuts[0]? = some row →
    ∀ k (hk : k + 1 < row.length), row[k]'(by omega) + 3 ≤ row[k + 1]'hk

/-- 来源独审补证 `Bounds.lean`（`Audit2555.Bounds.three`）。
深度 1 经塔提取且满足首行间距至少为 3（`RowMin t`）时，存在任一有效粗段 `i < d.steps.length`
即推出底层至少含 3 条段（与 3 段奇数块净价平端见证
`ChanTest.Fm2555StructureWitnesses.odd3_zigzag_flat_price_ne_open` 配对）。 -/
theorem min_base_len_block_three {r : BlockRule.{u}} {b : AltSeq P}
    (t : LevelTower r .firstSegment b) (cert) (d : Decomposition P)
    (h : Decomposition.ofTowerStage? t 1 cert = some d) (hm : RowMin t)
    {i : Nat} (hi : i < d.steps.length) : 3 ≤ b.items.length := by
  obtain ⟨row, hr, _, hi1, _, h1, _, _⟩ := tower_open_close_iff_odd t 0 cert d h hi
  have := hm row hr i hi1
  omega

/-- 来源研究稿 `Research2555/Structure.lean`（`min_base_len_open_ne_close_block`）。
深度 1 经塔提取且满足首行相邻切点间距至少为 3 时，有效段 `i` 出现起笔与收笔不同至少需要 4 条底层段
（与 4 段见证 `ChanTest.Fm2555StructureWitnesses.shortest4_all_three_distinct` 和
`ChanTest.Fm2555StructureWitnesses.shortest4_open_eq_price_ne_close` 配对）。 -/
theorem min_base_len_open_ne_close_block {r : BlockRule.{u}} {base : AltSeq P}
    (t : LevelTower r .firstSegment base) (cert) (d : Decomposition P)
    (hext : Decomposition.ofTowerStage? t 1 cert = some d)
    (hmin3 : ∀ row, t.cuts[0]? = some row → ∀ k (hk : k + 1 < row.length),
      row[k]'(by omega) + 3 ≤ row[k + 1]'hk)
    {i : Nat} (hi : i < d.steps.length)
    (hne : readOpen d i ≠ readClose d i) :
    4 ≤ base.items.length := by
  obtain ⟨row, hrow, hri, hri1, _, h1, _, _, _, hiff⟩ :=
    tower_open_close_iff_odd t 0 cert d hext hi
  have hge3 := hmin3 row hrow i hri1
  have hnotodd : (row[i + 1]'hri1 - row[i]'hri) % 2 ≠ 1 := fun ho => hne (hiff.mpr ho)
  omega

/-- 来源独审补证 `Bounds.lean`（`Audit2555.Bounds.oscBounds`）。
对任意读取器 `reader`，若 `oscillationPointWith reader d side cut = true`，
则切点必满足 `3 ≤ cut ∧ cut ≤ d.steps.length`。 -/
theorem oscillationPointWith_cut_bounds (reader : DirReader P) (d : Decomposition P)
    (side : Dir) (cut : Nat)
    (h : oscillationPointWith reader d side cut = true) :
    3 ≤ cut ∧ cut ≤ d.steps.length := by
  unfold oscillationPointWith at h
  have hphase := (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1).2
  unfold phaseAt at hphase
  split at hphase
  · contradiction
  rename_i hg
  have hcut : cut ≤ d.steps.length := by
    simpa using (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hg)).2
  cases hr : d.recent d.origin cut with
  | none => simp [hr] at h
  | some z =>
    unfold Decomposition.recent at hr
    obtain ⟨ys, hy⟩ := List.getLast?_eq_some_iff.mp hr
    have hz : z ∈ d.ledger.centers.filter (fun w => decide (d.origin ≤ w.start ∧ w.start + 3 ≤ cut)) := by
      rw [hy]; simp
    have hz2 := (of_decide_eq_true (List.mem_filter.mp hz).2).2
    exact ⟨by omega, hcut⟩

/-- 来源独审补证 `Bounds.lean`（`Audit2555.Bounds.nine`）。
深度 1 经塔提取且满足首行间距至少为 3（`RowMin t`）时，任意读取器下 `oscillationPointWith` 为真
即推出底层至少含 9 条段（与 9 段见证 `ChanTest.Fm2555OscReachabilityWitnesses.sameLevel0_osc_flat_9segs` 配对）。 -/
theorem min_base_len_oscillation_nine {r : BlockRule.{u}} {b : AltSeq P}
    (t : LevelTower r .firstSegment b) (cert) (d : Decomposition P)
    (h : Decomposition.ofTowerStage? t 1 cert = some d) (hm : RowMin t)
    (reader : DirReader P) (side : Dir) (cut : Nat)
    (hs : oscillationPointWith reader d side cut = true) :
    9 ≤ b.items.length := by
  have hb := oscillationPointWith_cut_bounds reader d side cut hs
  obtain ⟨row, hr, _, hi3, _, h1, _, _⟩ :=
    tower_open_close_iff_odd t 0 cert d h (by omega : 2 < d.steps.length)
  have ha := hm row hr 0 (by omega)
  have hc := hm row hr 1 (by omega)
  have he := hm row hr 2 hi3
  simp only [Nat.reduceAdd] at ha hc he h1
  omega

/-- 来源研究稿 `Research2555/Structure.lean`（`min_base_len_oscillation_open_ne_close`）。
深度 1 经塔提取且满足首行相邻切点间距至少为 3 时，切点满足 `3 ≤ cut ≤ d.steps.length`
且触边段 `cut - 1` 出现起笔与收笔不同至少需要 10 条底层段
（与 10 段见证 `ChanTest.Fm2555OscReachabilityWitnesses.sameLevelSearchLead0_osc_10segs` 配对）。 -/
theorem min_base_len_oscillation_open_ne_close {r : BlockRule.{u}} {base : AltSeq P}
    (t : LevelTower r .firstSegment base) (cert) (d : Decomposition P)
    (hext : Decomposition.ofTowerStage? t 1 cert = some d)
    (hmin3 : ∀ row, t.cuts[0]? = some row → ∀ k (hk : k + 1 < row.length),
      row[k]'(by omega) + 3 ≤ row[k + 1]'hk)
    {cut : Nat} (hge3 : 3 ≤ cut) (hcut : cut ≤ d.steps.length)
    (hne : readOpen d (cut - 1) ≠ readClose d (cut - 1)) :
    10 ≤ base.items.length := by
  obtain ⟨row, hrow, hri, hri1, _, h1, _, _, _, hiff⟩ :=
    tower_open_close_iff_odd t 0 cert d hext (by omega : cut - 1 < d.steps.length)
  have hnotodd : (row[cut - 1 + 1]'hri1 - row[cut - 1]'hri) % 2 ≠ 1 := fun ho => hne (hiff.mpr ho)
  have hb0 : row[0]'(by omega) + 3 ≤ row[1]'(by omega) := hmin3 row hrow 0 (by omega)
  have hb1 : row[1]'(by omega) + 3 ≤ row[2]'(by omega) := hmin3 row hrow 1 (by omega)
  have hblast : row[cut - 1]'hri + 3 ≤ row[cut - 1 + 1]'hri1 := hmin3 row hrow (cut - 1) hri1
  have hmono : ∀ (b a : Nat) (ha : a < row.length) (hb : b < row.length), a ≤ b → row[a]'ha ≤ row[b]'hb := by
    intro b
    induction b with
    | zero =>
      intro a ha hb hab
      have h0 : a = 0 := by omega
      subst h0
      exact le_rfl
    | succ b ih =>
      intro a ha hb hab
      by_cases he : a = b + 1
      · subst he; exact le_rfl
      · have hstep := hmin3 row hrow b hb
        have hprev := ih a ha (by omega) (by omega)
        omega
  have h2le : row[2]'(by omega) ≤ row[cut - 1]'hri := hmono (cut - 1) 2 (by omega) hri (by omega)
  have hge4 : row[cut - 1]'hri + 4 ≤ row[cut - 1 + 1]'hri1 := by omega
  omega

end TowerAgreement

end Chan.Proofs.DirectionReadersStructure
