module

public import ChanLab.Proved.Tower.RowInvariance
public import ChanLab.Proved.Signal.Certifier
public import Chan.Proofs.SignalBasics
public import Chan.Proofs.SecondPointCandidatesMirror
public import Chan.Proofs.SymmetryBasics
import Chan.Proofs.CenterBasics
import Chan.Proofs.CenterBasicsDual
import Chan.Proofs.DirectionReadersStructure
import Chan.Proofs.DirectionReadersDefs

/-! # 段列序型、结构同构与公共有限格模型

这里定义段端点比较、单层及整塔结构同构，并证明它们的基础性质。
本模块不导入 K 线保序证书；旧比价入口可共用这些声明而保留自己的 A/B 证书。
-/

namespace ChanLab.Signal

open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Center
open Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws Chan.Proofs.SymmetryBasics
open Chan.Proofs.DirectionReadersStructure Chan.Proofs.SignalBasics
open Chan.Proofs.SecondPointCandidatesMirror
open ChanLab.Tower

universe u v

@[expose] public section

/-! ## 一、严格反序映射与对偶嵌入分解 -/

/-- 由严格单调减函数 `g : A → B` 构造从 `OrderDual A` 到 `B` 的严格保序嵌入。 -/
def embOfAnti {A B : Type _} [LinearOrder A] [LinearOrder B]
    (g : A → B) (hg : StrictAnti g) : OrderEmb (OrderDual A) B :=
  ⟨fun x => g (OrderDual.ofDual x), fun a b => by
    change g (OrderDual.ofDual a) ≤ g (OrderDual.ofDual b) ↔
      OrderDual.ofDual b ≤ OrderDual.ofDual a
    exact hg.le_iff_ge⟩

/-- 严格单调减变换作用在单个区间上：翻转高低端点并保持合法顺序。 -/
def mapBarAnti {A B : Type _} [LinearOrder A] [LinearOrder B]
    (g : A → B) (hg : StrictAnti g) (b : Bar A) : Bar B :=
  ⟨g b.hi, g b.lo, hg.antitone b.ordered⟩

/-- 严格单调减变换作用在单段上：翻转方向与区间上下沿，同时变换端价。 -/
def segMapAnti {A B : Type _} [LinearOrder A] [LinearOrder B]
    (g : A → B) (hg : StrictAnti g) (s : Seg A) : Seg B :=
  ⟨s.dir.flip, mapBarAnti g hg s.range, s.source, g s.entry, g s.exit,
    ⟨hg.antitone s.entryInside.2, hg.antitone s.entryInside.1⟩,
    ⟨hg.antitone s.exitInside.2, hg.antitone s.exitInside.1⟩⟩

/-- 严格单调减变换作用在交替段列 `AltSeq` 上：保持相邻方向严格交替。 -/
def altSeqMapAnti {A B : Type _} [LinearOrder A] [LinearOrder B]
    (g : A → B) (hg : StrictAnti g) (s : AltSeq A) : AltSeq B :=
  ⟨s.items.map (segMapAnti g hg), List.isChain_map_of_isChain (segMapAnti g hg) (by
    intro a b h
    change a.dir.flip ≠ b.dir.flip
    cases ha : a.dir <;> cases hb : b.dir <;> simp_all [Dir.flip]) s.alternating⟩

/-! ## 二、段列端点序型等价、结构同构与结构对偶同构 -/

/-- 提取单段的四类端点：`0 ↦ range.lo`，`1 ↦ range.hi`，`2 ↦ entry`，`3 ↦ exit`。 -/
def segEnd {A : Type u} [LinearOrder A] (s : Seg A) (c : Fin 4) : A :=
  match c.val with
  | 0 => s.range.lo
  | 1 => s.range.hi
  | 2 => s.entry
  | _ => s.exit

/-- 两段列的端点序型相同：等长、逐段方向与来源相同，且任意两段的四类端点
（`range.lo`、`range.hi`、`entry`、`exit`）之间的全部 `≤` 比较结果一致。 -/
def SameSegOrderType {A : Type u} {B : Type v} [LinearOrder A] [LinearOrder B]
    (xs : List (Seg A)) (ys : List (Seg B)) : Prop :=
  xs.length = ys.length ∧
    (∀ (i : Nat) (x : Seg A) (y : Seg B),
      xs[i]? = some x → ys[i]? = some y → x.dir = y.dir ∧ x.source = y.source) ∧
    ∀ (i j : Nat) (x x' : Seg A) (y y' : Seg B),
      xs[i]? = some x → xs[j]? = some x' → ys[i]? = some y → ys[j]? = some y' →
        ∀ a b : Fin 4, segEnd x a ≤ segEnd x' b ↔ segEnd y a ≤ segEnd y' b

/-- 深度 0 单层结构同构：两条段列在规则 `r` 的全部切点、已确认行、窗口成核、两种口径中枢表，
以及全部观察起点与切点处的阶段、三类点与震荡买卖点上完全相同。 -/
def StructIso {A B : Type u} [LinearOrder A] [LinearOrder B]
    (r : BlockRule.{u}) (xs : List (Seg A)) (ys : List (Seg B)) : Prop :=
  xs.length = ys.length ∧
  (∀ (i : Nat), xs[i]?.map Seg.dir = ys[i]?.map Seg.dir) ∧
  (∀ k past i, walkRow r k xs past i = walkRow r k ys past i) ∧
  (∀ k, confirmedRow r k xs = confirmedRow r k ys) ∧
  (∀ s j, (Center.window? xs s j).isSome = (Center.window? ys s j).isSome) ∧
  (∀ pol pos hi,
    (greedyCenters pol xs pos hi).map (fun z => (z.start, z.stop)) =
      (greedyCenters pol ys pos hi).map (fun z => (z.start, z.stop))) ∧
  (∀ pol origin,
    match decompAtDepth0? pol r origin xs, decompAtDepth0? pol r origin ys with
    | none, none => True
    | some d1, some d2 =>
      ∀ cut side,
        phaseAt d1 cut = phaseAt d2 cut ∧
        thirdGeometry d1 side cut = thirdGeometry d2 side cut ∧
        thirdPoint d1 side cut = thirdPoint d2 side cut ∧
        isThirdBuy d1 cut = isThirdBuy d2 cut ∧
        isThirdSell d1 cut = isThirdSell d2 cut ∧
        isPseudoThirdBuy d1 cut = isPseudoThirdBuy d2 cut ∧
        isPseudoThirdSell d1 cut = isPseudoThirdSell d2 cut ∧
        oscillationPoint d1 side cut = oscillationPoint d2 side cut ∧
        isOscillationBuy d1 cut = isOscillationBuy d2 cut ∧
        isOscillationSell d1 cut = isOscillationSell d2 cut ∧
        isConfirmedOscillationBuy d1 cut = isConfirmedOscillationBuy d2 cut ∧
        isConfirmedOscillationSell d1 cut = isConfirmedOscillationSell d2 cut
    | _, _ => False)

/-- 深度 0 单层结构对偶同构：切点、已确认行、窗口成核、中枢起止下标表与阶段完全相同，
而段方向及全部三类点、震荡买卖点在买侧与卖侧之间精确互换。 -/
def StructDualIso {A B : Type u} [LinearOrder A] [LinearOrder B]
    (r : BlockRule.{u}) (xs : List (Seg A)) (ys : List (Seg B)) : Prop :=
  xs.length = ys.length ∧
  (∀ (i : Nat), ys[i]?.map Seg.dir = (xs[i]?.map Seg.dir).map Dir.flip) ∧
  (∀ k past i, walkRow r k ys past i = walkRow r k xs past i) ∧
  (∀ k, confirmedRow r k ys = confirmedRow r k xs) ∧
  (∀ s j, (Center.window? ys s j).isSome = (Center.window? xs s j).isSome) ∧
  (∀ pol pos hi,
    (greedyCenters pol ys pos hi).map (fun z => (z.start, z.stop)) =
      (greedyCenters pol xs pos hi).map (fun z => (z.start, z.stop))) ∧
  (∀ pol origin,
    match decompAtDepth0? pol r origin xs, decompAtDepth0? pol r origin ys with
    | none, none => True
    | some d1, some d2 =>
      ∀ cut side,
        phaseAt d2 cut = phaseAt d1 cut ∧
        thirdGeometry d2 side.flip cut = thirdGeometry d1 side cut ∧
        thirdPoint d2 side.flip cut = thirdPoint d1 side cut ∧
        isThirdSell d2 cut = isThirdBuy d1 cut ∧
        isThirdBuy d2 cut = isThirdSell d1 cut ∧
        isPseudoThirdSell d2 cut = isPseudoThirdBuy d1 cut ∧
        isPseudoThirdBuy d2 cut = isPseudoThirdSell d1 cut ∧
        oscillationPoint d2 side.flip cut = oscillationPoint d1 side cut ∧
        isOscillationSell d2 cut = isOscillationBuy d1 cut ∧
        isOscillationBuy d2 cut = isOscillationSell d1 cut ∧
        isConfirmedOscillationSell d2 cut = isConfirmedOscillationBuy d1 cut ∧
        isConfirmedOscillationBuy d2 cut = isConfirmedOscillationSell d1 cut
    | _, _ => False)

/-- 整塔结构同构：在单层 `StructIso` 之外，进一步保证整座规范级别塔切点表 `canonicalCuts` 逐层一致。 -/
def TowerStructIso {A B : Type u} [LinearOrder A] [LinearOrder B]
    (r : BlockRule.{u}) (dir : CoarseDirPolicy) (xs : AltSeq A) (ys : AltSeq B) : Prop :=
  StructIso r xs.items ys.items ∧
  canonicalCuts r dir xs = canonicalCuts r dir ys

/-- 整塔结构对偶同构：在单层 `StructDualIso` 之外，进一步保证整座规范级别塔切点表 `canonicalCuts` 逐层一致。 -/
def TowerStructDualIso {A B : Type u} [LinearOrder A] [LinearOrder B]
    (r : BlockRule.{u}) (dir : CoarseDirPolicy) (xs : AltSeq A) (ys : AltSeq B) : Prop :=
  StructDualIso r xs.items ys.items ∧
  canonicalCuts r dir ys = canonicalCuts r dir xs

/-- 默认九段规则简记 `R := carryNineRule CarryNineParams.default`。 -/
abbrev RRule : BlockRule.{u} := carryNineRule CarryNineParams.default

end

public section

/-! ## 三、反序映射与 `dualSeg` 复合恒等式 -/

/-- 严格单调减映射逐段精确等于先 `dualSeg` 再经 `embOfAnti` 嵌入。 -/
theorem segMapAnti_eq_mapEmb_dual {A B : Type _} [LinearOrder A] [LinearOrder B]
    (g : A → B) (hg : StrictAnti g) (s : Seg A) :
    segMapAnti g hg s = Seg.mapEmb (embOfAnti g hg) (dualSeg s) := by
  cases s with
  | mk d r sp en ex he hx =>
    cases r
    rfl

/-- 严格单调减映射作用于段列等于先 `dualSeg` 再 `Seg.mapEmb (embOfAnti g hg)`。 -/
theorem map_segMapAnti_eq {A B : Type _} [LinearOrder A] [LinearOrder B]
    (g : A → B) (hg : StrictAnti g) (xs : List (Seg A)) :
    xs.map (segMapAnti g hg) = (xs.map dualSeg).map (Seg.mapEmb (embOfAnti g hg)) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro s _
  exact segMapAnti_eq_mapEmb_dual g hg s

/-- 严格单调减映射作用于 `AltSeq` 等于先 `dualAltSeq` 再 `AltSeq.mapEmb (embOfAnti g hg)`。 -/
theorem altSeqMapAnti_eq {A B : Type _} [LinearOrder A] [LinearOrder B]
    (g : A → B) (hg : StrictAnti g) (s : AltSeq A) :
    altSeqMapAnti g hg s = (dualAltSeq s).mapEmb (embOfAnti g hg) := by
  cases s with
  | mk items alt =>
    unfold altSeqMapAnti dualAltSeq AltSeq.mapEmb
    simp only [AltSeq.mk.injEq]
    exact map_segMapAnti_eq g hg items

/-! ## 四、结构同构的基础等价关系性质 -/

theorem structIso_refl {A : Type u} [LinearOrder A] (r : BlockRule.{u}) (xs : List (Seg A)) :
    StructIso r xs xs := by
  refine ⟨rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, ?_⟩
  intro pol origin
  cases decompAtDepth0? pol r origin xs with
  | none => trivial
  | some d => intro cut side; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem structIso_symm {A B : Type u} [LinearOrder A] [LinearOrder B]
    {r : BlockRule.{u}} {xs : List (Seg A)} {ys : List (Seg B)}
    (h : StructIso r xs ys) : StructIso r ys xs := by
  rcases h with ⟨hlen, hdir, hwalk, hconf, hwin, hcen, hdec⟩
  refine ⟨hlen.symm, fun i => (hdir i).symm, fun k p i => (hwalk k p i).symm,
    fun k => (hconf k).symm, fun s j => (hwin s j).symm, fun pol pos hi => (hcen pol pos hi).symm, ?_⟩
  intro pol origin
  have hd := hdec pol origin
  cases h1 : decompAtDepth0? pol r origin xs with
  | none =>
    cases h2 : decompAtDepth0? pol r origin ys with
    | none => trivial
    | some _ => simp only [h1, h2] at hd
  | some d1 =>
    cases h2 : decompAtDepth0? pol r origin ys with
    | none => simp only [h1, h2] at hd
    | some d2 =>
      simp only [h1, h2] at hd
      intro cut side
      have hc := hd cut side
      exact ⟨hc.1.symm, hc.2.1.symm, hc.2.2.1.symm, hc.2.2.2.1.symm, hc.2.2.2.2.1.symm,
        hc.2.2.2.2.2.1.symm, hc.2.2.2.2.2.2.1.symm, hc.2.2.2.2.2.2.2.1.symm,
        hc.2.2.2.2.2.2.2.2.1.symm, hc.2.2.2.2.2.2.2.2.2.1.symm,
        hc.2.2.2.2.2.2.2.2.2.2.1.symm, hc.2.2.2.2.2.2.2.2.2.2.2.symm⟩

theorem structIso_trans {A B C : Type u} [LinearOrder A] [LinearOrder B] [LinearOrder C]
    {r : BlockRule.{u}} {xs : List (Seg A)} {ys : List (Seg B)} {zs : List (Seg C)}
    (h1 : StructIso r xs ys) (h2 : StructIso r ys zs) : StructIso r xs zs := by
  rcases h1 with ⟨hl1, hd1, hw1, hc1, hwn1, hgr1, hdc1⟩
  rcases h2 with ⟨hl2, hd2, hw2, hc2, hwn2, hgr2, hdc2⟩
  refine ⟨hl1.trans hl2, fun i => (hd1 i).trans (hd2 i),
    fun k p i => (hw1 k p i).trans (hw2 k p i), fun k => (hc1 k).trans (hc2 k),
    fun s j => (hwn1 s j).trans (hwn2 s j), fun pol pos hi => (hgr1 pol pos hi).trans (hgr2 pol pos hi), ?_⟩
  intro pol origin
  have ha := hdc1 pol origin
  have hb := hdc2 pol origin
  cases hx : decompAtDepth0? pol r origin xs with
  | none =>
    cases hy : decompAtDepth0? pol r origin ys with
    | none =>
      cases hz : decompAtDepth0? pol r origin zs with
      | none => trivial
      | some _ => simp only [hy, hz] at hb
    | some _ => simp only [hx, hy] at ha
  | some d1 =>
    cases hy : decompAtDepth0? pol r origin ys with
    | none => simp only [hx, hy] at ha
    | some d2 =>
      cases hz : decompAtDepth0? pol r origin zs with
      | none => simp only [hy, hz] at hb
      | some d3 =>
        simp only [hx, hy] at ha
        simp only [hy, hz] at hb
        intro cut side
        have a := ha cut side
        have b := hb cut side
        exact ⟨a.1.trans b.1, a.2.1.trans b.2.1, a.2.2.1.trans b.2.2.1, a.2.2.2.1.trans b.2.2.2.1,
          a.2.2.2.2.1.trans b.2.2.2.2.1, a.2.2.2.2.2.1.trans b.2.2.2.2.2.1,
          a.2.2.2.2.2.2.1.trans b.2.2.2.2.2.2.1, a.2.2.2.2.2.2.2.1.trans b.2.2.2.2.2.2.2.1,
          a.2.2.2.2.2.2.2.2.1.trans b.2.2.2.2.2.2.2.2.1, a.2.2.2.2.2.2.2.2.2.1.trans b.2.2.2.2.2.2.2.2.2.1,
          a.2.2.2.2.2.2.2.2.2.2.1.trans b.2.2.2.2.2.2.2.2.2.2.1,
          a.2.2.2.2.2.2.2.2.2.2.2.trans b.2.2.2.2.2.2.2.2.2.2.2⟩

/-- 结构对偶同构右复合结构同构仍为结构对偶同构。 -/
theorem structDualIso_trans_iso {A B C : Type u} [LinearOrder A] [LinearOrder B] [LinearOrder C]
    {r : BlockRule.{u}} {xs : List (Seg A)} {ys : List (Seg B)} {zs : List (Seg C)}
    (h1 : StructDualIso r xs ys) (h2 : StructIso r ys zs) : StructDualIso r xs zs := by
  rcases h1 with ⟨hl1, hd1, hw1, hc1, hwn1, hgr1, hdc1⟩
  rcases h2 with ⟨hl2, hd2, hw2, hc2, hwn2, hgr2, hdc2⟩
  refine ⟨hl1.trans hl2, fun i => (hd2 i).symm.trans (hd1 i),
    fun k p i => (hw2 k p i).symm.trans (hw1 k p i), fun k => (hc2 k).symm.trans (hc1 k),
    fun s j => (hwn2 s j).symm.trans (hwn1 s j),
    fun pol pos hi => (hgr2 pol pos hi).symm.trans (hgr1 pol pos hi), ?_⟩
  intro pol origin
  have ha := hdc1 pol origin
  have hb := hdc2 pol origin
  cases hx : decompAtDepth0? pol r origin xs with
  | none =>
    cases hy : decompAtDepth0? pol r origin ys with
    | none =>
      cases hz : decompAtDepth0? pol r origin zs with
      | none => trivial
      | some _ => simp only [hy, hz] at hb
    | some _ => simp only [hx, hy] at ha
  | some d1 =>
    cases hy : decompAtDepth0? pol r origin ys with
    | none => simp only [hx, hy] at ha
    | some d2 =>
      cases hz : decompAtDepth0? pol r origin zs with
      | none => simp only [hy, hz] at hb
      | some d3 =>
        simp only [hx, hy] at ha
        simp only [hy, hz] at hb
        intro cut side
        have a := ha cut side
        have b := hb cut side
        have bf := hb cut side.flip
        exact ⟨bf.1.symm.trans a.1, bf.2.1.symm.trans a.2.1, bf.2.2.1.symm.trans a.2.2.1,
          b.2.2.2.2.1.symm.trans a.2.2.2.1, b.2.2.2.1.symm.trans a.2.2.2.2.1,
          b.2.2.2.2.2.2.1.symm.trans a.2.2.2.2.2.1, b.2.2.2.2.2.1.symm.trans a.2.2.2.2.2.2.1,
          bf.2.2.2.2.2.2.2.1.symm.trans a.2.2.2.2.2.2.2.1,
          b.2.2.2.2.2.2.2.2.2.1.symm.trans a.2.2.2.2.2.2.2.2.1,
          b.2.2.2.2.2.2.2.2.1.symm.trans a.2.2.2.2.2.2.2.2.2.1,
          b.2.2.2.2.2.2.2.2.2.2.2.symm.trans a.2.2.2.2.2.2.2.2.2.2.1,
          b.2.2.2.2.2.2.2.2.2.2.1.symm.trans a.2.2.2.2.2.2.2.2.2.2.2⟩

/-! ## 公共有限格模型 -/

private theorem seg_charts {I : Type} [Fintype I] {A : Type u} {B : Type v}
    [LinearOrder A] [LinearOrder B] (x : I → A) (y : I → B)
    (h : ∀ i j, x i ≤ x j ↔ y i ≤ y j) :
    ∃ m ≤ Fintype.card I, ∃ (r : I → Fin m) (f : OrderEmb (Fin m) A)
      (g : OrderEmb (Fin m) B), (∀ i, f.apply (r i) = x i) ∧
      (∀ i, g.apply (r i) = y i) := by
  classical
  let s := Finset.univ.image x
  let e : Fin s.card ≃o s := s.orderIsoOfFin rfl
  have origin (a : s) : ∃ i, x i = a.val := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp a.property
    exact ⟨i, hi⟩
  let pick (a : s) := (origin a).choose
  have atPick (a : s) : x (pick a) = a.val := (origin a).choose_spec
  let src (i : I) : s := ⟨x i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  let r (i : I) := e.symm (src i)
  let f : OrderEmb (Fin s.card) A := ⟨fun j => (e j).val, fun _ _ => e.le_iff_le⟩
  let g : OrderEmb (Fin s.card) B := ⟨fun j => y (pick (e j)), fun a b => by
    rw [← h, atPick, atPick]
    exact e.le_iff_le⟩
  refine ⟨s.card, (Finset.card_image_le.trans (le_of_eq (Finset.card_univ))), r, f, g, ?_, ?_⟩
  · intro i; simp [f, r, src]
  · intro i
    change y (pick (e (e.symm (src i)))) = y i
    rw [e.apply_symm_apply]
    exact le_antisymm ((h _ _).mp (le_of_eq (atPick (src i))))
      ((h _ _).mp (le_of_eq (atPick (src i)).symm))

/-- 公共有限格模型定理：两条段列满足 `SameSegOrderType`，当且仅当它们是同一张 `Fin m` 小段列
在两个严格保序嵌入下的像，其中 `m ≤ 4 * xs.length`。 -/
theorem common_seg_model {A : Type u} {B : Type v} [LinearOrder A] [LinearOrder B]
    {xs : List (Seg A)} {ys : List (Seg B)} :
    SameSegOrderType xs ys ↔
      ∃ m ≤ 4 * xs.length, ∃ cs : List (Seg (Fin m)),
        (∃ f : OrderEmb (Fin m) A, cs.map (Seg.mapEmb f) = xs) ∧
        (∃ g : OrderEmb (Fin m) B, cs.map (Seg.mapEmb g) = ys) := by
  constructor
  · intro h
    rcases h with ⟨hlen, hds, hord⟩
    let I := Fin xs.length × Fin 4
    let X (i : Fin xs.length) := xs[i.val]
    let Y (i : Fin xs.length) := ys[i.val]'(hlen ▸ i.isLt)
    let x (t : I) : A := segEnd (X t.1) t.2
    let y (t : I) : B := segEnd (Y t.1) t.2
    have ord : ∀ a b : I, x a ≤ x b ↔ y a ≤ y b := by
      intro ⟨i, ci⟩ ⟨j, cj⟩
      exact hord i.val j.val (X i) (X j) (Y i) (Y j)
        (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem _)
        (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem _) ci cj
    obtain ⟨m, hm, rk, f, g, hf, hg⟩ := seg_charts x y ord
    let cell (i : Fin xs.length) : Seg (Fin m) :=
      { dir := (X i).dir
        range := ⟨rk (i, ⟨0, by decide⟩), rk (i, ⟨1, by decide⟩),
          (f.le_iff _ _).mp (by rw [hf, hf]; exact (X i).range.ordered)⟩
        source := (X i).source
        entry := rk (i, ⟨2, by decide⟩)
        exit := rk (i, ⟨3, by decide⟩)
        entryInside := ⟨(f.le_iff _ _).mp (by rw [hf, hf]; exact (X i).entryInside.1),
                        (f.le_iff _ _).mp (by rw [hf, hf]; exact (X i).entryInside.2)⟩
        exitInside := ⟨(f.le_iff _ _).mp (by rw [hf, hf]; exact (X i).exitInside.1),
                       (f.le_iff _ _).mp (by rw [hf, hf]; exact (X i).exitInside.2)⟩ }
    refine ⟨m, ?_, List.ofFn cell, ⟨f, ?_⟩, ⟨g, ?_⟩⟩
    · simpa [I, Nat.mul_comm] using hm
    · apply List.ext_getElem (by simp)
      intro i _ hx
      simp only [List.getElem_map, List.getElem_ofFn]
      have h0 : f.apply (rk (⟨i, hx⟩, ⟨0, by decide⟩)) = xs[i].range.lo := by
        simpa [x, X, segEnd] using hf (⟨i, hx⟩, ⟨0, by decide⟩)
      have h1 : f.apply (rk (⟨i, hx⟩, ⟨1, by decide⟩)) = xs[i].range.hi := by
        simpa [x, X, segEnd] using hf (⟨i, hx⟩, ⟨1, by decide⟩)
      have h2 : f.apply (rk (⟨i, hx⟩, ⟨2, by decide⟩)) = xs[i].entry := by
        simpa [x, X, segEnd] using hf (⟨i, hx⟩, ⟨2, by decide⟩)
      have h3 : f.apply (rk (⟨i, hx⟩, ⟨3, by decide⟩)) = xs[i].exit := by
        simpa [x, X, segEnd] using hf (⟨i, hx⟩, ⟨3, by decide⟩)
      cases hxi : xs[i] with
      | mk d rg sp en ex he hxe =>
        cases rg with
        | mk lo hi hord' =>
          simp only [hxi] at h0 h1 h2 h3
          simp only [Seg.mapEmb, mapBarEmb, cell, X, hxi, Seg.mk.injEq, Bar.mk.injEq, true_and]
          exact ⟨⟨h0, h1⟩, h2, h3⟩
    · apply List.ext_getElem (by simpa using hlen)
      intro i _ hy
      have hx : i < xs.length := hlen.symm ▸ hy
      simp only [List.getElem_map, List.getElem_ofFn]
      have hds_i := hds i xs[i] ys[i] (List.getElem?_eq_getElem hx) (List.getElem?_eq_getElem hy)
      have h0 : g.apply (rk (⟨i, hx⟩, ⟨0, by decide⟩)) = ys[i].range.lo := by
        simpa [y, Y, segEnd] using hg (⟨i, hx⟩, ⟨0, by decide⟩)
      have h1 : g.apply (rk (⟨i, hx⟩, ⟨1, by decide⟩)) = ys[i].range.hi := by
        simpa [y, Y, segEnd] using hg (⟨i, hx⟩, ⟨1, by decide⟩)
      have h2 : g.apply (rk (⟨i, hx⟩, ⟨2, by decide⟩)) = ys[i].entry := by
        simpa [y, Y, segEnd] using hg (⟨i, hx⟩, ⟨2, by decide⟩)
      have h3 : g.apply (rk (⟨i, hx⟩, ⟨3, by decide⟩)) = ys[i].exit := by
        simpa [y, Y, segEnd] using hg (⟨i, hx⟩, ⟨3, by decide⟩)
      cases hyi : ys[i] with
      | mk d rg sp en ex he hxe =>
        cases rg with
        | mk lo hi hord' =>
          simp only [hyi] at h0 h1 h2 h3 hds_i
          simp only [Seg.mapEmb, mapBarEmb, cell, X, Seg.mk.injEq, Bar.mk.injEq]
          exact ⟨hds_i.1, ⟨h0, h1⟩, hds_i.2, h2, h3⟩
  · rintro ⟨m, _, cs, ⟨f, rfl⟩, ⟨g, rfl⟩⟩
    refine ⟨by simp, ?_, ?_⟩
    · intro i x y hx hy
      simp only [List.getElem?_map] at hx hy
      cases hc : cs[i]? with
      | none => simp [hc] at hx
      | some c =>
        simp only [hc, Option.map_some, Option.some.injEq] at hx hy
        subst hx; subst hy
        exact ⟨rfl, rfl⟩
    · intro i j x x' y y' hx hx' hy hy'
      simp only [List.getElem?_map] at hx hx' hy hy'
      cases hc1 : cs[i]? with
      | none => simp [hc1] at hx
      | some c1 =>
        cases hc2 : cs[j]? with
        | none => simp [hc2] at hx'
        | some c2 =>
          simp only [hc1, hc2, Option.map_some, Option.some.injEq] at hx hx' hy hy'
          subst hx; subst hx'; subst hy; subst hy'
          intro a b
          rcases a with ⟨a, ha⟩
          rcases b with ⟨b, hb⟩
          rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl <;>
          rcases (show b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 by omega) with rfl | rfl | rfl | rfl <;>
            simp [segEnd, Seg.mapEmb, mapBarEmb, f.le_iff, g.le_iff]

/-- 端点序型相同的自反性、对称性与传递性。 -/
theorem sameSegOrderType_refl {A : Type u} [LinearOrder A] (xs : List (Seg A)) :
    SameSegOrderType xs xs := by
  refine ⟨rfl, fun _ _ _ h1 h2 => by rw [h1] at h2; cases h2; exact ⟨rfl, rfl⟩, ?_⟩
  intro i j x x' y y' hx hx' hy hy' a b
  rw [hx] at hy; rw [hx'] at hy'; cases hy; cases hy'; exact Iff.rfl

theorem sameSegOrderType_symm {A : Type u} {B : Type v} [LinearOrder A] [LinearOrder B]
    {xs : List (Seg A)} {ys : List (Seg B)} (h : SameSegOrderType xs ys) :
    SameSegOrderType ys xs := by
  refine ⟨h.1.symm, fun i y x hy hx => ⟨(h.2.1 i x y hx hy).1.symm, (h.2.1 i x y hx hy).2.symm⟩, ?_⟩
  intro i j y y' x x' hy hy' hx hx' a b
  exact (h.2.2 i j x x' y y' hx hx' hy hy' a b).symm

theorem sameSegOrderType_trans {A B C : Type u} [LinearOrder A] [LinearOrder B] [LinearOrder C]
    {xs : List (Seg A)} {ys : List (Seg B)} {zs : List (Seg C)}
    (h1 : SameSegOrderType xs ys) (h2 : SameSegOrderType ys zs) :
    SameSegOrderType xs zs := by
  refine ⟨h1.1.trans h2.1, ?_, ?_⟩
  · intro i x z hx hz
    have hi : i < ys.length := h1.1 ▸ (List.getElem?_eq_some_iff.mp hx).1
    have hy : ys[i]? = some ys[i] := List.getElem?_eq_getElem hi
    have a := h1.2.1 i x ys[i] hx hy
    have b := h2.2.1 i ys[i] z hy hz
    exact ⟨a.1.trans b.1, a.2.trans b.2⟩
  · intro i j x x' z z' hx hx' hz hz' a b
    have hi : i < ys.length := h1.1 ▸ (List.getElem?_eq_some_iff.mp hx).1
    have hj : j < ys.length := h1.1 ▸ (List.getElem?_eq_some_iff.mp hx').1
    have hy : ys[i]? = some ys[i] := List.getElem?_eq_getElem hi
    have hy' : ys[j]? = some ys[j] := List.getElem?_eq_getElem hj
    exact (h1.2.2 i j x x' ys[i] ys[j] hx hx' hy hy' a b).trans
      (h2.2.2 i j ys[i] ys[j] z z' hy hy' hz hz' a b)

end

end ChanLab.Signal
