module

public import ChanLab.Proved.TrendType.ThresholdZero
public import ChanLab.Proved.Tower.SettledConfirm
public import Chan.Proofs.TrendTypeBasics
import Chan.Proofs.CenterBasics
import Chan.Proofs.OrderIntervals

/-!
# 走势类型层候选定义、显式叠加归并、限制一致与 TT1 塔对齐分解定理一（#2634 走势类型层）

本模块代理主线 M9 中的「塔对齐的分解定理一」与「完成块流接口」，所有定义采用研究库局部定义
（`refs_local`），以**显式叠加函数**叠在现行规范行之上，不修改中枢块规则。

## 核心设计
1. **原子单枢块 `AtomicBlock xs`**：记录单中枢区间 `[first, stop)`、严格贴尾条件 `center.stop = stop`
   与块内成核覆盖证据 `accounted`。
   - 对规范行上的普通脱核块与九段封顶块，`.maxExt` 恰产出 1 个中枢且贴尾，直接构成 1 个 `AtomicBlock`；
   - 对规范行上的途径二双枢扩张块 `[a, b)`（`.maxExt` 产出扩张双枢 `[z1, z2]`），
     显式拆回两个扩张相邻的 `AtomicBlock`（`[a, z1.stop)` 持 `z1`，`[z1.stop, b)` 持 `z2`），
     使每个原子块都是本级合法单枢 `Finished`，而两子枢之间的扩张边界交由归并层自然断开并交上一层处理。
   - 同时保留任务书代表枢口径 `blockRepCenter?`（普通块取主窗口，升级块取后枢窗口）供读数与对比。
2. **归并判据（直接复用 FM-24）**：直接采用主线 `gapUp z1.zZone.hull z2.zZone.hull` 与
   `gapDown z1.zZone.hull z2.zZone.hull`（与 `Chan.Proofs.TrendTypeBasics.classifyTrend_eq_uptrend_iff`、
   `classifyTrend_eq_downtrend_iff` 同源），并外置可选连接段门 `requireConn : Bool`
   （`true` 时要求 `z1.stop < z2.start` 以显式处理 FM-25 紧挨缝隙）。
3. **显式叠加归并 `splitMaximalGroups` 与 `mergeTrendTypes`** 及四组主定理：
   - **唯一性（TT1）**：`maximalTrendGrouping_existsUnique` 证明极大同向分离链分组存在且唯一；
   - **主线对齐（TT1）**：`mergeTrendTypes_isClassifiedChain` 证明归并结果构成主线
     `Chan.Proofs.TrendTypeBasics.IsClassifiedChain`，且主线 `classifyTrend` 与归并形态逐块一致；
   - **限制一致（护栏 1）**：`mergeTrendTypes_single_consistent` 与 `mergeTrendTypes_isolated_consistent`
     证明单个单中枢块（或前后均不分离的孤立单中枢块）归并得到的盘整块就是该块本身；
   - **盘整接盘整限制（TT5 前半）**：`mergeTrendTypes_cons_adjacent_not_separated` 证明默认归并下
     相邻两盘整必经扩张或核重叠相邻，绝不分离。
-/

namespace ChanLab.TrendType

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.CanonicalTower Chan.Proofs.TrendTypeBasics Chan.Proofs.OrderIntervals
open ChanLab.Tower ChanLab.Signal

universe u

@[expose] public section

/-- 原子单枢块：覆盖 `[first, stop)`，恰含一个贴尾同级中枢 `center`（`center.stop = stop`），
且覆盖块内全部可成核三段位置。 -/
structure AtomicBlock {P : Type u} [LinearOrder P] (xs : List (Seg P)) where
  first : Nat
  stop : Nat
  bounded : first < stop ∧ stop ≤ xs.length
  center : Center P
  inside : first ≤ center.start ∧ center.stop ≤ stop ∧ xs.extract center.start center.stop = center.cover
  tightStop : center.stop = stop
  accounted : ∀ i ∈ List.range stop, first ≤ i → i + 3 ≤ stop → CanSeedCenter xs i = true →
    decide (i < center.stop ∧ center.start < i + 3) = true
  deriving DecidableEq

/-- 单个原子单枢块直接转为主线单枢完成块 `Finished xs`。 -/
def AtomicBlock.toFinished {P : Type u} [LinearOrder P] {xs : List (Seg P)}
    (ab : AtomicBlock xs) : Finished xs where
  first := ab.first
  stop := ab.stop
  bounded := ab.bounded
  centers := [ab.center]
  inside := by
    intro z hz
    simp only [List.mem_singleton] at hz
    subst hz
    exact ab.inside
  ordered := List.pairwise_singleton _ _
  accounted := by
    intro i hi hfi hi3 hseed
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    exact ab.accounted i hi hfi hi3 hseed

/-- 任务书代表枢口径：普通块取主窗口，升级块取其后枢窗口（即 `.maxExt` 中枢列末项）。 -/
def blockRepCenter? {P : Type u} [LinearOrder P] (xs : List (Seg P)) (a b : Nat) : Option (Center P) :=
  (greedyCenters .maxExt xs a b).getLast?

/-- 复用 FM-24 教义外缘分离判据（上涨用 `gapUp`，下跌用 `gapDown`）。 -/
def sameTrendStep {P : Type u} [LinearOrder P] (k : TrendKind) (z1 z2 : Center P) : Bool :=
  match k with
  | .uptrend => decide (gapUp z1.zZone.hull z2.zZone.hull)
  | .downtrend => decide (gapDown z1.zZone.hull z2.zZone.hull)
  | .consolidation => false

/-- 带可选 FM-25 连接段门（`requireConn = true` 时要求 `z1.stop < z2.start`）的同向接续判据。 -/
def joinStep {P : Type u} [LinearOrder P] (requireConn : Bool) (k : TrendKind)
    (z1 z2 : Center P) : Bool :=
  (!requireConn || decide (z1.stop < z2.start)) && sameTrendStep k z1 z2

/-- 沿固定趋势方向 `k`（`.uptrend` 或 `.downtrend`）从当前末块 `prev` 起贪心吸收最长同向链。 -/
def takeTrendChain {P : Type u} [LinearOrder P] {xs : List (Seg P)}
    (requireConn : Bool) (k : TrendKind) (prev : AtomicBlock xs) :
    List (AtomicBlock xs) → List (AtomicBlock xs) × List (AtomicBlock xs)
  | [] => ([], [])
  | y :: rest =>
    if joinStep requireConn k prev.center y.center then
      let (more, rem) := takeTrendChain requireConn k y rest
      (y :: more, rem)
    else
      ([], y :: rest)

/-- 显式叠加归并函数（分组形态）：将原子单枢块列唯一划分为极大同向分离链组。
单块组表示盘整，长度至少 2 的组表示上涨或下跌趋势。 -/
def splitMaximalGroups {P : Type u} [LinearOrder P] {xs : List (Seg P)}
    (requireConn : Bool) : List (AtomicBlock xs) → List (List (AtomicBlock xs))
  | [] => []
  | [x] => [[x]]
  | x :: y :: rest =>
    if joinStep requireConn .uptrend x.center y.center then
      let p := takeTrendChain requireConn .uptrend y rest
      (x :: y :: p.1) :: splitMaximalGroups requireConn p.2
    else if joinStep requireConn .downtrend x.center y.center then
      let p := takeTrendChain requireConn .downtrend y rest
      (x :: y :: p.1) :: splitMaximalGroups requireConn p.2
    else
      [x] :: splitMaximalGroups requireConn (y :: rest)
termination_by l => l.length
decreasing_by
  · have hlen : ∀ (prev : AtomicBlock xs) (rs : List (AtomicBlock xs)),
        (takeTrendChain requireConn .uptrend prev rs).2.length ≤ rs.length := by
      intro prev rs
      induction rs generalizing prev with
      | nil => simp [takeTrendChain]
      | cons a as ih =>
        unfold takeTrendChain
        split
        · exact Nat.le_trans (ih a) (Nat.le_succ _)
        · exact le_rfl
    have := hlen y rest
    simp; omega
  · have hlen : ∀ (prev : AtomicBlock xs) (rs : List (AtomicBlock xs)),
        (takeTrendChain requireConn .downtrend prev rs).2.length ≤ rs.length := by
      intro prev rs
      induction rs generalizing prev with
      | nil => simp [takeTrendChain]
      | cons a as ih =>
        unfold takeTrendChain
        split
        · exact Nat.le_trans (ih a) (Nat.le_succ _)
        · exact le_rfl
    have := hlen y rest
    simp; omega
  · simp

/-- 单组走势类型的归并分类标签。 -/
def groupTrendKind {P : Type u} [LinearOrder P] {xs : List (Seg P)}
    (requireConn : Bool) (g : List (AtomicBlock xs)) : Option TrendKind :=
  match g with
  | [] => none
  | [_] => some .consolidation
  | a :: b :: _ =>
    if joinStep requireConn .uptrend a.center b.center then some .uptrend
    else if joinStep requireConn .downtrend a.center b.center then some .downtrend
    else none

/-- 单组合法性：非空，要么单块盘整，要么长度至少 2 且相邻满足同一方向的 `joinStep`。 -/
def IsValidTrendGroup {P : Type u} [LinearOrder P] {xs : List (Seg P)}
    (requireConn : Bool) (g : List (AtomicBlock xs)) : Prop :=
  g.length = 1 ∨
    (2 ≤ g.length ∧
      (g.IsChain (fun a b => joinStep requireConn .uptrend a.center b.center = true) ∨
       g.IsChain (fun a b => joinStep requireConn .downtrend a.center b.center = true)))

/-- 交界极大性：给定前组 `g1`（非空）与后组首块 `y`，`y` 不能沿 `g1` 的同向继续接续。 -/
def CannotExtendGroup {P : Type u} [LinearOrder P] {xs : List (Seg P)}
    (requireConn : Bool) (g1 : List (AtomicBlock xs)) (y : AtomicBlock xs) : Prop :=
  match g1.getLast? with
  | none => True
  | some last1 =>
    match g1 with
    | [_] =>
      joinStep requireConn .uptrend last1.center y.center = false ∧
      joinStep requireConn .downtrend last1.center y.center = false
    | a :: b :: _ =>
      (joinStep requireConn .uptrend a.center b.center = true →
        joinStep requireConn .uptrend last1.center y.center = false) ∧
      (joinStep requireConn .downtrend a.center b.center = true →
        joinStep requireConn .downtrend last1.center y.center = false)
    | [] => True

/-- **极大同向分离链分组规约（TT1 核心规约）**：
无损切分原子块列、每组合法且任意相邻两组交界不可同向延链。 -/
def IsMaximalTrendGrouping {P : Type u} [LinearOrder P] {xs : List (Seg P)}
    (requireConn : Bool) (abs : List (AtomicBlock xs))
    (groups : List (List (AtomicBlock xs))) : Prop :=
  groups.flatten = abs ∧
  (∀ g ∈ groups, IsValidTrendGroup requireConn g) ∧
  groups.IsChain (fun g1 g2 => ∀ y, g2.head? = some y → CannotExtendGroup requireConn g1 y)

/-- 将非空相邻的原子单枢块链合并为主线完成块 `Finished xs`。 -/
def chainToFinished {P : Type u} [LinearOrder P] {xs : List (Seg P)}
    (g : List (AtomicBlock xs)) (hne : g ≠ [])
    (hch : g.IsChain (fun a b => a.stop = b.first)) : Finished xs :=
  have hmono : ∀ (l : List (AtomicBlock xs)),
      l.IsChain (fun a b => a.stop = b.first) →
      ∀ (h : l ≠ []),
        (l.head h).first < (l.getLast h).stop ∧
        (l.getLast h).stop ≤ xs.length ∧
        ∀ ab ∈ l, (l.head h).first ≤ ab.first ∧ ab.stop ≤ (l.getLast h).stop := by
    intro l
    induction l with
    | nil => intro _ h; exact absurd rfl h
    | cons a t ih =>
      intro hc _
      cases t with
      | nil =>
        refine ⟨a.bounded.1, a.bounded.2, ?_⟩
        intro ab hab
        simp only [List.mem_singleton] at hab
        subst hab
        exact ⟨le_rfl, le_rfl⟩
      | cons b t' =>
        have hab : a.stop = b.first := (List.isChain_cons_cons.mp hc).1
        have hct : (b :: t').IsChain (fun u v => u.stop = v.first) := (List.isChain_cons_cons.mp hc).2
        obtain ⟨hbt_lt, hbt_le, hbt_mem⟩ := ih hct (List.cons_ne_nil b t')
        have ha_lt := a.bounded.1
        have hhd_b : ((b :: t').head (List.cons_ne_nil b t')).first = b.first := rfl
        rw [hhd_b] at hbt_lt
        have hlast_eq : (a :: b :: t').getLast (List.cons_ne_nil _ _) =
            (b :: t').getLast (List.cons_ne_nil _ _) := rfl
        rw [hlast_eq]
        refine ⟨by change a.first < _; omega, hbt_le, ?_⟩
        intro ab habm
        rcases List.mem_cons.mp habm with rfl | hmemt
        · exact ⟨le_rfl, by omega⟩
        · obtain ⟨h1, h2⟩ := hbt_mem ab hmemt
          rw [hhd_b] at h1
          exact ⟨by change a.first ≤ ab.first; omega, h2⟩
  have hcover : ∀ (l : List (AtomicBlock xs)),
      l.IsChain (fun a b => a.stop = b.first) →
      ∀ (h : l ≠ []) (i : Nat),
        (l.head h).first ≤ i → i < (l.getLast h).stop →
        ∃ ab ∈ l, ab.first ≤ i ∧ i < ab.stop := by
    intro l
    induction l with
    | nil => intro _ h; exact absurd rfl h
    | cons a t ih =>
      intro hc _ i hlo hhi
      cases t with
      | nil => exact ⟨a, List.mem_cons_self, hlo, hhi⟩
      | cons b t' =>
        have hab : a.stop = b.first := (List.isChain_cons_cons.mp hc).1
        have hct : (b :: t').IsChain (fun u v => u.stop = v.first) := (List.isChain_cons_cons.mp hc).2
        by_cases hlt : i < a.stop
        · exact ⟨a, List.mem_cons_self, hlo, hlt⟩
        · have hi_ge : b.first ≤ i := by omega
          obtain ⟨ab, habm, h1, h2⟩ := ih hct (List.cons_ne_nil b t') i hi_ge hhi
          exact ⟨ab, List.mem_cons_of_mem a habm, h1, h2⟩
  have hpw : ∀ (l : List (AtomicBlock xs)),
      l.IsChain (fun a b => a.stop = b.first) →
      (l.map AtomicBlock.center).Pairwise (fun c1 c2 => c1.stop ≤ c2.start) := by
    intro l
    induction l with
    | nil => intro _; exact List.Pairwise.nil
    | cons a t ih =>
      intro hc
      cases t with
      | nil => exact List.pairwise_singleton _ _
      | cons b t' =>
        have hab : a.stop = b.first := (List.isChain_cons_cons.mp hc).1
        have hct : (b :: t').IsChain (fun u v => u.stop = v.first) := (List.isChain_cons_cons.mp hc).2
        have hrest := ih hct
        have hm := (hmono (b :: t') hct (List.cons_ne_nil b t')).2.2
        rw [List.map_cons, List.pairwise_cons]
        refine ⟨?_, hrest⟩
        intro c hc_mem
        obtain ⟨ab, hab_mem, rfl⟩ := List.mem_map.mp hc_mem
        have hbf := (hm ab hab_mem).1
        have ha_stop := a.inside.2.1
        have hab_start := ab.inside.1
        dsimp at hbf
        omega
  { first := (g.head hne).first
    stop := (g.getLast hne).stop
    bounded := ⟨(hmono g hch hne).1, (hmono g hch hne).2.1⟩
    centers := g.map AtomicBlock.center
    inside := by
      intro z hz
      obtain ⟨ab, hab_mem, rfl⟩ := List.mem_map.mp hz
      obtain ⟨h1, h2⟩ := (hmono g hch hne).2.2 ab hab_mem
      exact ⟨le_trans h1 ab.inside.1, le_trans ab.inside.2.1 h2, ab.inside.2.2⟩
    ordered := hpw g hch
    accounted := by
      intro i hi hfi hi3 hseed
      have hilt : i < (g.getLast hne).stop := List.mem_range.mp hi
      obtain ⟨ab, hab_mem, hlo, hhi⟩ := hcover g hch hne i hfi hilt
      rw [List.any_map]
      apply List.any_eq_true.mpr
      refine ⟨ab, hab_mem, ?_⟩
      dsimp only [Function.comp_def]
      by_cases hle : i + 3 ≤ ab.stop
      · exact ab.accounted i (List.mem_range.mpr hhi) hlo hle hseed
      · have hts := ab.tightStop
        have hcs := ab.inside.2.1
        have hclen : ab.center.start + 3 ≤ ab.center.stop := by simp [Center.stop, Center.cover]
        exact decide_eq_true ⟨by omega, by omega⟩ }

/-- 将规范段列前缀上的 `AtomicBlock xs` 截短为 `AtomicBlock (xs.take n)`（用于已完成前缀上的 `IsClassifiedChain`）。 -/
def AtomicBlock.restrictTake {P : Type u} [LinearOrder P] {xs : List (Seg P)} {n : Nat}
    (ab : AtomicBlock xs) (hstop : ab.stop ≤ n) (hn : n ≤ xs.length) :
    AtomicBlock (xs.take n) where
  first := ab.first
  stop := ab.stop
  bounded := ⟨ab.bounded.1, by simp [List.length_take]; omega⟩
  center := ab.center
  inside := by
    refine ⟨ab.inside.1, ab.inside.2.1, ?_⟩
    have hex : (xs.take n).extract ab.center.start ab.center.stop = xs.extract ab.center.start ab.center.stop := by
      have hcs_le : ab.center.stop ≤ n := le_trans ab.inside.2.1 hstop
      rw [List.extract_eq_take_drop, List.extract_eq_take_drop]
      apply List.ext_getElem
      · simp [List.length_take, List.length_drop]; omega
      · intro idx hi1 _
        simp only [List.length_take, List.length_drop] at hi1
        simp [List.getElem_take, List.getElem_drop]
    rw [hex]
    exact ab.inside.2.2
  tightStop := ab.tightStop
  accounted := by
    intro i hi hfi hi3 hseed
    have hcs_eq : CanSeedCenter (xs.take n) i = CanSeedCenter xs i := by
      unfold CanSeedCenter
      have h0 : i < n := by omega
      have h1 : i + 1 < n := by omega
      have h2 : i + 2 < n := by omega
      rw [List.getElem?_take_of_lt h0, List.getElem?_take_of_lt h1, List.getElem?_take_of_lt h2]
    rw [hcs_eq] at hseed
    exact ab.accounted i hi hfi hi3 hseed

/-- 规范行切点在 `Zigzag` 上拆出的原子单枢块列（普通块与九段封顶块保持单块，途径二双枢块拆为前后两原子块）。
对 `R := carryNineRule CarryNineParams.default` 的任一规范行前缀（含完整规范行与 `settledConfirmedRow`）均适用。 -/
def atomicBlocksOfSingleOrPair {P : Type u} [LinearOrder P] {xs : List (Seg P)}
    (a b : Nat) (hab : a < b ∧ b ≤ xs.length)
    (hstruct : (∃ z, greedyCenters .maxExt xs a b = [z] ∧ z.stop = b) ∨
      (∃ z1 z2, greedyCenters .maxExt xs a b = [z1, z2] ∧ z2.stop = b)) :
    List (AtomicBlock xs) :=
  match hcs : greedyCenters .maxExt xs a b with
  | [z] =>
    let fin := mkFinished .maxExt xs a b hab
    have hfin_cs : fin.centers = [z] := hcs
    have hzin : a ≤ z.start ∧ z.stop ≤ b ∧ xs.extract z.start z.stop = z.cover :=
      fin.inside z (by rw [hfin_cs]; exact List.mem_cons_self)
    have hzstop : z.stop = b := by
      rcases hstruct with ⟨z', hz', hst⟩ | ⟨z1, z2, hz12, _⟩
      · rw [hcs] at hz'; cases hz'; exact hst
      · rw [hcs] at hz12; cases hz12
    [⟨a, b, hab, z, hzin, hzstop, by
      intro i hi hfi hi3 hseed
      have hacc := fin.accounted i hi hfi hi3 hseed
      rw [hfin_cs] at hacc
      simpa using hacc⟩]
  | [z1, z2] =>
    let fin := mkFinished .maxExt xs a b hab
    have hfin_cs : fin.centers = [z1, z2] := hcs
    have hz1in : a ≤ z1.start ∧ z1.stop ≤ b ∧ xs.extract z1.start z1.stop = z1.cover :=
      fin.inside z1 (by rw [hfin_cs]; exact List.mem_cons_self)
    have hz2in : a ≤ z2.start ∧ z2.stop ≤ b ∧ xs.extract z2.start z2.stop = z2.cover :=
      fin.inside z2 (by rw [hfin_cs]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    have hord : z1.stop ≤ z2.start := by
      have hp := fin.ordered
      rw [hfin_cs, List.pairwise_cons] at hp
      exact hp.1 z2 List.mem_cons_self
    have hz2stop : z2.stop = b := by
      rcases hstruct with ⟨z', hz', _⟩ | ⟨z1', z2', hz12, hst⟩
      · rw [hcs] at hz'; cases hz'
      · rw [hcs] at hz12; cases hz12; exact hst
    have hz1len : z1.start + 3 ≤ z1.stop := by simp [Center.stop, Center.cover]
    have hz2len : z2.start + 3 ≤ z2.stop := by simp [Center.stop, Center.cover]
    [⟨a, z1.stop, ⟨by omega, by omega⟩, z1, ⟨hz1in.1, le_rfl, hz1in.2.2⟩, rfl, by
        intro i hi hfi hi3 hseed
        have hilt : i < z1.stop := List.mem_range.mp hi
        have hacc := fin.accounted i (List.mem_range.mpr (by change i < b; omega))
          (by change a ≤ i; exact hfi) (by change i + 3 ≤ b; omega) hseed
        rw [hfin_cs] at hacc
        simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq] at hacc
        rcases hacc with h1 | h2
        · exact decide_eq_true h1
        · omega⟩,
     ⟨z1.stop, b, ⟨by omega, hab.2⟩, z2, ⟨hord, hz2in.2.1, hz2in.2.2⟩, hz2stop, by
        intro i hi hfi hi3 hseed
        have hilt : i < b := List.mem_range.mp hi
        have hacc := fin.accounted i (List.mem_range.mpr (by change i < b; exact hilt))
          (by change a ≤ i; omega) (by change i + 3 ≤ b; exact hi3) hseed
        rw [hfin_cs] at hacc
        simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq] at hacc
        rcases hacc with h1 | h2
        · omega
        · exact decide_eq_true h2⟩]
  | _ => []

/-- 结构递归地将非空且组内相邻的原子块组列表转为主线 `Finished xs` 列表。 -/
def groupsToFinished {P : Type u} [LinearOrder P] {xs : List (Seg P)} :
    (gs : List (List (AtomicBlock xs))) →
    (∀ g ∈ gs, g ≠ []) →
    (∀ g ∈ gs, g.IsChain (fun a b => a.stop = b.first)) →
    List (Finished xs)
  | [], _, _ => []
  | g :: gs, hne, hch =>
    chainToFinished g (hne g List.mem_cons_self) (hch g List.mem_cons_self) ::
      groupsToFinished gs
        (fun x hx => hne x (List.mem_cons_of_mem g hx))
        (fun x hx => hch x (List.mem_cons_of_mem g hx))

/-- 显式叠加走势类型分解主入口：把满足相邻首尾相接的原子块列归并为主线 `Finished xs` 列表。 -/
def mergeTrendTypes {P : Type u} [LinearOrder P] {xs : List (Seg P)}
    (requireConn : Bool) (abs : List (AtomicBlock xs))
    (hch : abs.IsChain (fun a b => a.stop = b.first)) : List (Finished xs) :=
  let groups := splitMaximalGroups requireConn abs
  have hspec : groups.flatten = abs ∧ ∀ g ∈ groups, g ≠ [] := by
    have haux : ∀ (l : List (AtomicBlock xs)),
        (splitMaximalGroups requireConn l).flatten = l ∧
        ∀ g ∈ splitMaximalGroups requireConn l, g ≠ [] := by
      intro l
      fun_induction splitMaximalGroups requireConn l with
      | case1 => simp
      | case2 x => simp
      | case3 x y rest hup p ih =>
        have htc_app : ∀ (prev : AtomicBlock xs) (rs : List (AtomicBlock xs)),
            (takeTrendChain requireConn .uptrend prev rs).1 ++
            (takeTrendChain requireConn .uptrend prev rs).2 = rs := by
          intro prev rs
          induction rs generalizing prev with
          | nil => simp [takeTrendChain]
          | cons a as iha =>
            unfold takeTrendChain
            split
            · simp [iha a]
            · rfl
        have happ : p.1 ++ p.2 = rest := htc_app y rest
        refine ⟨?_, ?_⟩
        · simp [List.flatten_cons, ih.1, happ]
        · intro g hg
          simp only [List.mem_cons] at hg
          rcases hg with rfl | hgr
          · exact List.cons_ne_nil _ _
          · exact ih.2 g hgr
      | case4 x y rest hnotup hdn p ih =>
        have htc_app : ∀ (prev : AtomicBlock xs) (rs : List (AtomicBlock xs)),
            (takeTrendChain requireConn .downtrend prev rs).1 ++
            (takeTrendChain requireConn .downtrend prev rs).2 = rs := by
          intro prev rs
          induction rs generalizing prev with
          | nil => simp [takeTrendChain]
          | cons a as iha =>
            unfold takeTrendChain
            split
            · simp [iha a]
            · rfl
        have happ : p.1 ++ p.2 = rest := htc_app y rest
        refine ⟨?_, ?_⟩
        · simp [List.flatten_cons, ih.1, happ]
        · intro g hg
          simp only [List.mem_cons] at hg
          rcases hg with rfl | hgr
          · exact List.cons_ne_nil _ _
          · exact ih.2 g hgr
      | case5 x y rest hnotup hnotdn ih =>
        refine ⟨?_, ?_⟩
        · simp [List.flatten_cons, ih.1]
        · intro g hg
          simp only [List.mem_cons] at hg
          rcases hg with rfl | hgr
          · exact List.cons_ne_nil _ _
          · exact ih.2 g hgr
    exact haux abs
  have hsub_chain : ∀ (gs : List (List (AtomicBlock xs))),
      gs.flatten.IsChain (fun a b => a.stop = b.first) →
      ∀ g ∈ gs, g.IsChain (fun a b => a.stop = b.first) := by
    intro gs
    induction gs with
    | nil => intro _ g hg; simp at hg
    | cons g0 gs' ih =>
      intro hflat g hg
      rw [List.flatten_cons] at hflat
      have hsplit := List.isChain_append.mp hflat
      simp only [List.mem_cons] at hg
      rcases hg with rfl | hmem
      · exact hsplit.1
      · exact ih hsplit.2.1 g hmem
  groupsToFinished groups hspec.2 (hsub_chain groups (hspec.1 ▸ hch))

end

public section

private theorem joinStep_not_both {P : Type u} [LinearOrder P] (requireConn : Bool)
    (z1 z2 : Center P) :
    ¬ (joinStep requireConn .uptrend z1 z2 = true ∧ joinStep requireConn .downtrend z1 z2 = true) := by
  rintro ⟨hu, hd⟩
  unfold joinStep sameTrendStep at hu hd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hu hd
  exact gapUp_not_gapDown hu.2 hd.2

private theorem takeTrendChain_spec {P : Type u} [LinearOrder P] {xs : List (Seg P)}
    (requireConn : Bool) (k : TrendKind) (prev : AtomicBlock xs) (rs : List (AtomicBlock xs)) :
    (takeTrendChain requireConn k prev rs).1 ++ (takeTrendChain requireConn k prev rs).2 = rs ∧
    (prev :: (takeTrendChain requireConn k prev rs).1).IsChain (fun a b => joinStep requireConn k a.center b.center = true) ∧
    (∀ y, (takeTrendChain requireConn k prev rs).2.head? = some y →
      joinStep requireConn k ((prev :: (takeTrendChain requireConn k prev rs).1).getLast (List.cons_ne_nil _ _)).center y.center = false) := by
  induction rs generalizing prev with
  | nil =>
    simp [takeTrendChain]
  | cons a as ih =>
    unfold takeTrendChain
    split
    · rename_i hjoin
      obtain ⟨happ, hch, hstop⟩ := ih a
      refine ⟨by simp [happ], ?_, ?_⟩
      · exact List.isChain_cons_cons.mpr ⟨hjoin, hch⟩
      · intro y hy
        simpa using hstop y hy
    · rename_i hnot
      have hfalse : joinStep requireConn k prev.center a.center = false :=
        Bool.eq_false_iff.mpr hnot
      refine ⟨rfl, by simp, ?_⟩
      intro y hy
      simp only [List.head?_cons, Option.some.injEq] at hy
      subst hy
      simpa using hfalse

/-- **TT1 核心构造定理**：显式叠加归并 `splitMaximalGroups` 满足极大同向分离链规约 `IsMaximalTrendGrouping`。 -/
theorem splitMaximalGroups_spec {P : Type u} [LinearOrder P] {xs : List (Seg P)}
    (requireConn : Bool) (abs : List (AtomicBlock xs)) :
    IsMaximalTrendGrouping requireConn abs (splitMaximalGroups requireConn abs) := by
  fun_induction splitMaximalGroups requireConn abs with
  | case1 =>
    refine ⟨rfl, by simp, by simp⟩
  | case2 x =>
    refine ⟨rfl, ?_, by simp⟩
    intro g hg
    simp only [List.mem_singleton] at hg
    subst hg
    exact Or.inl rfl
  | case3 x y rest hup p ih =>
    obtain ⟨happ, hch_y, hstop⟩ := takeTrendChain_spec requireConn .uptrend y rest
    change p.1 ++ p.2 = rest at happ
    obtain ⟨hflat, hval, hchain⟩ := ih
    refine ⟨by simp [List.flatten_cons, hflat, happ], ?_, ?_⟩
    · intro g hg
      simp only [List.mem_cons] at hg
      rcases hg with rfl | hgr
      · right
        refine ⟨by simp, Or.inl ?_⟩
        exact List.isChain_cons_cons.mpr ⟨hup, hch_y⟩
      · exact hval g hgr
    · cases hrem_g : splitMaximalGroups requireConn p.2 with
      | nil => simp
      | cons g2 gs2 =>
        rw [hrem_g] at hflat hchain
        apply List.isChain_cons_cons.mpr
        refine ⟨?_, hchain⟩
        intro z hz
        have hrem_head : p.2.head? = some z := by
          rw [← hflat, List.flatten_cons]
          cases g2 with
          | nil => simp at hz
          | cons z0 zs0 =>
            simp only [List.head?_cons, Option.some.injEq] at hz
            subst hz; rfl
        have hfalse := hstop z hrem_head
        have hlast_eq : (x :: y :: p.1).getLast? = some ((y :: p.1).getLast (List.cons_ne_nil _ _)) := by
          rw [List.getLast?_cons_cons]
          exact List.getLast?_eq_some_getLast _
        unfold CannotExtendGroup
        rw [hlast_eq]
        dsimp only
        refine ⟨fun _ => hfalse, fun hdn => False.elim (joinStep_not_both requireConn _ _ ⟨hup, hdn⟩)⟩
  | case4 x y rest hnotup hdn p ih =>
    obtain ⟨happ, hch_y, hstop⟩ := takeTrendChain_spec requireConn .downtrend y rest
    change p.1 ++ p.2 = rest at happ
    obtain ⟨hflat, hval, hchain⟩ := ih
    refine ⟨by simp [List.flatten_cons, hflat, happ], ?_, ?_⟩
    · intro g hg
      simp only [List.mem_cons] at hg
      rcases hg with rfl | hgr
      · right
        refine ⟨by simp, Or.inr ?_⟩
        exact List.isChain_cons_cons.mpr ⟨hdn, hch_y⟩
      · exact hval g hgr
    · cases hrem_g : splitMaximalGroups requireConn p.2 with
      | nil => simp
      | cons g2 gs2 =>
        rw [hrem_g] at hflat hchain
        apply List.isChain_cons_cons.mpr
        refine ⟨?_, hchain⟩
        intro z hz
        have hrem_head : p.2.head? = some z := by
          rw [← hflat, List.flatten_cons]
          cases g2 with
          | nil => simp at hz
          | cons z0 zs0 =>
            simp only [List.head?_cons, Option.some.injEq] at hz
            subst hz; rfl
        have hfalse := hstop z hrem_head
        have hlast_eq : (x :: y :: p.1).getLast? = some ((y :: p.1).getLast (List.cons_ne_nil _ _)) := by
          rw [List.getLast?_cons_cons]
          exact List.getLast?_eq_some_getLast _
        unfold CannotExtendGroup
        rw [hlast_eq]
        dsimp only
        refine ⟨fun hup => False.elim (joinStep_not_both requireConn _ _ ⟨hup, hdn⟩), fun _ => hfalse⟩
  | case5 x y rest hnotup hnotdn ih =>
    obtain ⟨hflat, hval, hchain⟩ := ih
    refine ⟨by simp [List.flatten_cons, hflat], ?_, ?_⟩
    · intro g hg
      simp only [List.mem_cons] at hg
      rcases hg with rfl | hgr
      · exact Or.inl rfl
      · exact hval g hgr
    · cases hrem_g : splitMaximalGroups requireConn (y :: rest) with
      | nil =>
        rw [hrem_g] at hflat; simp at hflat
      | cons g2 gs2 =>
        rw [hrem_g] at hflat hchain
        apply List.isChain_cons_cons.mpr
        refine ⟨?_, hchain⟩
        intro z hz
        have hz_eq : z = y := by
          cases g2 with
          | nil => simp at hz
          | cons z0 zs0 =>
            simp only [List.head?_cons, Option.some.injEq] at hz
            subst hz
            simp only [List.flatten_cons, List.cons_append, List.cons.injEq] at hflat
            exact hflat.1
        subst hz_eq
        unfold CannotExtendGroup
        simp [Bool.eq_false_iff.mpr hnotup, Bool.eq_false_iff.mpr hnotdn]

private theorem list_append_eq_of_len_lt {α : Type _} {g1 r1 g2 r2 : List α}
    (hflat : g1 ++ r1 = g2 ++ r2) (hlt : g1.length < g2.length) (_hne1 : g1 ≠ []) :
    ∃ (u : α) (rest : List α),
      r1.head? = some u ∧
      g2 = g1 ++ u :: rest := by
  have htake : g2.take g1.length = g1 := by
    have h := congrArg (List.take g1.length) hflat
    simp only [List.take_left, List.take_append_of_le_length (Nat.le_of_lt hlt)] at h
    exact h.symm
  have hdrop : g2.drop g1.length ≠ [] := by
    intro hnil
    have := congrArg List.length hnil
    simp at this; omega
  cases hd : g2.drop g1.length with
  | nil => exact absurd hd hdrop
  | cons u rest =>
    have hg2 : g2 = g1 ++ u :: rest := by
      have := List.take_append_drop g1.length g2
      rw [htake, hd] at this
      exact this.symm
    have hr1 : r1 = u :: rest ++ r2 := by
      rw [hg2, List.append_assoc] at hflat
      exact List.append_cancel_left hflat
    exact ⟨u, rest, by rw [hr1]; rfl, hg2⟩

private theorem cannot_have_shorter_first_group {P : Type u} [LinearOrder P] {xs : List (Seg P)}
    (requireConn : Bool) {g1 g2 : List (AtomicBlock xs)} {gs1 gs2 : List (List (AtomicBlock xs))}
    (h1 : IsMaximalTrendGrouping requireConn (g1 ++ gs1.flatten) (g1 :: gs1))
    (h2 : IsMaximalTrendGrouping requireConn (g1 ++ gs1.flatten) (g2 :: gs2))
    (hlt : g1.length < g2.length) : False := by
  have hval1 := h1.2.1 g1 List.mem_cons_self
  have hval2 := h2.2.1 g2 List.mem_cons_self
  have hne1 : g1 ≠ [] := by
    rcases hval1 with hl1 | ⟨hl2, _⟩ <;> (intro h; subst h; simp at *)
  have hflat : g1 ++ gs1.flatten = g2 ++ gs2.flatten := by
    simpa [List.flatten_cons] using h2.1.symm
  obtain ⟨u, rest, hr1h, hg2⟩ := list_append_eq_of_len_lt hflat hlt hne1
  have hgs1_ne : gs1 ≠ [] := by
    intro h; rw [h] at hr1h; simp at hr1h
  cases hgs1 : gs1 with
  | nil => exact hgs1_ne hgs1
  | cons g1' gs1' =>
    rw [hgs1] at h1 hr1h
    have hg1'_ne : g1' ≠ [] := by
      have hv := h1.2.1 g1' (List.mem_cons_of_mem _ List.mem_cons_self)
      rcases hv with hl1 | ⟨hl2, _⟩ <;> (intro h; subst h; simp at *)
    have hg1'_head : g1'.head? = some u := by
      cases hg1'_eq : g1' with
      | nil => exact absurd hg1'_eq hg1'_ne
      | cons z zs =>
        rw [hg1'_eq] at hr1h
        simpa [List.flatten_cons] using hr1h
    have hce := (List.isChain_cons_cons.mp h1.2.2).1 u hg1'_head
    have h2ge2 : 2 ≤ g2.length := by
      have hg1pos : 1 ≤ g1.length := List.length_pos_of_ne_nil hne1
      rw [hg2]; simp; omega
    rcases hval2 with h2eq1 | ⟨_, hch2⟩
    · omega
    · have hbridge : ∀ (R : AtomicBlock xs → AtomicBlock xs → Prop),
          g2.IsChain R →
          R (g1.getLast hne1) u := by
        intro R hR
        rw [hg2] at hR
        have := (List.isChain_append.mp hR).2.2
        exact this (g1.getLast hne1) (List.getLast?_eq_some_getLast hne1) u rfl
      rcases hval1 with h1eq1 | ⟨h1ge2, hch1⟩
      · cases g1 with
        | nil => exact absurd rfl hne1
        | cons x xs0 =>
          cases xs0 with
          | nil =>
            unfold CannotExtendGroup at hce
            simp only [List.getLast?_singleton] at hce
            rcases hch2 with hup2 | hdn2
            · have hb := hbridge _ hup2
              simp [hce.1] at hb
            · have hb := hbridge _ hdn2
              simp [hce.2] at hb
          | cons _ _ => simp at h1eq1
      · cases g1 with
        | nil => exact absurd rfl hne1
        | cons a t =>
          cases t with
          | nil => simp at h1ge2
          | cons b t' =>
            have hlast : (a :: b :: t').getLast? = some ((a :: b :: t').getLast (List.cons_ne_nil _ _)) :=
              List.getLast?_eq_some_getLast _
            unfold CannotExtendGroup at hce
            rw [hlast] at hce
            dsimp only at hce
            rcases hch1 with hup1 | hdn1
            · have hab_up := (List.isChain_cons_cons.mp hup1).1
              have hno_u := hce.1 hab_up
              rcases hch2 with hup2 | hdn2
              · have hb := hbridge _ hup2
                rw [hno_u] at hb; cases hb
              · rw [hg2] at hdn2
                have hab_dn := (List.isChain_cons_cons.mp hdn2).1
                exact joinStep_not_both requireConn _ _ ⟨hab_up, hab_dn⟩
            · have hab_dn := (List.isChain_cons_cons.mp hdn1).1
              have hno_d := hce.2 hab_dn
              rcases hch2 with hup2 | hdn2
              · rw [hg2] at hup2
                have hab_up := (List.isChain_cons_cons.mp hup2).1
                exact joinStep_not_both requireConn _ _ ⟨hab_up, hab_dn⟩
              · have hb := hbridge _ hdn2
                rw [hno_d] at hb; cases hb

/-- **TT1 唯一性定理**：在给定原子单枢块列上，满足 `IsMaximalTrendGrouping` 规约的走势类型划分唯一。 -/
theorem maximalTrendGrouping_unique {P : Type u} [LinearOrder P] {xs : List (Seg P)}
    (requireConn : Bool) {abs : List (AtomicBlock xs)}
    {gs1 gs2 : List (List (AtomicBlock xs))}
    (h1 : IsMaximalTrendGrouping requireConn abs gs1)
    (h2 : IsMaximalTrendGrouping requireConn abs gs2) :
    gs1 = gs2 := by
  induction gs1 generalizing abs gs2 with
  | nil =>
    have habs : abs = [] := h1.1.symm
    subst habs
    cases gs2 with
    | nil => rfl
    | cons g2 gs2' =>
      have hv := h2.2.1 g2 List.mem_cons_self
      have hne : g2 ≠ [] := by
        rcases hv with h | ⟨h, _⟩ <;> (intro he; subst he; simp at *)
      have hf := h2.1
      rw [List.flatten_cons] at hf
      cases g2 with
      | nil => exact absurd rfl hne
      | cons _ _ => simp at hf
  | cons g1 gs1' ih =>
    cases gs2 with
    | nil =>
      have habs : abs = [] := h2.1.symm
      subst habs
      have hv := h1.2.1 g1 List.mem_cons_self
      have hne : g1 ≠ [] := by
        rcases hv with h | ⟨h, _⟩ <;> (intro he; subst he; simp at *)
      have hf := h1.1
      rw [List.flatten_cons] at hf
      cases g1 with
      | nil => exact absurd rfl hne
      | cons _ _ => simp at hf
    | cons g2 gs2' =>
      have heq1 : g1 ++ gs1'.flatten = abs := by simpa [List.flatten_cons] using h1.1
      have heq2 : g2 ++ gs2'.flatten = abs := by simpa [List.flatten_cons] using h2.1
      have h1' : IsMaximalTrendGrouping requireConn (g1 ++ gs1'.flatten) (g1 :: gs1') := by
        rw [heq1]; exact h1
      have h2' : IsMaximalTrendGrouping requireConn (g1 ++ gs1'.flatten) (g2 :: gs2') := by
        rw [heq1]; exact h2
      have hlen_eq : g1.length = g2.length := by
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · exact cannot_have_shorter_first_group requireConn h1' h2' hlt
        · have h2'' : IsMaximalTrendGrouping requireConn (g2 ++ gs2'.flatten) (g2 :: gs2') := by
            rw [heq2]; exact h2
          have h1'' : IsMaximalTrendGrouping requireConn (g2 ++ gs2'.flatten) (g1 :: gs1') := by
            rw [heq2]; exact h1
          exact cannot_have_shorter_first_group requireConn h2'' h1'' hgt
      have hflat_eq : g1 ++ gs1'.flatten = g2 ++ gs2'.flatten := heq1.trans heq2.symm
      have hg_eq : g1 = g2 := by
        have h := congrArg (List.take g1.length) hflat_eq
        simpa [hlen_eq] using h
      subst hg_eq
      have hrem_eq : gs1'.flatten = gs2'.flatten := List.append_cancel_left hflat_eq
      have hsub1 : IsMaximalTrendGrouping requireConn gs1'.flatten gs1' :=
        ⟨rfl, fun g hg => h1.2.1 g (List.mem_cons_of_mem _ hg),
         List.IsChain.tail h1.2.2⟩
      have hsub2 : IsMaximalTrendGrouping requireConn gs1'.flatten gs2' :=
        ⟨hrem_eq.symm, fun g hg => h2.2.1 g (List.mem_cons_of_mem _ hg),
         List.IsChain.tail h2.2.2⟩
      exact congrArg (g1 :: ·) (ih hsub1 hsub2)

/-- **TT1 存在唯一性主定理**：对任意原子单枢块列，存在唯一的极大同向分离链划分（等于 `splitMaximalGroups`）。 -/
theorem maximalTrendGrouping_existsUnique {P : Type u} [LinearOrder P] {xs : List (Seg P)}
    (requireConn : Bool) (abs : List (AtomicBlock xs)) :
    ∃! groups, IsMaximalTrendGrouping requireConn abs groups :=
  ⟨splitMaximalGroups requireConn abs, splitMaximalGroups_spec requireConn abs,
   fun _ h => maximalTrendGrouping_unique requireConn h (splitMaximalGroups_spec requireConn abs)⟩

/-- 单个合法走势类型组转为主线 `Finished` 后，主线 `classifyTrend` 与归并标签完全一致且必有值。 -/
theorem chainToFinished_classifyTrend_eq {P : Type u} [LinearOrder P] {xs : List (Seg P)}
    (requireConn : Bool) {g : List (AtomicBlock xs)}
    (hne : g ≠ []) (hch : g.IsChain (fun a b => a.stop = b.first))
    (hval : IsValidTrendGroup requireConn g) :
    classifyTrend (chainToFinished g hne hch) = groupTrendKind requireConn g ∧
    (classifyTrend (chainToFinished g hne hch)).isSome = true := by
  rcases hval with h1 | ⟨h2, hdir⟩
  · cases g with
    | nil => exact absurd rfl hne
    | cons a t =>
      cases t with
      | nil =>
        have hcons : IsConsolidation (chainToFinished [a] hne hch) := rfl
        have hcl := (classifyTrend_eq_consolidation_iff _).mpr hcons
        simp [groupTrendKind, hcl]
      | cons _ _ => simp at h1
  · cases g with
    | nil => exact absurd rfl hne
    | cons a t =>
      cases t with
      | nil => simp at h2
      | cons b t' =>
        rcases hdir with hup | hdn
        · have hab_up := (List.isChain_cons_cons.mp hup).1
          have hup_chain : ((a :: b :: t').map AtomicBlock.center).IsChain
              (fun c1 c2 => gapUp c1.zZone.hull c2.zZone.hull) := by
            have haux : ∀ (l : List (AtomicBlock xs)),
                l.IsChain (fun u v => joinStep requireConn .uptrend u.center v.center = true) →
                (l.map AtomicBlock.center).IsChain (fun c1 c2 => gapUp c1.zZone.hull c2.zZone.hull) := by
              intro l
              induction l with
              | nil => intro _; exact List.IsChain.nil
              | cons u vs ih =>
                intro hc
                cases vs with
                | nil => simp
                | cons v vs' =>
                  obtain ⟨huv, hvs⟩ := List.isChain_cons_cons.mp hc
                  unfold joinStep sameTrendStep at huv
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at huv
                  exact List.isChain_cons_cons.mpr ⟨huv.2, ih hvs⟩
            exact haux (a :: b :: t') hup
          have hisUp : IsUptrend (chainToFinished (a :: b :: t') hne hch) :=
            ⟨by simp [chainToFinished], hup_chain⟩
          have hcl := (classifyTrend_eq_uptrend_iff _).mpr hisUp
          simp [groupTrendKind, hab_up, hcl]
        · have hab_dn := (List.isChain_cons_cons.mp hdn).1
          have hab_not_up : joinStep requireConn .uptrend a.center b.center = false :=
            Bool.eq_false_iff.mpr fun hu => joinStep_not_both requireConn _ _ ⟨hu, hab_dn⟩
          have hdn_chain : ((a :: b :: t').map AtomicBlock.center).IsChain
              (fun c1 c2 => gapDown c1.zZone.hull c2.zZone.hull) := by
            have haux : ∀ (l : List (AtomicBlock xs)),
                l.IsChain (fun u v => joinStep requireConn .downtrend u.center v.center = true) →
                (l.map AtomicBlock.center).IsChain (fun c1 c2 => gapDown c1.zZone.hull c2.zZone.hull) := by
              intro l
              induction l with
              | nil => intro _; exact List.IsChain.nil
              | cons u vs ih =>
                intro hc
                cases vs with
                | nil => simp
                | cons v vs' =>
                  obtain ⟨huv, hvs⟩ := List.isChain_cons_cons.mp hc
                  unfold joinStep sameTrendStep at huv
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at huv
                  exact List.isChain_cons_cons.mpr ⟨huv.2, ih hvs⟩
            exact haux (a :: b :: t') hdn
          have hisDn : IsDowntrend (chainToFinished (a :: b :: t') hne hch) :=
            ⟨by simp [chainToFinished], hdn_chain⟩
          have hcl := (classifyTrend_eq_downtrend_iff _).mpr hisDn
          simp [groupTrendKind, hab_not_up, hab_dn, hcl]

private theorem groupsToFinished_ne_nil {P : Type u} [LinearOrder P] {xs : List (Seg P)}
    {gs : List (List (AtomicBlock xs))} (hgs : gs ≠ [])
    (hne : ∀ g ∈ gs, g ≠ []) (hch : ∀ g ∈ gs, g.IsChain (fun a b => a.stop = b.first)) :
    groupsToFinished gs hne hch ≠ [] := by
  cases gs with
  | nil => exact absurd rfl hgs
  | cons _ _ => simp [groupsToFinished]

private theorem flatten_head_eq_head_head {α : Type _}
    {gs : List (List α)} (hgs : gs ≠ []) (hne : ∀ g ∈ gs, g ≠ []) :
    gs.flatten.head? = some ((gs.head hgs).head (hne _ (List.head_mem hgs))) := by
  cases gs with
  | nil => exact absurd rfl hgs
  | cons g0 rest =>
    cases g0 with
    | nil => exact absurd rfl (hne [] List.mem_cons_self)
    | cons a as => rfl

private theorem groupsToFinished_head {P : Type u} [LinearOrder P] {xs : List (Seg P)}
    {gs : List (List (AtomicBlock xs))} (hgs : gs ≠ [])
    (hne : ∀ g ∈ gs, g ≠ []) (hch : ∀ g ∈ gs, g.IsChain (fun a b => a.stop = b.first)) :
    (groupsToFinished gs hne hch).head?.map Finished.first =
      some (((gs.head hgs).head (hne _ (List.head_mem hgs))).first) := by
  cases gs with
  | nil => exact absurd rfl hgs
  | cons g0 gs' => simp [groupsToFinished, chainToFinished]

private theorem groupsToFinished_last {P : Type u} [LinearOrder P] {xs : List (Seg P)}
    {gs : List (List (AtomicBlock xs))} (hgs : gs ≠ [])
    (hne : ∀ g ∈ gs, g ≠ []) (hch : ∀ g ∈ gs, g.IsChain (fun a b => a.stop = b.first)) :
    (groupsToFinished gs hne hch).getLast?.map Finished.stop =
      some (((gs.getLast hgs).getLast (hne _ (List.getLast_mem hgs))).stop) := by
  induction gs with
  | nil => exact absurd rfl hgs
  | cons g0 gs' ih =>
    cases gs' with
    | nil => simp [groupsToFinished, chainToFinished]
    | cons g1 gs'' =>
      have hne' : ∀ g ∈ g1 :: gs'', g ≠ [] := fun g hg => hne g (List.mem_cons_of_mem g0 hg)
      have hch' : ∀ g ∈ g1 :: gs'', g.IsChain (fun a b => a.stop = b.first) :=
        fun g hg => hch g (List.mem_cons_of_mem g0 hg)
      have htail := ih (List.cons_ne_nil g1 gs'') hne' hch'
      have hne_rec : groupsToFinished (g1 :: gs'') hne' hch' ≠ [] :=
        groupsToFinished_ne_nil (List.cons_ne_nil g1 gs'') hne' hch'
      cases hr : groupsToFinished (g1 :: gs'') hne' hch' with
      | nil => exact absurd hr hne_rec
      | cons b bs =>
        rw [hr] at htail
        rw [show groupsToFinished (g0 :: g1 :: gs'') hne hch =
          chainToFinished g0 (hne g0 List.mem_cons_self) (hch g0 List.mem_cons_self) ::
            groupsToFinished (g1 :: gs'') hne' hch' from rfl]
        rw [hr]
        simpa only [List.getLast?_cons_cons, List.getLast_cons_cons] using htail

private theorem groupsToFinished_isChain {P : Type u} [LinearOrder P] {xs : List (Seg P)}
    (gs : List (List (AtomicBlock xs)))
    (hne : ∀ g ∈ gs, g ≠ [])
    (hch : ∀ g ∈ gs, g.IsChain (fun a b => a.stop = b.first))
    (hflat : gs.flatten.IsChain (fun a b => a.stop = b.first)) :
    (groupsToFinished gs hne hch).IsChain (fun a b => a.stop = b.first) := by
  induction gs with
  | nil => simp [groupsToFinished]
  | cons g0 gs' ih =>
    cases gs' with
    | nil => simp [groupsToFinished]
    | cons g1 gs'' =>
      have hfl := List.isChain_append.mp (by simpa [List.flatten_cons] using hflat)
      have hg0_ne := hne g0 List.mem_cons_self
      have hg1_ne := hne g1 (List.mem_cons_of_mem g0 List.mem_cons_self)
      have hseam : (g0.getLast hg0_ne).stop = (g1.head hg1_ne).first := by
        apply hfl.2.2 (g0.getLast hg0_ne) (List.getLast?_eq_some_getLast hg0_ne) (g1.head hg1_ne)
        cases g1 with
        | nil => exact absurd rfl hg1_ne
        | cons a as => simp
      have htail := ih (fun g hg => hne g (List.mem_cons_of_mem g0 hg))
        (fun g hg => hch g (List.mem_cons_of_mem g0 hg)) hfl.2.1
      simp only [groupsToFinished] at htail ⊢
      exact List.isChain_cons_cons.mpr ⟨by simpa [chainToFinished] using hseam, htail⟩

private theorem mem_groupsToFinished {P : Type u} [LinearOrder P] {xs : List (Seg P)}
    {gs : List (List (AtomicBlock xs))}
    {hne : ∀ g ∈ gs, g ≠ []} {hch : ∀ g ∈ gs, g.IsChain (fun a b => a.stop = b.first)}
    {b : Finished xs} (hb : b ∈ groupsToFinished gs hne hch) :
    ∃ (g : List (AtomicBlock xs)) (hg : g ∈ gs), b = chainToFinished g (hne g hg) (hch g hg) := by
  induction gs with
  | nil => simp [groupsToFinished] at hb
  | cons g0 gs' ih =>
    simp only [groupsToFinished, List.mem_cons] at hb
    rcases hb with rfl | hrest
    · exact ⟨g0, List.mem_cons_self, rfl⟩
    · obtain ⟨g, hg, rfl⟩ := ih hrest
      exact ⟨g, List.mem_cons_of_mem g0 hg, rfl⟩

/-- **TT1 塔对齐分解定理一（对接主线 `IsClassifiedChain`）**：
给定任意覆盖 `[0, xs.length)` 的非空相邻原子单枢块列 `abs`（例如规范行已完成前缀经 `restrictTake`
截短后的原子块列），显式叠加归并 `mergeTrendTypes requireConn abs hch` 产出的主线 `Finished xs` 列表
构成主线 `Chan.Proofs.TrendTypeBasics.IsClassifiedChain xs blocks`，且每块经主线 `classifyTrend`
恰属盘整、上涨、下跌之一。 -/
theorem mergeTrendTypes_isClassifiedChain {P : Type u} [LinearOrder P] {xs : List (Seg P)}
    (requireConn : Bool) (abs : List (AtomicBlock xs))
    (hne : abs ≠ [])
    (hfirst : abs.head?.map AtomicBlock.first = some 0)
    (hlast : abs.getLast?.map AtomicBlock.stop = some xs.length)
    (hch : abs.IsChain (fun a b => a.stop = b.first)) :
    IsClassifiedChain xs (mergeTrendTypes requireConn abs hch) := by
  have hsp := splitMaximalGroups_spec requireConn abs
  set gs := splitMaximalGroups requireConn abs
  have hgs_ne : gs ≠ [] := by
    intro hnil
    have hf := hsp.1
    rw [hnil] at hf
    exact hne hf.symm
  have hall_ne : ∀ g ∈ gs, g ≠ [] := by
    intro g hg
    rcases hsp.2.1 g hg with h1 | ⟨h2, _⟩ <;> (intro h; subst h; simp at *)
  have hblocks_ne : mergeTrendTypes requireConn abs hch ≠ [] := by
    unfold mergeTrendTypes
    exact groupsToFinished_ne_nil hgs_ne _ _
  have hhead_eq : (mergeTrendTypes requireConn abs hch).head?.map Finished.first = some 0 := by
    unfold mergeTrendTypes
    rw [groupsToFinished_head hgs_ne]
    have hf_head : gs.flatten.head?.map AtomicBlock.first = abs.head?.map AtomicBlock.first := by
      rw [hsp.1]
    rw [flatten_head_eq_head_head hgs_ne hall_ne, hfirst] at hf_head
    exact hf_head
  have hlast_eq : (mergeTrendTypes requireConn abs hch).getLast?.map Finished.stop = some xs.length := by
    unfold mergeTrendTypes
    rw [groupsToFinished_last hgs_ne]
    have hgl_ne : gs.getLast hgs_ne ≠ [] := hall_ne _ (List.getLast_mem hgs_ne)
    have hflat_last : abs.getLast hne = (gs.getLast hgs_ne).getLast hgl_ne := by
      have haux : ∀ (ls : List (List (AtomicBlock xs))) (hl : ls ≠ [])
          (hall : ∀ g ∈ ls, g ≠ []) (hfl : ls.flatten ≠ []),
          ls.flatten.getLast hfl = (ls.getLast hl).getLast (hall _ (List.getLast_mem hl)) := by
        intro ls
        induction ls with
        | nil => intro hl; exact absurd rfl hl
        | cons g0 ls' ih =>
          intro _ hall hfl
          cases ls' with
          | nil => simp
          | cons g1 ls'' =>
            have hfl' : (g1 :: ls'').flatten ≠ [] := by
              intro h0
              have hg1 := hall g1 (List.mem_cons_of_mem _ List.mem_cons_self)
              cases g1 with
              | nil => exact hg1 rfl
              | cons _ _ => simp [List.flatten_cons] at h0
            have hstep : (g0 ++ (g1 :: ls'').flatten).getLast (by simpa [List.flatten_cons] using hfl) =
                (g1 :: ls'').flatten.getLast hfl' := List.getLast_append_of_ne_nil _ hfl'
            have hih := ih (List.cons_ne_nil g1 ls'')
              (fun g hg => hall g (List.mem_cons_of_mem g0 hg)) hfl'
            simpa [List.flatten_cons] using hstep.trans hih
      have := haux gs hgs_ne hall_ne (hsp.1 ▸ hne)
      simpa [hsp.1] using this
    rw [← hflat_last]
    have hlast' := hlast
    rw [List.getLast?_eq_some_getLast hne] at hlast'
    simpa using hlast'
  have hblocks_chain : (mergeTrendTypes requireConn abs hch).IsChain (fun a b => a.stop = b.first) := by
    unfold mergeTrendTypes
    exact groupsToFinished_isChain gs _ _ (hsp.1 ▸ hch)
  have hall_some : ∀ b ∈ mergeTrendTypes requireConn abs hch, (classifyTrend b).isSome = true := by
    intro b hb
    unfold mergeTrendTypes at hb
    obtain ⟨g, hg, rfl⟩ := mem_groupsToFinished hb
    exact (chainToFinished_classifyTrend_eq requireConn _ _ (hsp.2.1 g hg)).2
  exact ⟨hblocks_ne, hhead_eq, hlast_eq, hblocks_chain, hall_some⟩

/-- **战略主控护栏 1（限制一致定理，单块版）**：
单个原子单枢块 `ab` 经显式叠加归并后，结果恰为 `[ab.toFinished]`，与原块本身完全一致，
且主线 `classifyTrend` 为 `some .consolidation`。 -/
theorem mergeTrendTypes_single_consistent {P : Type u} [LinearOrder P] {xs : List (Seg P)}
    (requireConn : Bool) (ab : AtomicBlock xs) :
    mergeTrendTypes requireConn [ab] (List.isChain_singleton ab) = [ab.toFinished] ∧
    classifyTrend ab.toFinished = some .consolidation := by
  constructor
  · unfold mergeTrendTypes
    simp [splitMaximalGroups, groupsToFinished, chainToFinished, AtomicBlock.toFinished]
  · exact (classifyTrend_eq_consolidation_iff _).mpr rfl

/-- **战略主控护栏 1（限制一致定理，孤立块版）**：
若首块 `x` 与后继块 `y` 均不满足同向分离（即 `x` 不在任何趋势链中），则 `splitMaximalGroups`
把 `x` 单独产出为 `[x]`，对应盘整块 `chainToFinished [x] ...` 与 `x.toFinished` 逐字段一致。 -/
theorem mergeTrendTypes_isolated_head_consistent {P : Type u} [LinearOrder P] {xs : List (Seg P)}
    (requireConn : Bool) (x y : AtomicBlock xs) (rest : List (AtomicBlock xs))
    (hnoUp : joinStep requireConn .uptrend x.center y.center = false)
    (hnoDn : joinStep requireConn .downtrend x.center y.center = false) :
    splitMaximalGroups requireConn (x :: y :: rest) =
      [x] :: splitMaximalGroups requireConn (y :: rest) := by
  rw [splitMaximalGroups]
  simp [hnoUp, hnoDn]

/-- 任意归并结果中的孤立单块组都与原单枢块一致，不依赖它位于块列首部。 -/
theorem isolatedAtomicBlock_consistent {P : Type u} [LinearOrder P] {xs : List (Seg P)}
    (a : AtomicBlock xs) :
    chainToFinished [a] (List.cons_ne_nil _ _) (List.isChain_singleton a) = a.toFinished ∧
      classifyTrend (chainToFinished [a] (List.cons_ne_nil _ _) (List.isChain_singleton a)) =
        some .consolidation := by
  constructor
  · simp [chainToFinished, AtomicBlock.toFinished]
  · exact (classifyTrend_eq_consolidation_iff _).mpr rfl

/-- **TT5 前半（盘整加盘整在本级只能经扩张或核重叠相邻）**：
在默认归并（`requireConn = false`）产出的走势类型分组中，任意相邻两个盘整型走势类型 `[a]` 与 `[b]`，
其两中枢的 `relPos` 绝不可能是 `separatedUp` 或 `separatedDown`，只能是
`expansionUp`、`expansionDown` 或 `coresOverlap`。 -/
theorem mergeTrendTypes_cons_adjacent_not_separated {P : Type u} [LinearOrder P] {xs : List (Seg P)}
    {abs : List (AtomicBlock xs)} {a b : AtomicBlock xs}
    (hpair : ([a], [b]) ∈ (splitMaximalGroups false abs).zip (splitMaximalGroups false abs).tail) :
    relPos a.center.zZone b.center.zZone = .expansionUp ∨
    relPos a.center.zZone b.center.zZone = .expansionDown ∨
    relPos a.center.zZone b.center.zZone = .coresOverlap := by
  have hsp := splitMaximalGroups_spec false abs
  have hch_zip : ∀ {α : Type _} (R : α → α → Prop) (l : List α),
      l.IsChain R → ∀ p ∈ l.zip l.tail, R p.1 p.2 := by
    intro α R l
    induction l with
    | nil => intro _ p hp; simp at hp
    | cons u t ih =>
      intro hc p hp
      cases t with
      | nil => simp at hp
      | cons v t' =>
        obtain ⟨huv, ht⟩ := List.isChain_cons_cons.mp hc
        simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hp
        rcases hp with rfl | hrest
        · exact huv
        · exact ih ht p hrest
  have hce := hch_zip _ _ hsp.2.2 ([a], [b]) hpair b rfl
  unfold CannotExtendGroup at hce
  simp only [List.getLast?_singleton, joinStep, sameTrendStep, Bool.not_false, Bool.true_or,
    Bool.true_and, decide_eq_false_iff_not] at hce
  unfold relPos
  split
  · rename_i hgu; exact absurd hgu hce.1
  · split
    · rename_i hgd; exact absurd hgd hce.2
    · split
      · exact Or.inl rfl
      · split
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)

/-- 途径二升级块与主线 `Finished` 摩擦引理（承接 FM-24 `classifyTrend_eq_none_of_adjacent_expandsWith`）：
若某完成块含两个相邻扩张中枢（如 `R` 途径二升级块在 `.maxExt` 下的双枢 `[z1, z2]`），
则该块在主线 `classifyTrend` 下恒返回 `none`，既不是盘整也不是趋势。 -/
theorem upgradeBlock_classifyTrend_none {P : Type u} [LinearOrder P] {xs : List (Seg P)}
    (b : Finished xs) {z1 z2 : Center P}
    (hcs : b.centers = [z1, z2]) (hexp : expandsWith z1 z2 = true) :
    classifyTrend b = none :=
  classifyTrend_eq_none_of_adjacent_expandsWith b (by rw [hcs]; exact List.mem_cons_self) hexp

end

end ChanLab.TrendType
