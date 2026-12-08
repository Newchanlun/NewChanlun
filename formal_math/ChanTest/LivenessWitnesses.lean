module

public import Chan.Defs.Limits.Liveness
public import Chan.Defs.Alt.Zigzag
public import Chan.Proofs.DivergenceLimitsBoundedTerm
public import Chan.Proofs.CanonicalTowerExistence
public import Chan.Proofs.CutChainBasics

/-! # 无限走势、柱集可观测性、最终稳定与有界终结具体见证与反例

本文件收录 `Chan.Proofs.LivenessBasics` 相关的具体计算见证、反例见证、规格分离见证与前提可满足性实例，涵盖 `prefixOf`、`PrefixObservable`、`EventuallyStable`、`DecompExistsSpec`、`WeakSafetySpec` 与 `UnboundedWeakSafetySpec`、`BoundedTerminationSpec` 与 `BoundedTerminationPerLayer` 以及 `MinThree` 合法塔相关陈述；各条所用手给对象与具体范围见各声明说明。 -/

@[expose] public section

namespace ChanTest.LivenessWitnesses

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Limits
open Chan.Defs.Order Chan.Defs.Path Chan.Defs.Signal
open Chan.Proofs.CanonicalTower Chan.Proofs.CutChainBasics
open Chan.Proofs.DivergenceLimitsBoundedTerm

/-! ## `prefixOf`、`PrefixObservable` 与 `EventuallyStable` 见证 -/

/-- 手给交替布尔无限路径 `false, true, false, true, ...`。 -/
def altBoolPath : InfPath Bool := fun t => decide (t % 2 = 1)

/-- 手给恒假布尔无限路径。 -/
def zeroBoolPath : InfPath Bool := fun _ => false

/-- 手给布尔读数器：读取历史末项，空历史取 `false`。 -/
def lastBoolReadout (h : History Bool) : Bool := h.getLast?.getD false

/-- 手给布尔读数器：读取历史首项，空历史取 `false`。 -/
def headBoolReadout (h : History Bool) : Bool := h.headD false

/-- 手给按位置布尔读数器：读取历史第 `i` 项，越界时取 `false`。 -/
def indexBoolReadout (h : History Bool) (i : Nat) : Bool := h[i]?.getD false

/-- 具体计算见证：在手给路径 `altBoolPath` 上核验 `prefixOf altBoolPath 4` 的长度为 `4`、
内容为 `[false, true, false, true]`，以及 `prefixOf altBoolPath 2` 是其列表前缀，
并给出 `prefixOf_isPrefix_of_le` 与 `prefixOf_eq_of_le` 的前提可满足实例（`2 ≤ 4` 与 `prefixOf altBoolPath 4 = prefixOf altBoolPath 4`）。 -/
theorem wit_prefixOf_basic :
    (prefixOf altBoolPath 4).length = 4 ∧
    prefixOf altBoolPath 4 = [false, true, false, true] ∧
    IsPrefix (prefixOf altBoolPath 2) (prefixOf altBoolPath 4) ∧
    (2 ≤ 4 ∧ prefixOf altBoolPath 4 = prefixOf altBoolPath 4) := by
  refine ⟨by decide, by decide, ?_, by decide, rfl⟩
  exact ⟨[false, true], by decide⟩

private theorem prefixOf_modify_eq {P : Type*} (x : InfPath P) (n : Nat) (v : P) :
    prefixOf (fun i => if i < n then x i else v) n = prefixOf x n := by
  apply List.ext_getElem
  · simp [prefixOf]
  · intro i hi _
    have hin : i < n := by simpa [prefixOf] using hi
    simp [prefixOf]

private theorem prefixOf_alt_tail_eq (x : InfPath Bool) (n : Nat) :
    prefixOf (fun i => if i < n then x i else decide (i % 2 = 1)) n = prefixOf x n := by
  apply List.ext_getElem
  · simp [prefixOf]
  · intro i hi _
    have hin : i < n := by simpa [prefixOf] using hi
    simp [prefixOf]

private theorem lastBoolReadout_prefixOf_succ (x : InfPath Bool) (k : Nat) :
    lastBoolReadout (prefixOf x (k + 1)) = x k := by
  unfold lastBoolReadout
  rw [List.getLast?_eq_getElem?]
  have hlen : (prefixOf x (k + 1)).length = k + 1 := by simp [prefixOf]
  rw [hlen, Nat.add_sub_cancel]
  have hlt : k < k + 1 := Nat.lt_succ_self k
  simp only [prefixOf, List.getElem?_ofFn, dite_eq_left hlt, Option.getD_some]

/-- 补集反例与前提见证：在 `InfPath Bool` 上，「存在时刻 `t` 使 `x t = true`」满足 `PrefixObservable`，
而其补性质「对任意时刻 `t` 均有 `x t = false`」不满足 `PrefixObservable`；首个合取项同时给出满足 `PrefixObservable` 的路径性质实例，
可实例化 `prefixObservable_and`、`prefixObservable_or` 与 `prefixObservable_iExists` 的前提。 -/
theorem wit_prefixObservable_open_and_complement_fails :
    PrefixObservable (fun x : InfPath Bool => ∃ t, x t = true) ∧
    ¬ PrefixObservable (fun x : InfPath Bool => ∀ t, x t = false) := by
  constructor
  · intro x ⟨t, ht⟩
    refine ⟨t + 1, fun y hpre => ⟨t, ?_⟩⟩
    have hget := congrArg (fun l : List Bool => l[t]?) hpre
    have hlt : t < t + 1 := Nat.lt_succ_self t
    simpa only [prefixOf, List.getElem?_ofFn, dite_eq_left hlt, Option.some.injEq, ht] using hget
  · intro hobs
    obtain ⟨n, hn⟩ := hobs zeroBoolPath (fun _ => rfl)
    let y : InfPath Bool := fun i => if i < n then false else true
    have hpre : prefixOf y n = prefixOf zeroBoolPath n := prefixOf_modify_eq zeroBoolPath n true
    have hy := hn y hpre n
    simp [y] at hy

/-- 可数交反例：在 `InfPath Bool` 上，对每个 `k : Nat`，单点条件 `x k = false` 均满足 `PrefixObservable`，
但它们的可数交 `∀ k, x k = false` 不满足 `PrefixObservable`。 -/
theorem wit_prefixObservable_countable_inter_fails :
    (∀ k : Nat, PrefixObservable (fun x : InfPath Bool => x k = false)) ∧
    ¬ PrefixObservable (fun x : InfPath Bool => ∀ k, x k = false) := by
  constructor
  · intro k x hx
    refine ⟨k + 1, fun y hpre => ?_⟩
    have hget := congrArg (fun l : List Bool => l[k]?) hpre
    have hlt : k < k + 1 := Nat.lt_succ_self k
    simpa only [prefixOf, List.getElem?_ofFn, dite_eq_left hlt, Option.some.injEq, hx] using hget
  · exact wit_prefixObservable_open_and_complement_fails.2

/-- 分离见证：对手给末项读数器 `lastBoolReadout` 与手给恒假路径 `zeroBoolPath`，
`EventuallyStable lastBoolReadout zeroBoolPath` 成立，
但 `EventuallyStable lastBoolReadout` 不满足 `PrefixObservable`，且对任意 `n`，
`lastBoolReadout` 在前缀 `prefixOf zeroBoolPath n` 上均不满足 `Confirmed`；
首个合取项同时见证 `eventuallyStable_comp` 的前提可满足。 -/
theorem wit_eventuallyStable_not_prefixObservable_and_not_confirmed :
    EventuallyStable lastBoolReadout zeroBoolPath ∧
    ¬ PrefixObservable (EventuallyStable lastBoolReadout) ∧
    ∀ n, ¬ Confirmed lastBoolReadout (prefixOf zeroBoolPath n) := by
  have hzero : ∀ m, lastBoolReadout (prefixOf zeroBoolPath m) = false := by
    intro m
    cases m with
    | zero => rfl
    | succ k => exact lastBoolReadout_prefixOf_succ zeroBoolPath k
  have hstab : EventuallyStable lastBoolReadout zeroBoolPath := by
    unfold EventuallyStable
    rw [Filter.HasBasis.eventuallyConst_iff' Filter.atTop_basis (fun _ _ => le_rfl)]
    exact ⟨0, trivial, fun m _ => by simp [hzero]⟩
  refine ⟨hstab, ?_, ?_⟩
  · intro hobs
    obtain ⟨n, hn⟩ := hobs zeroBoolPath hstab
    let y : InfPath Bool := fun i => if i < n then false else decide (i % 2 = 1)
    have hy : EventuallyStable lastBoolReadout y := hn y (prefixOf_alt_tail_eq zeroBoolPath n)
    unfold EventuallyStable at hy
    rw [Filter.HasBasis.eventuallyConst_iff' Filter.atTop_basis (fun _ _ => le_rfl)] at hy
    obtain ⟨N, _, hN⟩ := hy
    let k := max n N
    have hkN : N ≤ k := Nat.le_max_right n N
    have hkn : n ≤ k := Nat.le_max_left n N
    have h1 := hN (2 * k + 1) (show N ≤ 2 * k + 1 by omega)
    have h2 := hN (2 * k + 2) (show N ≤ 2 * k + 2 by omega)
    have h12 : lastBoolReadout (prefixOf y (2 * k + 1)) = lastBoolReadout (prefixOf y (2 * k + 2)) :=
      h1.trans h2.symm
    have hv1 : lastBoolReadout (prefixOf y (2 * k + 1)) = false := by
      rw [lastBoolReadout_prefixOf_succ]
      have hge : ¬ (2 * k < n) := by omega
      have hmod : (2 * k) % 2 = 0 := by omega
      simp [y, hge, hmod]
    have hv2 : lastBoolReadout (prefixOf y (2 * k + 2)) = true := by
      rw [lastBoolReadout_prefixOf_succ]
      have hge : ¬ (2 * k + 1 < n) := by omega
      have hmod : (2 * k + 1) % 2 = 1 := by omega
      simp [y, hge, hmod]
    rw [hv1, hv2] at h12
    cases h12
  · intro n hc
    have htail := hc [true]
    have hlhs : lastBoolReadout (prefixOf zeroBoolPath n ++ [true]) = true := by
      simp [lastBoolReadout]
    rw [hlhs, hzero n] at htail
    cases htail

/-- 前提见证：手给读数器 `headBoolReadout` 在手给路径 `zeroBoolPath` 的长度为 `1` 的前缀 `prefixOf zeroBoolPath 1` 上满足 `Confirmed`，
手给按位置读数器 `indexBoolReadout` 满足延迟 `0` 的 `DelayedCausal`（分别见证 `eventuallyStable_of_confirmed_prefix` 与 `eventuallyStable_of_delayedCausal` 的前提可满足）。 -/
theorem wit_confirmed_and_delayedCausal_premises :
    Confirmed headBoolReadout (prefixOf zeroBoolPath 1) ∧
    DelayedCausal indexBoolReadout 0 := by
  constructor
  · intro tail
    simp [headBoolReadout, prefixOf, zeroBoolPath]
  · intro h i hi
    have htake : (h.take (i + 0 + 1))[i]? = h[i]? := by
      rw [List.getElem?_take_of_lt (by omega)]
    simp [indexBoolReadout, htake]

/-! ## 违反接口律规则 `badNoLawsRule` 在手给单段基底上的单行塔实例见证 -/

/-- 手给单段底层交替序列（价位 `[0, 2]`）。 -/
def oneSegBase : AltSeq Nat := ⟨prices [0, 2], by decide +kernel⟩

/-- 在 `oneSegBase` 上手给单块 `[0, 1]` 的切点行。 -/
def oneSegRow : CutChain oneSegBase.items.length :=
  ⟨[0, 1], by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- 基于 `badNoLawsRule`、粗化策略 `.firstSegment` 与手给基底 `oneSegBase` 构造的手给单行塔（切点行取 `oneSegRow`）。 -/
def oneRowBadTower : LevelTower badNoLawsRule .firstSegment oneSegBase :=
  ⟨⟨[oneSegRow], by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

/-- 具体实例见证：证 `badNoLawsRule` 不满足 `InterfaceLaws`，且在手给基底 `oneSegBase` 上，
手给单行塔 `oneRowBadTower` 满足 `ValidDecomp oneRowBadTower = true`、
`badNoLawsRule.ends 0 oneSegBase.items [] 0 ≠ []`、
`oneRowBadTower.cuts.head? = some [0, 1]` 与 `(badNoLawsRule.rank 0 oneSegBase.items [] 0 1).isSome = true`（仅核该单个基底上的 `DecompExistsSpec` 存在体与首块进展子句，
不直接证明对全部历史全称的 `DecompExistsSpec`）。 -/
theorem wit_decompExistsSpec_badNoLawsRule :
    ¬ InterfaceLaws badNoLawsRule ∧
    ValidDecomp oneRowBadTower = true ∧
    badNoLawsRule.ends 0 oneSegBase.items [] 0 ≠ [] ∧
    oneRowBadTower.cuts.head? = some [0, 1] ∧
    (badNoLawsRule.rank 0 oneSegBase.items [] 0 1).isSome = true := by
  exact ⟨badNoLawsRule_not_interfaceLaws, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-! ## `UnboundedWeakSafetySpec` 与 `WeakSafetySpec` 的分离见证及反方向蕴含前提实例 -/

/-- 默认参数九段规则 `carryNineRule CarryNineParams.default` 的简记。 -/
abbrev carryDefault : BlockRule.{0} := carryNineRule CarryNineParams.default

/-- 手给整数价位上的三段成核样本（来源跨度依次为 `[0,1]`、`[1,2]`、`[2,3]`，核为 `[6,8]`）。 -/
def wsSteps : List (Seg Int) :=
  [ Seg.ofBounds .down ⟨6, 10, by decide⟩ ⟨0, 1, by decide⟩ 10 6 (by decide) (by decide)
  , Seg.ofBounds .up   ⟨6, 8,  by decide⟩ ⟨1, 2, by decide⟩ 6  8 (by decide) (by decide)
  , Seg.ofBounds .down ⟨5, 8,  by decide⟩ ⟨2, 3, by decide⟩ 8  5 (by decide) (by decide) ]

/-- 由手给段表 `wsSteps` 在窗口 `0` 至 `3` 上经 `Center.window?` 算得的中枢（核端点与第三段跨度见 `wit_wsCenter_props`）。 -/
def wsCenter : Center Int :=
  (Center.window? wsSteps 0 3).get (by decide +kernel)

/-- 校验 `wsCenter` 的核心端点、第三段跨度与段表长度。 -/
theorem wit_wsCenter_props :
    wsSteps.length = 3 ∧
    wsCenter.core.lo = 6 ∧ wsCenter.core.hi = 8 ∧
    wsCenter.c.source.first = 2 ∧ wsCenter.c.source.last = 3 := by
  decide +kernel

/-- 手给空段表分解（供弱安全与有界终结见证共用，类型上绑定 `carryDefault`）。 -/
def emptyCarryDecomp (depth : Nat) :
    {d : Decomposition Int // d.rule = carryDefault ∧ d.depth = depth} :=
  ⟨{
    depth := depth
    rule := carryDefault
    steps := []
    marks := [0]
    closingDir? := fun _ => none
    closingAtBase := fun _ _ => rfl
    ledger := {
      validMarks := by decide
      price := fun i => Fin.elim0 i
      legal := by simp
      completed := []
      aligned := rfl
      centers := []
      chronological := by simp
      actual := by simp
      respectsCuts := by simp
      accounts := by simp
      origin := 0
      originBounded := Nat.zero_le _
    }
  }, rfl, rfl⟩

/-- 手给非空段表（`wsSteps`）且无中枢的分解（类型上绑定 `carryDefault`）。 -/
def stepsNoCenterDecomp (depth : Nat) :
    {d : Decomposition Int // d.rule = carryDefault ∧ d.depth = depth} :=
  ⟨{
    depth := depth
    rule := carryDefault
    steps := wsSteps
    marks := [0]
    closingDir? := fun i => wsSteps[i]?.map Seg.dir
    closingAtBase := fun _ _ => rfl
    ledger := {
      validMarks := by decide +kernel
      price := fun i => DirectedEndpoints.fromSeg wsSteps[i.val]
      legal := by simp
      completed := []
      aligned := rfl
      centers := []
      chronological := by simp
      actual := by simp
      respectsCuts := by simp
      accounts := by simp
      origin := 0
      originBounded := Nat.zero_le _
    }
  }, rfl, rfl⟩

/-- 手给的登记单中枢 `wsCenter` 的分解（类型上绑定 `carryDefault`）。 -/
def formedWsDecomp (depth : Nat) :
    {d : Decomposition Int // d.rule = carryDefault ∧ d.depth = depth} :=
  ⟨{
    depth := depth
    rule := carryDefault
    steps := wsSteps
    marks := [0]
    closingDir? := fun i => wsSteps[i]?.map Seg.dir
    closingAtBase := fun _ _ => rfl
    ledger := {
      validMarks := by decide +kernel
      price := fun i => DirectedEndpoints.fromSeg wsSteps[i.val]
      legal := by simp
      completed := []
      aligned := rfl
      centers := [wsCenter]
      chronological := by simp
      actual := by
        intro z hz
        rw [List.mem_singleton.mp hz]
        decide +kernel
      respectsCuts := by
        intro z hz j hj
        rw [List.mem_singleton.mp hz, List.mem_singleton.mp hj]
        decide +kernel
      accounts := by simp
      origin := 0
      originBounded := Nat.zero_le _
    }
  }, rfl, rfl⟩

/-- 手给买点谓词：分解段表为空（`d.steps = []`）。 -/
def wsBuyNow (d : Decomposition Int) : Prop := d.steps = []

/-- 手给延迟登记开关读层器（仅类型上绑定 `carryDefault`，输出手给常量分解，
并非由该规则切分算得）：当 `h.length = 1` 时返回 `emptyCarryDecomp depth`；
否则当 `h[0]?` 与 `h[4]?` 均存在且前者不大于后者时返回含 `wsCenter` 的 `formedWsDecomp depth`，
其余情况返回无中枢的 `stepsNoCenterDecomp depth`。 -/
def delayedWsReader : StageReader Int carryDefault := fun depth h =>
  if h.length = 1 then
    emptyCarryDecomp depth
  else
    match h[0]?, h[4]? with
    | some a, some b => if a ≤ b then formedWsDecomp depth else stepsNoCenterDecomp depth
    | _, _ => stepsNoCenterDecomp depth

/-- 手给整数无限路径：按列表 `[10, 6, 8, 5, 10]` 取值，越界时恒取 `10`。 -/
def delayedExitPath : InfPath Int :=
  fun t => ([10, 6, 8, 5, 10] : List Int).getD t 10

/-- 分离见证：在 `Int`、规则 `carryDefault`、手给延迟登记开关读层器 `delayedWsReader`（段表与中枢为手给常量）与手给买点谓词 `wsBuyNow` 上，
`UnboundedWeakSafetySpec` 成立而 `WeakSafetySpec` 不成立；
该反例表明 `weakSafety_of_unbounded_of_immediate_registration` 的即时登记前提不能删去。 -/
theorem wit_unboundedWeakSafety_without_weakSafety :
    UnboundedWeakSafetySpec carryDefault delayedWsReader wsBuyNow ∧
    ¬ WeakSafetySpec carryDefault delayedWsReader wsBuyNow := by
  constructor
  · intro x depth buy t _ hbuy ⟨z, hz, _, _⟩
    have hbuy_zero : buy = 0 := by
      unfold wsBuyNow delayedWsReader at hbuy
      by_cases h1 : (prefixOf x (buy + 1)).length = 1
      · simp [prefixOf] at h1
        exact h1
      · simp only [h1, ↓reduceIte] at hbuy
        cases h0 : (prefixOf x (buy + 1))[0]? <;> cases h4 : (prefixOf x (buy + 1))[4]? <;>
          simp [h0, h4, stepsNoCenterDecomp, wsSteps] at hbuy
        split at hbuy <;> simp [formedWsDecomp, wsSteps] at hbuy
    subst hbuy_zero
    unfold delayedWsReader at hz
    have hne1 : (prefixOf x (t + 1)).length ≠ 1 := by
      simp [prefixOf]
      omega
    rw [ite_eq_right hne1] at hz
    cases h0 : (prefixOf x (t + 1))[0]? with
    | none =>
      rw [h0] at hz
      simp [stepsNoCenterDecomp] at hz
    | some a =>
      cases h4 : (prefixOf x (t + 1))[4]? with
      | none =>
        rw [h0, h4] at hz
        simp [stepsNoCenterDecomp] at hz
      | some b =>
        rw [h0, h4] at hz
        dsimp only at hz
        by_cases hab : a ≤ b
        · have ha : x 0 = a := by
            have h0' : (prefixOf x (t + 1))[0]? = some (x 0) := by
              simp [prefixOf]
            exact Option.some.inj (h0'.symm.trans h0)
          have hlt4 : 4 < t + 1 := by
            by_contra hge
            have hnone : (prefixOf x (t + 1))[4]? = none := by
              rw [List.getElem?_eq_none]
              simp [prefixOf]
              omega
            rw [hnone] at h4
            cases h4
          have hb : x 4 = b := by
            have h4' : (prefixOf x (t + 1))[4]? = some (x 4) := by
              simp [prefixOf, hlt4]
            exact Option.some.inj (h4'.symm.trans h4)
          exact ⟨4, by decide, by rw [ha, hb]; exact hab⟩
        · rw [ite_eq_right hab] at hz
          simp [stepsNoCenterDecomp] at hz
  · intro hweak
    have hbuy : wsBuyNow (delayedWsReader 0 (prefixOf delayedExitPath 1)).val := by
      simp [wsBuyNow, delayedWsReader, prefixOf, emptyCarryDecomp]
    have hcen : wsCenter ∈ (delayedWsReader 0 (prefixOf delayedExitPath 5)).val.ledger.centers := by
      have hpre5 : prefixOf delayedExitPath 5 = [10, 6, 8, 5, 10] := by decide
      rw [hpre5]
      unfold delayedWsReader
      change wsCenter ∈ (formedWsDecomp 0).val.ledger.centers
      simp [formedWsDecomp]
    obtain ⟨exitTime, hgt, hle, hprice⟩ :=
      hweak delayedExitPath 0 0 4 (by decide) hbuy wsCenter hcen 3
        wit_wsCenter_props.2.2.2.2.symm (by decide) (by decide)
    have hcases : exitTime = 1 ∨ exitTime = 2 ∨ exitTime = 3 := by omega
    rcases hcases with rfl | rfl | rfl <;>
      exact (by decide +kernel : ¬ delayedExitPath 0 ≤ delayedExitPath _) hprice

/-- 手给即时登记开关读层器（仅类型上绑定 `carryDefault`，输出手给常量分解，
并非由该规则切分算得）：当 `h.length = 1` 时返回 `emptyCarryDecomp depth`；
否则当 `h[0]?` 与 `h[3]?` 均存在且前者不大于后者时返回含 `wsCenter` 的 `formedWsDecomp depth`，
其余情况返回无中枢的 `stepsNoCenterDecomp depth`。 -/
def immediateWsReader : StageReader Int carryDefault := fun depth h =>
  if h.length = 1 then
    emptyCarryDecomp depth
  else
    match h[0]?, h[3]? with
    | some a, some b => if a ≤ b then formedWsDecomp depth else stepsNoCenterDecomp depth
    | _, _ => stepsNoCenterDecomp depth

/-- 前提可满足见证：在 `Int`、规则 `carryDefault`、手给即时登记开关读层器 `immediateWsReader` 与手给买点谓词 `wsBuyNow` 上，
`Int` 无最小元（`∀ p : Int, ∃ q : Int, q < p`，
定理 `weakSafety_of_unbounded_of_immediate_registration` 本身不要求此项）、即时登记前提（对任意 `x`、`depth`、`t`、`z`，
若 `z` 在 `prefixOf x (t + 1)` 账本中出现且 `z.c.source.last ≤ t`，
则 `z` 在 `prefixOf x (z.c.source.last + 1)` 账本中已出现）、
`UnboundedWeakSafetySpec` 与 `WeakSafetySpec` 同时成立。 -/
theorem wit_immediate_registration_premises :
    (∀ p : Int, ∃ q : Int, q < p) ∧
    (∀ (x : InfPath Int) (depth t : Nat) (z : Center Int),
      z ∈ (immediateWsReader depth (prefixOf x (t + 1))).val.ledger.centers →
      z.c.source.last ≤ t →
      z ∈ (immediateWsReader depth (prefixOf x (z.c.source.last + 1))).val.ledger.centers) ∧
    UnboundedWeakSafetySpec carryDefault immediateWsReader wsBuyNow ∧
    WeakSafetySpec carryDefault immediateWsReader wsBuyNow := by
  have hnoBot : ∀ p : Int, ∃ q : Int, q < p := fun p => ⟨p - 1, by omega⟩
  have hmem_iff : ∀ (x : InfPath Int) (depth t : Nat) (z : Center Int),
      z ∈ (immediateWsReader depth (prefixOf x (t + 1))).val.ledger.centers →
      z = wsCenter ∧ 3 ≤ t ∧ x 0 ≤ x 3 := by
    intro x depth t z hz
    unfold immediateWsReader at hz
    by_cases h1 : (prefixOf x (t + 1)).length = 1
    · rw [ite_eq_left h1] at hz
      simp [emptyCarryDecomp] at hz
    · rw [ite_eq_right h1] at hz
      cases h0 : (prefixOf x (t + 1))[0]? with
      | none =>
        rw [h0] at hz
        simp [stepsNoCenterDecomp] at hz
      | some a =>
        cases h3 : (prefixOf x (t + 1))[3]? with
        | none =>
          rw [h0, h3] at hz
          simp [stepsNoCenterDecomp] at hz
        | some b =>
          rw [h0, h3] at hz
          dsimp only at hz
          by_cases hab : a ≤ b
          · rw [ite_eq_left hab] at hz
            simp only [formedWsDecomp, List.mem_singleton] at hz
            have hlt3 : 3 < t + 1 := by
              by_contra hge
              have hnone : (prefixOf x (t + 1))[3]? = none := by
                rw [List.getElem?_eq_none]
                simp [prefixOf]
                omega
              rw [hnone] at h3
              cases h3
            have ha : x 0 = a := by
              have h0' : (prefixOf x (t + 1))[0]? = some (x 0) := by simp [prefixOf]
              exact Option.some.inj (h0'.symm.trans h0)
            have hb : x 3 = b := by
              have h3' : (prefixOf x (t + 1))[3]? = some (x 3) := by simp [prefixOf, hlt3]
              exact Option.some.inj (h3'.symm.trans h3)
            exact ⟨hz, by omega, by rw [ha, hb]; exact hab⟩
          · rw [ite_eq_right hab] at hz
            simp [stepsNoCenterDecomp] at hz
  have hreg : ∀ (x : InfPath Int) (depth t : Nat) (z : Center Int),
      z ∈ (immediateWsReader depth (prefixOf x (t + 1))).val.ledger.centers →
      z.c.source.last ≤ t →
      z ∈ (immediateWsReader depth (prefixOf x (z.c.source.last + 1))).val.ledger.centers := by
    intro x depth t z hz _
    obtain ⟨rfl, _, hle⟩ := hmem_iff x depth t z hz
    rw [wit_wsCenter_props.2.2.2.2]
    unfold immediateWsReader
    have hne1 : (prefixOf x 4).length ≠ 1 := by simp [prefixOf]
    have h0 : (prefixOf x 4)[0]? = some (x 0) := by simp [prefixOf]
    have h3 : (prefixOf x 4)[3]? = some (x 3) := by simp [prefixOf]
    rw [ite_eq_right hne1, h0, h3]
    dsimp only
    rw [ite_eq_left hle]
    simp [formedWsDecomp]
  have hweak : WeakSafetySpec carryDefault immediateWsReader wsBuyNow := by
    intro x depth buy t _ hbuy z hz m hm _ _
    have hbuy_zero : buy = 0 := by
      unfold wsBuyNow immediateWsReader at hbuy
      by_cases h1 : (prefixOf x (buy + 1)).length = 1
      · simp [prefixOf] at h1
        exact h1
      · simp only [h1, ↓reduceIte] at hbuy
        cases h0 : (prefixOf x (buy + 1))[0]? <;> cases h3 : (prefixOf x (buy + 1))[3]? <;>
          simp [h0, h3, stepsNoCenterDecomp, wsSteps] at hbuy
        split at hbuy <;> simp [formedWsDecomp, wsSteps] at hbuy
    subst hbuy_zero
    obtain ⟨rfl, _, hle⟩ := hmem_iff x depth t z hz
    rw [hm, wit_wsCenter_props.2.2.2.2]
    exact ⟨3, by decide, le_rfl, hle⟩
  have hunb : UnboundedWeakSafetySpec carryDefault immediateWsReader wsBuyNow := by
    intro x depth buy t hbt hbuy ⟨z, hz, hbm, hmt⟩
    obtain ⟨e, he1, _, he2⟩ := hweak x depth buy t hbt hbuy z hz _ rfl hbm hmt
    exact ⟨e, he1, he2⟩
  exact ⟨hnoBot, hreg, hunb, hweak⟩

/-! ## 有界终结的抽象读层器分离见证与 `carryDefault` 塔支撑前提实例 -/

/-- 手给完成谓词（整数价位）：当前层段表非空。 -/
def completeNonEmptyInt (_ : Unit) (d : Decomposition Int) : Prop := d.steps ≠ []

/-- 手给抽象几何时钟读层器（仅类型上绑定规则 `carryDefault`，`3 ^ k` 阈值由时钟手给，
并非由九段规则机制导出）：层 `k` 在 `3 ^ k ≤ h.length` 时返回手给非空段表分解 `stepsNoCenterDecomp k`，
否则返回空段表分解 `emptyCarryDecomp k`。 -/
def carryGeomClock : StageReader Int carryDefault := fun k h =>
  if 3 ^ k ≤ h.length then stepsNoCenterDecomp k else emptyCarryDecomp k

/-- 手给抽象单步时钟读层器（仅类型上绑定规则 `carryDefault`，并非由该规则切分算得）：空历史返回 `emptyCarryDecomp k`，
非空历史返回手给非空段表分解 `stepsNoCenterDecomp k`。 -/
def carryClockOne : StageReader Int carryDefault := fun k h =>
  if h.isEmpty then emptyCarryDecomp k else stepsNoCenterDecomp k

private theorem carryGeomClock_complete_iff (x : InfPath Int) (k m : Nat) :
    completeNonEmptyInt () (carryGeomClock k (prefixOf x m)).val ↔ 3 ^ k ≤ m := by
  unfold completeNonEmptyInt carryGeomClock
  have hlen : (prefixOf x m).length = m := by simp [prefixOf]
  rw [hlen]
  by_cases h : 3 ^ k ≤ m
  · simp [h, stepsNoCenterDecomp, wsSteps]
  · simp [h, emptyCarryDecomp]

private theorem lt_three_pow (k : Nat) : k < 3 ^ k := by
  induction k with
  | zero => decide
  | succ n ih =>
    have hpow : 3 ^ (n + 1) = 3 ^ n * 3 := Nat.pow_succ 3 n
    omega

/-- 抽象读层器规格分离见证（虽名含 `carryNine`，但所用 `carryGeomClock` 仅在类型上绑定 `carryDefault`，
并非由九段规则机制导出）：在手给几何时钟读层器 `carryGeomClock`、恒真活性、恒真待决、完成谓词 `completeNonEmptyInt` 与恒假升级谓词上，
按层界 `fun k => 3 ^ k` 的 `BoundedTerminationPerLayer` 成立，
而对任意跨层共用常数界 `B` 的 `BoundedTerminationSpec` 均不成立；同时给出存在待决实例的合取项，
见证 `boundedTerminationPerLayer_mono_bound` 与 `not_boundedTerminationSpec_zero` 的前提可满足。 -/
theorem wit_carryNine_perLayer_true_uniform_false :
    BoundedTerminationPerLayer carryDefault carryGeomClock (fun _ => True) (fun k => 3 ^ k)
      (fun (_ : Unit) _ => True) completeNonEmptyInt (fun _ _ => False) ∧
    (∀ B : Nat, ¬ BoundedTerminationSpec carryDefault carryGeomClock (fun _ => True) B
      (fun (_ : Unit) _ => True) completeNonEmptyInt (fun _ _ => False)) ∧
    (∃ (x : InfPath Int) (n depth : Nat) (id : Unit),
      True ∧ (fun (_ : Unit) (_ : Decomposition Int) => True) id
        (carryGeomClock depth (prefixOf x n)).val) := by
  refine ⟨?_, ?_, (fun _ => 0), 0, 0, (), trivial, trivial⟩
  · intro x _ n k _ _
    refine ⟨n + 3 ^ k, ?_, le_rfl, Or.inl ?_⟩
    · have hpos : 0 < 3 ^ k := Nat.pow_pos (by decide)
      omega
    · rw [carryGeomClock_complete_iff]
      omega
  · intro B hU
    obtain ⟨m, _, hmle, hres⟩ := hU (fun _ => 0) trivial 0 B () trivial
    rcases hres with hcomp | ⟨_, _, hf⟩
    · rw [carryGeomClock_complete_iff] at hcomp
      have hlt : B < 3 ^ B := lt_three_pow B
      omega
    · exact hf

/-- 跨层共用界正例见证（虽名含 `carryNine`，但所用 `carryClockOne` 为手给抽象单步时钟读层器，仅在类型上绑定 `carryDefault`，
并非由九段规则机制导出）：在 `carryClockOne`、恒真活性、恒真待决、完成谓词 `completeNonEmptyInt` 与恒假升级谓词上，
跨层共用界 `1` 的 `BoundedTerminationSpec` 成立（可实例化 `boundedTerminationSpec_mono_bound` 的前提）。 -/
theorem wit_carryNine_uniform_bound_one :
    BoundedTerminationSpec carryDefault carryClockOne (fun _ => True) 1
      (fun (_ : Unit) _ => True) completeNonEmptyInt (fun _ _ => False) := by
  intro x _ n k _ _
  refine ⟨n + 1, Nat.lt_succ_self _, le_rfl, Or.inl ?_⟩
  have hne : (prefixOf x (n + 1)).isEmpty = false := by simp [prefixOf]
  simp [completeNonEmptyInt, carryClockOne, hne, stepsNoCenterDecomp, wsSteps]

/-- 手给自然数价位上的空交替基底（段列为空）。 -/
def emptyNatAlt : AltSeq Nat := ⟨[], by decide⟩

/-- 在 `bPos` 上手给的单块切点行 `[0, 5]`。 -/
def bPosCarryRow : CutChain bPos.items.length :=
  ⟨[0, 5], by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- 在规则 `carryDefault`、粗化策略 `.firstSegment` 与基底 `bPos` 上手给的单行塔（切点行取 `bPosCarryRow`）。 -/
def bPosCarryTower : LevelTower carryDefault .firstSegment bPos :=
  ⟨⟨[bPosCarryRow], by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

/-- 手给布尔开关基底：`true` 取 `bPos`，`false` 取空基底 `emptyNatAlt`。 -/
def bPosOrEmpty : Bool → AltSeq Nat
  | true => bPos
  | false => emptyNatAlt

/-- 对应 `bPosOrEmpty` 的手给开关塔：`true` 取单行塔 `bPosCarryTower`，
`false` 取 `emptyTower carryDefault .firstSegment emptyNatAlt`。 -/
def towerBPosOrEmptyBool : (flag : Bool) → LevelTower carryDefault .firstSegment (bPosOrEmpty flag)
  | true => bPosCarryTower
  | false => emptyTower carryDefault .firstSegment emptyNatAlt

/-- 手给的按历史长度切换基底的抽取器：当 `6 ≤ h.length` 时返回 `bPos`，否则返回空基底 `emptyNatAlt`。 -/
def extractBPosOrEmpty (h : History Nat) : AltSeq Nat :=
  bPosOrEmpty (decide (6 ≤ h.length))

/-- 对应 `extractBPosOrEmpty` 的手给塔族：当 `6 ≤ h.length` 时取单行塔 `bPosCarryTower`，否则取空塔。 -/
def towerBPosOrEmpty (h : History Nat) :
    LevelTower carryDefault .firstSegment (extractBPosOrEmpty h) :=
  towerBPosOrEmptyBool (decide (6 ≤ h.length))

/-- 手给自然数价位上的空段表分解（类型上绑定 `carryDefault`）。 -/
def emptyNatDecomp (depth : Nat) :
    {d : Decomposition Nat // d.rule = carryDefault ∧ d.depth = depth} :=
  ⟨{
    depth := depth
    rule := carryDefault
    steps := []
    marks := [0]
    closingDir? := fun _ => none
    closingAtBase := fun _ _ => rfl
    ledger := {
      validMarks := by decide
      price := fun i => Fin.elim0 i
      legal := by simp
      completed := []
      aligned := rfl
      centers := []
      chronological := by simp
      actual := by simp
      respectsCuts := by simp
      accounts := by simp
      origin := 0
      originBounded := Nat.zero_le _
    }
  }, rfl, rfl⟩

/-- 手给自然数价位上的非空段表分解（类型上绑定 `carryDefault`，以 `bPos.items` 作段表，中枢表为空）。 -/
def bPosNatDecomp (depth : Nat) :
    {d : Decomposition Nat // d.rule = carryDefault ∧ d.depth = depth} :=
  ⟨{
    depth := depth
    rule := carryDefault
    steps := bPos.items
    marks := [0]
    closingDir? := fun i => bPos.items[i]?.map Seg.dir
    closingAtBase := fun _ _ => rfl
    ledger := {
      validMarks := by decide +kernel
      price := fun i => DirectedEndpoints.fromSeg bPos.items[i.val]
      legal := by simp
      completed := []
      aligned := rfl
      centers := []
      chronological := by simp
      actual := by simp
      respectsCuts := by simp
      accounts := by simp
      origin := 0
      originBounded := Nat.zero_le _
    }
  }, rfl, rfl⟩

/-- 手给开关读层器（仅类型上绑定 `carryDefault`，输出手给常量分解，
并非由该规则切分算得）：当 `depth = 1` 且 `6 ≤ h.length` 时返回 `bPosNatDecomp depth`，
否则返回 `emptyNatDecomp depth`。 -/
def towerBackedReader : StageReader Nat carryDefault := fun depth h =>
  if depth = 1 ∧ 6 ≤ h.length then bPosNatDecomp depth else emptyNatDecomp depth

/-- 手给自然数价位完成谓词：段表非空。 -/
def completeNonEmptyNat (_ : Unit) (d : Decomposition Nat) : Prop := d.steps ≠ []

private theorem extractBPosOrEmpty_len (h : History Nat) :
    (extractBPosOrEmpty h).items.length ≤ h.length := by
  have hbPosLen : bPos.items.length = 6 := by decide +kernel
  unfold extractBPosOrEmpty
  cases hb : decide (6 ≤ h.length)
  · simp [bPosOrEmpty, emptyNatAlt]
  · have h6 : 6 ≤ h.length := of_decide_eq_true hb
    simpa [bPosOrEmpty, hbPosLen] using h6

private theorem towerBPosOrEmpty_valid (h : History Nat) :
    ValidDecomp (towerBPosOrEmpty h) = true := by
  have hbPosValid : ValidDecomp bPosCarryTower = true := by decide +kernel
  unfold towerBPosOrEmpty extractBPosOrEmpty
  cases decide (6 ≤ h.length)
  · exact validDecomp_emptyTower carryDefault .firstSegment emptyNatAlt
  · exact hbPosValid

private theorem towerBackedReader_hcomp : ∀ (h : History Nat) depth (id : Unit), 0 < depth →
    completeNonEmptyNat id (towerBackedReader depth h).val →
    ∃ row, (towerBPosOrEmpty h).partition.rows[depth - 1]? = some row := by
  intro h depth _ _ hcomp
  unfold completeNonEmptyNat towerBackedReader at hcomp
  split at hcomp
  · rename_i hcond
    obtain ⟨rfl, h6⟩ := hcond
    have hdec : decide (6 ≤ h.length) = true := decide_eq_true h6
    unfold towerBPosOrEmpty extractBPosOrEmpty
    rw [hdec]
    exact ⟨bPosCarryRow, rfl⟩
  · simp [emptyNatDecomp] at hcomp

/-- 前提可满足见证：在规则 `carryDefault`、手给抽取器 `extractBPosOrEmpty`、手给塔族 `towerBPosOrEmpty`、
手给开关读层器 `towerBackedReader` 以及恒真活性、恒真待决、完成谓词 `completeNonEmptyNat` 与恒假升级谓词上，
同时满足 `not_uniform_boundedTermination_of_minThree_tower` 的全部前提（`MinThree carryDefault`、
抽取段数不超过历史长度、`ValidDecomp = true`、正层深完成与升级的第 `depth - 1` 行支撑，
以及对每个 `k` 存在路径 `x` 与 `k ≤ depth` 在 `prefixOf x 1` 上待决），
并在具体历史 `[0, 0, 0, 0, 0, 0]` 的层 `1` 上满足 `completeNonEmptyNat`。 -/
theorem wit_minThree_tower_premises :
    MinThree carryDefault ∧
    (∀ h : History Nat, (extractBPosOrEmpty h).items.length ≤ h.length) ∧
    (∀ h : History Nat, ValidDecomp (towerBPosOrEmpty h) = true) ∧
    (∀ h depth id, 0 < depth →
      completeNonEmptyNat id (towerBackedReader depth h).val →
      ∃ row, (towerBPosOrEmpty h).partition.rows[depth - 1]? = some row) ∧
    (∀ h depth id, 0 < depth →
      (fun (_ : Unit) (_ : Decomposition Nat) => False) id (towerBackedReader depth h).val →
      ∃ row, (towerBPosOrEmpty h).partition.rows[depth - 1]? = some row) ∧
    (∀ k, ∃ (x : InfPath Nat) (depth : Nat) (id : Unit), True ∧ k ≤ depth ∧
      (fun (_ : Unit) (_ : Decomposition Nat) => True) id
        (towerBackedReader depth (prefixOf x 1)).val) ∧
    completeNonEmptyNat () (towerBackedReader 1 [0, 0, 0, 0, 0, 0]).val := by
  refine ⟨carry_minThree, extractBPosOrEmpty_len, towerBPosOrEmpty_valid,
    towerBackedReader_hcomp, fun _ _ _ _ hf => False.elim hf,
    fun k => ⟨fun _ => 0, k, (), trivial, le_rfl, trivial⟩, ?_⟩
  simp [completeNonEmptyNat, towerBackedReader, bPosNatDecomp]
  decide +kernel

/-- 手给待决谓词（自然数价位）：所读分解的层深为 `1`。 -/
def pendDepthOneNat (_ : Unit) (d : Decomposition Nat) : Prop := d.depth = 1

/-- 前提可满足见证：在规则 `carryDefault`、手给抽取器 `extractBPosOrEmpty`、
手给塔族 `towerBPosOrEmpty` 与手给开关读层器 `towerBackedReader` 上，取恒真活性、待决谓词 `pendDepthOneNat`、
完成谓词 `completeNonEmptyNat`、恒假升级谓词与常值按层界 `fun _ => 6`（此界仅用于构造本实例，不声称紧界），
同时满足 `three_pow_le_add_perLayer_of_minThree_tower` 的全部前提（含 `BoundedTerminationPerLayer`、
`0 < 1` 及起点 `n = 0`、层深 `1` 的待决实例），且该实例的结论 `3 ^ 1 ≤ 0 + (fun _ : Nat => 6) 1` 成立。 -/
theorem wit_perLayer_tower_premises :
    MinThree carryDefault ∧
    (∀ h : History Nat, (extractBPosOrEmpty h).items.length ≤ h.length) ∧
    (∀ h : History Nat, ValidDecomp (towerBPosOrEmpty h) = true) ∧
    (∀ h depth id, 0 < depth →
      completeNonEmptyNat id (towerBackedReader depth h).val →
      ∃ row, (towerBPosOrEmpty h).partition.rows[depth - 1]? = some row) ∧
    (∀ h depth id, 0 < depth →
      (fun (_ : Unit) (_ : Decomposition Nat) => False) id (towerBackedReader depth h).val →
      ∃ row, (towerBPosOrEmpty h).partition.rows[depth - 1]? = some row) ∧
    BoundedTerminationPerLayer carryDefault towerBackedReader (fun _ => True) (fun _ => 6)
      pendDepthOneNat completeNonEmptyNat (fun _ _ => False) ∧
    0 < 1 ∧
    (∃ (x : InfPath Nat) (id : Unit), True ∧
      pendDepthOneNat id (towerBackedReader 1 (prefixOf x 0)).val) ∧
    3 ^ 1 ≤ 0 + (fun _ : Nat => 6) 1 := by
  refine ⟨carry_minThree, extractBPosOrEmpty_len, towerBPosOrEmpty_valid,
    towerBackedReader_hcomp, fun _ _ _ _ hf => False.elim hf, ?_, by decide,
    ⟨fun _ => 0, (), trivial, (towerBackedReader 1 (prefixOf (fun _ => 0) 0)).property.2⟩,
    by decide⟩
  intro x _ n depth _ hp
  have hd : depth = 1 := by
    have h1 : (towerBackedReader depth (prefixOf x n)).val.depth = 1 := hp
    rw [(towerBackedReader depth (prefixOf x n)).property.2] at h1
    exact h1
  subst hd
  refine ⟨n + 6, by omega, le_rfl, Or.inl ?_⟩
  have h6 : 6 ≤ (prefixOf x (n + 6)).length := by simp [prefixOf]
  simp [completeNonEmptyNat, towerBackedReader, h6, bPosNatDecomp]
  decide +kernel

end ChanTest.LivenessWitnesses
