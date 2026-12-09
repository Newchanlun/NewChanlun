module

public import Chan.Defs.Base.Instance
public import Chan.Defs.Alt.Zigzag
public import Chan.Defs.Level.CarryNine
public import Chan.Proofs.AltBasics
public import Chan.Proofs.CanonicalTowerExistence
public import Chan.Proofs.LivenessBasics
public import Chan.Proxy.Macd

/-!
# M14 四种基底实例的交替输出、接口套用与跨周期 MACD 分离陈述（FM-34，#2709；反例先行修订 r1）

本文件列出 `#2709` 待证清单中主干尚缺的一般陈述（均以 `sorry` 占位）及所需辅助定义，
覆盖四种基底的交替谓词刻画、基底接口字段与级别序、以 `BaseInterface` 为前提的核心定理桥接与四实例套用、
跨基底级别名读数定义，以及主干 `Chan.Proxy.macdSeq` 上的跨周期分离陈述。
-/

@[expose] public section

namespace Chan.Proofs.BaseInstanceBasics

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Level Chan.Defs.Limits
open Chan.Proofs.AltBasics Chan.Proofs.CanonicalTower Chan.Proofs.LivenessBasics
open Chan.Proxy

universe u

section Helpers

variable {P : Type u} [LinearOrder P]

/-- 交替序列满足共端折线条件：任意相邻两段的前段折线终点等于后段折线起点。 -/
def IsZigzagAlt (s : AltSeq P) : Prop :=
  ∀ p ∈ s.items.zip s.items.tail, p.1.zigEnd = p.2.zigStart

/-- 交替序列的每一段由 `entry`、`exit` 派生的净价格方向等于所标方向。仅当段来自 `Segment` 时两价是真实首尾价；
`alternateRanges` 产出的段两价是按方向代填的包络两端（见 `Chan.Defs.Alt.Seg` 文档串）。 -/
def HasStrictPriceDir (s : AltSeq P) : Prop :=
  ∀ x ∈ s.items, x.priceDir? = some x.dir

/-- 交替序列的任意相邻两段前段出口价等于后段入口价。对 `alternateRanges` 产出的段，两价是代填的包络两端，
此谓词与 `IsZigzagAlt` 逐项同义。 -/
def HasJoinedEndpoints (s : AltSeq P) : Prop :=
  ∀ p ∈ s.items.zip s.items.tail, p.1.exit = p.2.entry

/-- 以周期倍数 `k` 取每根粗周期 K 线收盘价（第 `k * m + (k - 1)` 个细周期采样点）的粗周期序列。 -/
def coarseClose (k : Nat) (price : Nat → ℚ) : Nat → ℚ :=
  fun m => price (k * m + (k - 1))

/-- 恒为零的细周期价格序列。 -/
def fineZero : Nat → ℚ :=
  fun _ => 0

/-- 在首根粗周期的前 `k - 1` 个细周期取 `1`、其余时刻取 `0` 的细周期价格序列。 -/
def fineLeadPulse (k : Nat) : Nat → ℚ :=
  fun t => if t < k - 1 then 1 else 0

end Helpers

/-! ## 第 1 项：四种基底产出方向交替区间序列及各自强性质 -/

section Item1Alternating

variable {P : Type u} [LinearOrder P]

/-- 对任意基底实例 `b` 与任意合法输入 `x`，输出序列满足 `AltSeq.alternating`，即相邻段方向相反。 -/
theorem baseInterface_output_alternating {tag : BaseTag} (b : BaseInterface tag P) (x : b.Input) :
    ((b.build x).seq.items).IsChain (fun a c => a.dir ≠ c.dir) := by
  sorry

/-- 若交替序列满足 `HasStrictPriceDir`，则其相邻段的真实端价方向 `priceDir?` 也严格交替。 -/
theorem priceDir_chain_of_strictPriceDir (s : AltSeq P) (h : HasStrictPriceDir s) :
    s.items.IsChain (fun a b => a.priceDir? ≠ b.priceDir?) := by
  sorry

/-- 对任意局部分型列 `fs`，`directPivots fs` 中相邻分型的顶底类型严格交替。 -/
theorem directPivots_kind_alternating (fs : List (LocalFractal P)) :
    (directPivots fs).IsChain (fun a b => a.kind ≠ b.kind) := by
  sorry

/-- 对任意带来源跨度的区间列 `xs`，`priceRuns xs` 的每一段均满足真实端价方向严格等于所标方向。 -/
theorem priceRuns_strictPriceDir (xs : List (Bar P × Span)) :
    HasStrictPriceDir (priceRuns xs) := by
  sorry

/-- 对任意初始包含策略、取笔规则、起点、线段规则配置与原始 K 线列，`segmentBase` 的输出满足
`HasStrictPriceDir` 与 `HasJoinedEndpoints`（相邻段在真实端价处相接，不要求共端折线 `IsZigzagAlt`）。 -/
theorem segmentBase_strictPriceDir_and_joined (policy : InitIncludePolicy)
    (r : PenRule) (start : Nat) (cfg : SegRuleConfig) (xs : List (Bar P)) :
    let s := ((segmentBase policy r start cfg).build xs).seq
    HasStrictPriceDir s ∧ HasJoinedEndpoints s := by
  sorry

/-- 对任意初始包含策略与原始 K 线列，`fractalDirectBase` 的输出同时满足
`HasStrictPriceDir`、`IsZigzagAlt` 与 `HasJoinedEndpoints`。 -/
theorem fractalDirectBase_strictPriceDir_zigzag_joined (policy : InitIncludePolicy)
    (xs : List (Bar P)) :
    let s := ((fractalDirectBase policy).build xs).seq
    HasStrictPriceDir s ∧ IsZigzagAlt s ∧ HasJoinedEndpoints s := by
  sorry

/-- 对任意初始包含策略与原始 K 线列，`klineOverlapBase` 的输出同时满足
`HasStrictPriceDir`、`IsZigzagAlt` 与 `HasJoinedEndpoints`。 -/
theorem klineOverlapBase_strictPriceDir_zigzag_joined (policy : InitIncludePolicy)
    (xs : List (Bar P)) :
    let s := ((klineOverlapBase policy).build xs).seq
    HasStrictPriceDir s ∧ IsZigzagAlt s ∧ HasJoinedEndpoints s := by
  sorry

/-- 对任意时间戳严格递增的逐笔成交序列 `ts`，`tickBase` 的输出同时满足 `HasStrictPriceDir`、
`IsZigzagAlt`、`HasJoinedEndpoints`，且相邻两段的来源跨度首尾相接。 -/
theorem tickBase_strictPriceDir_zigzag_joined_spans
    (ts : (tickBase (P := P)).Input) :
    let s := (tickBase.build ts).seq
    HasStrictPriceDir s ∧ IsZigzagAlt s ∧ HasJoinedEndpoints s ∧
      (∀ p ∈ s.items.zip s.items.tail, p.1.source.last = p.2.source.first) := by
  sorry

end Item1Alternating

/-! ## 第 2 项：四种基底的 `BaseInterface` 字段核对与同标签级别序 -/

section Item2BaseInterface

variable {P : Type u} [LinearOrder P]

/-- 四种基底在空输入上的 `build` 字段均返回空交替序列。 -/
theorem fourBases_empty_input_nil (policy : InitIncludePolicy) (r : PenRule)
    (start : Nat) (cfg : SegRuleConfig) :
    ((segmentBase (P := P) policy r start cfg).build []).seq.items = [] ∧
    ((fractalDirectBase (P := P) policy).build []).seq.items = [] ∧
    ((klineOverlapBase (P := P) policy).build []).seq.items = [] ∧
    ((tickBase (P := P)).build ⟨[], .nil⟩).seq.items = [] := by
  sorry

/-- 同基底标签下的 `BaseLevel.atMost` 满足自反性、传递性与反对称性。 -/
theorem baseLevel_atMost_preorder {tag : BaseTag} (a b c : BaseLevel tag) :
    BaseLevel.atMost a a = true ∧
    (BaseLevel.atMost a b = true → BaseLevel.atMost b c = true → BaseLevel.atMost a c = true) ∧
    (BaseLevel.atMost a b = true → BaseLevel.atMost b a = true → a = b) := by
  sorry

end Item2BaseInterface

/-! ## 第 3 项：四实例直接套用主干核心定理（核心定理改写为以 `BaseInterface` 为前提的版本不在本票） -/

section Item3CoreBridgeAndInstances

variable {P : Type u} [LinearOrder P]

/-- 四实例套用一：`segmentBase` 直接套用主干 `Chan.Proofs.CanonicalTower.localCanonical_carry_param_eq`（该定理对任意 `AltSeq` 成立，基底输出 `(b.build x).seq` 是其特例），
在任意合法参数与原始 K 线列上得到对象唯一的局部规范分解塔。 -/
theorem segmentBase_localCanonical_carry_eq (policy : InitIncludePolicy) (r : PenRule)
    (start : Nat) (cfg : SegRuleConfig) (p : CarryNineParams) (dir : CoarseDirPolicy)
    (xs : List (Bar P)) :
    ∃ a : LocalCanonicalDecomp (carryNineRule p) dir ((segmentBase policy r start cfg).build xs).seq,
      ∀ c : LocalCanonicalDecomp (carryNineRule p) dir ((segmentBase policy r start cfg).build xs).seq,
        a = c := by
  sorry

/-- 四实例套用二：`fractalDirectBase` 直接套用主干 `Chan.Proofs.CanonicalTower.localCanonical_carry_param_eq`（该定理对任意 `AltSeq` 成立，基底输出 `(b.build x).seq` 是其特例），
在任意初始包含策略与原始 K 线列上得到对象唯一的局部规范分解塔。 -/
theorem fractalDirectBase_localCanonical_carry_eq (policy : InitIncludePolicy)
    (p : CarryNineParams) (dir : CoarseDirPolicy) (xs : List (Bar P)) :
    ∃ a : LocalCanonicalDecomp (carryNineRule p) dir ((fractalDirectBase policy).build xs).seq,
      ∀ c : LocalCanonicalDecomp (carryNineRule p) dir ((fractalDirectBase policy).build xs).seq,
        a = c := by
  sorry

/-- 四实例套用三：`klineOverlapBase` 直接套用主干 `Chan.Proofs.CanonicalTower.localCanonical_carry_param_eq`（该定理对任意 `AltSeq` 成立，基底输出 `(b.build x).seq` 是其特例），
在任意初始包含策略与原始 K 线列上得到对象唯一的局部规范分解塔。 -/
theorem klineOverlapBase_localCanonical_carry_eq (policy : InitIncludePolicy)
    (p : CarryNineParams) (dir : CoarseDirPolicy) (xs : List (Bar P)) :
    ∃ a : LocalCanonicalDecomp (carryNineRule p) dir ((klineOverlapBase policy).build xs).seq,
      ∀ c : LocalCanonicalDecomp (carryNineRule p) dir ((klineOverlapBase policy).build xs).seq,
        a = c := by
  sorry

/-- 四实例套用四：`tickBase` 直接套用主干 `Chan.Proofs.CanonicalTower.localCanonical_carry_param_eq`（该定理对任意 `AltSeq` 成立，基底输出 `(b.build x).seq` 是其特例），
在任意严格增时逐笔序列上得到对象唯一的局部规范分解塔。 -/
theorem tickBase_localCanonical_carry_eq (p : CarryNineParams) (dir : CoarseDirPolicy)
    (ts : (tickBase (P := P)).Input) :
    ∃ a : LocalCanonicalDecomp (carryNineRule p) dir (tickBase.build ts).seq,
      ∀ c : LocalCanonicalDecomp (carryNineRule p) dir (tickBase.build ts).seq,
        a = c := by
  sorry

end Item3CoreBridgeAndInstances

/-! ## 第 5 项：主干 `Chan.Proxy.macdSeq` 上的跨周期同粗收盘分离陈述 -/

section Item5ProxyMacdSeparation

/-- 对任意周期倍数 `k ≥ 2` 与任意粗周期下标 `m`，`fineZero` 与 `fineLeadPulse k`
按 `coarseClose k` 采样得到的粗周期收盘序列逐点相等。 -/
theorem coarseClose_fineZero_eq_fineLeadPulse (k : Nat) (hk : 2 ≤ k) (m : Nat) :
    coarseClose k fineZero m = coarseClose k (fineLeadPulse k) m := by
  sorry

/-- 对任意周期倍数 `k ≥ 2` 与任意首值播种参数 `MacdParams.firstValue fast slow sig hOrder`，
在首根粗周期收盘时刻 `k - 1`，主干 `macdSeq` 对 `fineZero` 给出零 `dif`，对 `fineLeadPulse k`
给出严格为负的 `dif`，因而二者虽具相同粗周期收盘序列却在细周期 `dif` 上分离。 -/
theorem proxy_macdSeq_dif_separates_on_same_coarseClose (k : Nat) (hk : 2 ≤ k)
    (fast slow sig : ℕ+) (hOrder : fast < slow) :
    let p := MacdParams.firstValue fast slow sig hOrder
    (macdSeq p fineZero (k - 1)).dif = 0 ∧
      (macdSeq p (fineLeadPulse k) (k - 1)).dif < 0 := by
  sorry

/-- 在上条陈述的条件下若进一步满足 `1 < sig`，则在首根粗周期收盘时刻 `k - 1`，
主干 `macdSeq` 对 `fineZero` 给出零 `hist`，对 `fineLeadPulse k` 给出严格为负的 `hist`。 -/
theorem proxy_macdSeq_hist_separates_on_same_coarseClose (k : Nat) (hk : 2 ≤ k)
    (fast slow sig : ℕ+) (hOrder : fast < slow) (hsig : 1 < sig) :
    let p := MacdParams.firstValue fast slow sig hOrder
    (macdSeq p fineZero (k - 1)).hist = 0 ∧
      (macdSeq p (fineLeadPulse k) (k - 1)).hist < 0 := by
  sorry

/-- 对任意周期倍数 `k ≥ 2`、任意首值播种的细周期参数 `(fast, slow, sig)` 与任意粗周期参数 `q`（周期与播种方式均不限），
细周期 `macdSeq` 在各粗周期收盘时刻 `k * m + (k - 1)` 的读数不能对所有细周期价格序列都等于粗周期收盘序列
`coarseClose k price` 上的 `macdSeq q` 读数；即「把细周期 MACD 参数调大等于大周期图」在主干代理实现上不成立。 -/
theorem proxy_fine_macd_ne_coarse_macd (k : Nat) (hk : 2 ≤ k)
    (fast slow sig : ℕ+) (hOrder : fast < slow) (q : MacdParams) :
    ¬ ∀ price : ℕ → ℚ, ∀ m : ℕ,
      macdSeq (MacdParams.firstValue fast slow sig hOrder) price (k * m + (k - 1)) =
        macdSeq q (coarseClose k price) m := by
  sorry

end Item5ProxyMacdSeparation

end Chan.Proofs.BaseInstanceBasics
