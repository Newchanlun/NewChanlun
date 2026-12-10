module

public import ChanLab.Proved.Option.RatioStructIso
public import ChanLab.Proved.Option.RatioMonotone
public import ChanLab.Proved.Option.RatioHomogeneityParity
import Chan.Proofs.InterfaceLaws

/-!
# 期权比价、美式平价与结构同构内核见证集（#2634 猜想第三批癸）

本模块给出本任务全部最短反例与非平凡结构同构见证，全部由 Lean 内核直接检验，
支撑已否证区文件与结构同构类归属图的分离论证。
-/

namespace ChanLab.Option.Ratio

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order Chan.Defs.Path Chan.Defs.Signal
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws
open ChanLab.Tower ChanLab.Signal

@[expose] public section

/-! ## 一、价格折线构造辅助 -/

/-- 由有限自然数价位列构造单段（方向由相邻端点严格大小决定）。 -/
def mkSegNat (a b : Nat) (h : a ≠ b) : Seg Nat :=
  if hlt : a < b then
    ⟨.up, ⟨a, b, Nat.le_of_lt hlt⟩, ⟨0, 1, Nat.zero_le 1⟩, a, b, ⟨le_rfl, Nat.le_of_lt hlt⟩, ⟨Nat.le_of_lt hlt, le_rfl⟩⟩
  else
    have hgt : b < a := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) h.symm
    ⟨.down, ⟨b, a, Nat.le_of_lt hgt⟩, ⟨0, 1, Nat.zero_le 1⟩, a, b, ⟨Nat.le_of_lt hgt, le_rfl⟩, ⟨le_rfl, Nat.le_of_lt hgt⟩⟩

/-- 按价位列表直接构造 `Seg Nat` 段列（不依赖高阶包装，便于内核展开）。 -/
def segsOfPricesNat : List Nat → List (Seg Nat)
  | [] => []
  | [_] => []
  | a :: b :: rest =>
    if h : a = b then
      segsOfPricesNat (b :: rest)
    else
      mkSegNat a b h :: segsOfPricesNat (b :: rest)

/-- 将价位映射 `f : Nat → Nat` 逐段作用于 `Seg Nat`（保方向，端点取 `min/max`；用于测试非单调或退化变换）。 -/
def mapSegTotalNat (f : Nat → Nat) (s : Seg Nat) : Seg Nat :=
  let a := f s.entry
  let b := f s.exit
  let lo' := min a b
  let hi' := max a b
  ⟨s.dir, ⟨lo', hi', min_le_max⟩, s.source, a, b, ⟨min_le_left a b, le_max_left a b⟩,
    ⟨min_le_right a b, le_max_right a b⟩⟩

/-! ## 二、原 P4 逆命题最短反例与高阶异序型同构见证 -/

/-- 最短 2 段异序型结构同构对 A：`[0, 2, 1]`（首上，末点高于起点）。 -/
def iso2A : List (Seg Nat) := segsOfPricesNat [0, 2, 1]

/-- 最短 2 段异序型结构同构对 B：`[1, 2, 0]`（首上，末点低于起点）。 -/
def iso2B : List (Seg Nat) := segsOfPricesNat [1, 2, 0]

/-- 2 段异序型 `AltSeq` 对 A。 -/
def iso2AAlt : AltSeq Nat :=
  ⟨iso2A, by decide +kernel⟩

/-- 2 段异序型 `AltSeq` 对 B。 -/
def iso2BAlt : AltSeq Nat :=
  ⟨iso2B, by decide +kernel⟩

/-- 3 段有中枢核心（`CanSeedCenter = true`）的异序型同构对 A：`[0, 1, 0, 1]`。 -/
def iso3A : List (Seg Nat) := segsOfPricesNat [0, 1, 0, 1]

/-- 3 段有中枢核心（`CanSeedCenter = true`）的异序型同构对 B：`[0, 1, 0, 2]`。 -/
def iso3B : List (Seg Nat) := segsOfPricesNat [0, 1, 0, 2]

/-- 4 段有切点（`walkRow = [3]`）的异序型同构对 A：`[0, 1, 0, 3, 2]`。 -/
def iso4A : List (Seg Nat) := segsOfPricesNat [0, 1, 0, 3, 2]

/-- 4 段有切点（`walkRow = [3]`）的异序型同构对 B：`[0, 2, 1, 4, 3]`。 -/
def iso4B : List (Seg Nat) := segsOfPricesNat [0, 2, 1, 4, 3]

/-- 5 段带三买（`cut = 5` 处 `isThirdBuy = true`）的异序型同构对 A：`[1, 0, 1, 0, 3, 2]`。 -/
def iso5A : List (Seg Nat) := segsOfPricesNat [1, 0, 1, 0, 3, 2]

/-- 5 段带三买（`cut = 5` 处 `isThirdBuy = true`）的异序型同构对 B：`[1, 0, 2, 0, 3, 2]`。 -/
def iso5B : List (Seg Nat) := segsOfPricesNat [1, 0, 2, 0, 3, 2]

/-! ## 三、Q1 比价 K 线构造反例见证 -/

/-- Q1 看跌/正股最短 2-tick 反例：
正股 `S = [1, 4]`，看跌 `P = [3, 2]`（严格递减且差分 `Δ_P = -1/3 ∈ [-1, 0]`）。
取法 (a) 端点相除给出 `ratioHighA = 3/4 < 2 = ratioLowA`（直接高低倒挂），
而取法 (b) 真实盘中极值为 `ratioHighB = 3`、`ratioLowB = 1/2`。 -/
def q1PutBar : SyncBar ℚ :=
  ⟨(⟨(3 : ℚ), by norm_num⟩, ⟨(1 : ℚ), by norm_num⟩),
    [(⟨(2 : ℚ), by norm_num⟩, ⟨(4 : ℚ), by norm_num⟩)]⟩

/-- Q1 一般两独立正价标的 3 根 2-tick 同步 K 线（取法 a 全合法但与取法 b 成核结果相反）。
Bar 0: `(3,1),(4,1)` -> a/b 均为 `[3,4]`；
Bar 1: `(4,1),(1,2)` -> a 为 `[1,2]`（合法区间），b 为 `[1/2,4]`；
Bar 2: `(3,1),(4,1)` -> a/b 均为 `[3,4]`。 -/
def q1IndepBar0 : SyncBar ℚ :=
  ⟨(⟨(3 : ℚ), by norm_num⟩, ⟨(1 : ℚ), by norm_num⟩),
    [(⟨(4 : ℚ), by norm_num⟩, ⟨(1 : ℚ), by norm_num⟩)]⟩

def q1IndepBar1 : SyncBar ℚ :=
  ⟨(⟨(4 : ℚ), by norm_num⟩, ⟨(1 : ℚ), by norm_num⟩),
    [(⟨(1 : ℚ), by norm_num⟩, ⟨(2 : ℚ), by norm_num⟩)]⟩

def q1IndepBar2 : SyncBar ℚ :=
  ⟨(⟨(3 : ℚ), by norm_num⟩, ⟨(1 : ℚ), by norm_num⟩),
    [(⟨(4 : ℚ), by norm_num⟩, ⟨(1 : ℚ), by norm_num⟩)]⟩

/-- 由 3 根满足区间合法的同步 K 线按取法 (a) 构造的 3 段列（上-下-上）。 -/
def mkIndepSegsA (b0 b1 b2 : SyncBar ℚ)
    (h0 : b0.ratioLowA ≤ b0.ratioHighA)
    (h1 : b1.ratioLowA ≤ b1.ratioHighA)
    (h2 : b2.ratioLowA ≤ b2.ratioHighA) : List (Seg ℚ) :=
  [ ⟨.up, ⟨b0.ratioLowA, b0.ratioHighA, h0⟩, ⟨0, 1, Nat.zero_le 1⟩, b0.ratioLowA, b0.ratioHighA, ⟨le_rfl, h0⟩, ⟨h0, le_rfl⟩⟩,
    ⟨.down, ⟨b1.ratioLowA, b1.ratioHighA, h1⟩, ⟨0, 1, Nat.zero_le 1⟩, b1.ratioHighA, b1.ratioLowA, ⟨h1, le_rfl⟩, ⟨le_rfl, h1⟩⟩,
    ⟨.up, ⟨b2.ratioLowA, b2.ratioHighA, h2⟩, ⟨0, 1, Nat.zero_le 1⟩, b2.ratioLowA, b2.ratioHighA, ⟨le_rfl, h2⟩, ⟨h2, le_rfl⟩⟩ ]

/-- 由 3 根同步 K 线按取法 (b) 真实盘中极值构造的 3 段列（上-下-上）。 -/
def mkIndepSegsB (b0 b1 b2 : SyncBar ℚ)
    (h0 : b0.ratioLowB ≤ b0.ratioHighB)
    (h1 : b1.ratioLowB ≤ b1.ratioHighB)
    (h2 : b2.ratioLowB ≤ b2.ratioHighB) : List (Seg ℚ) :=
  [ ⟨.up, ⟨b0.ratioLowB, b0.ratioHighB, h0⟩, ⟨0, 1, Nat.zero_le 1⟩, b0.ratioLowB, b0.ratioHighB, ⟨le_rfl, h0⟩, ⟨h0, le_rfl⟩⟩,
    ⟨.down, ⟨b1.ratioLowB, b1.ratioHighB, h1⟩, ⟨0, 1, Nat.zero_le 1⟩, b1.ratioHighB, b1.ratioLowB, ⟨h1, le_rfl⟩, ⟨le_rfl, h1⟩⟩,
    ⟨.up, ⟨b2.ratioLowB, b2.ratioHighB, h2⟩, ⟨0, 1, Nat.zero_le 1⟩, b2.ratioLowB, b2.ratioHighB, ⟨le_rfl, h2⟩, ⟨h2, le_rfl⟩⟩ ]

/-! ## 四、Q2/P1、Q2/P5、P3、P3b 与原 P4 归属图最短 3 段反例 -/

/-- 3 段不成核正股折线 `[3, 4, 1, 2]`（`[3,4], [1,4], [1,2]` 无公共交集）。 -/
def stockNoSeed3 : List (Seg Nat) := segsOfPricesNat [3, 4, 1, 2]

/-- 3 段成核正股折线 `[2, 4, 1, 3]`（`[2,4], [1,4], [1,3]` 核心 `[2,3]`）。 -/
def stockSeed3 : List (Seg Nat) := segsOfPricesNat [2, 4, 1, 3]

/-- Q2/P5 跨时间比价 3 段反例：`S = [2, 4, 1, 3]` 经纯单调递减时间因子 `a = [8, 5, 4, 3]`
与逐时刻 `C_t(S) = a_t * S^2`（处处 `Ω > 1`）映为比价 `q = [16, 20, 4, 9]`（不成核）。 -/
def crossTimeRatio3 : List (Seg Nat) := segsOfPricesNat [16, 20, 4, 9]

/-- P3 `r > 0` 美式平价 3 段反例：正股 `S = [125, 145, 100, 126]`（核心 `[125, 126]`）。 -/
def parityStock3 : List (Seg Nat) := segsOfPricesNat [125, 145, 100, 126]

/-- P3 `r > 0` 合成正股 `Y = [35, 50, 5, 26]`（`K = 100, D = 9/10`，逐点满足 `S - 100 ≤ Y ≤ S - 90`，
但三段 `[35,50], [5,50], [5,26]` 不成核）。 -/
def paritySynth3 : List (Seg Nat) := segsOfPricesNat [35, 50, 5, 26]

/-- P3b 离开行权区跨时间持有区看跌 3 段反例：正股 `S = [6, 8, 2, 4]`（不成核）。 -/
def holdStock3 : List (Seg Nat) := segsOfPricesNat [6, 8, 2, 4]

/-- P3b 跨时间持有区看跌 `P_t(S) = c_t - S/2`（`c = [10, 9, 8, 5]` 纯时间衰减，逐时刻 `Δ_P = -1/2 < 0`），
价位 `[7, 5, 7, 3]`（三段 `[5,7], [5,7], [3,7]` 成核）。 -/
def holdPut3 : List (Seg Nat) := segsOfPricesNat [7, 5, 7, 3]

/-- 原 P4 到期内在价值 3 段反例：正股 `S = [10, 12, 5, 7]`（不成核），
看涨到期内在价值 `S ↦ max(S - 10, 0)`（在 `Nat` 上为截断减法 `S - 10`）将其映成 0 线重合段列（成核）。 -/
def expiryStock3 : List (Seg Nat) := segsOfPricesNat [10, 12, 5, 7]

def expiryIntrinsic3 : List (Seg Nat) := expiryStock3.map (mapSegTotalNat (fun s => s - 10))

end

public section

/-! ## 五、内核见证定理 -/

/-- 辅助：长度为 2 的段列对任意 `s j` 都不可能形成 3 段中枢窗口。 -/
private theorem window?_none_of_length_two {A : Type _} [LinearOrder A]
    {xs : List (Seg A)} (hlen : xs.length = 2) (s j : Nat) :
    Center.window? xs s j = none := by
  unfold Center.window?
  split
  · rfl
  · have hlen_ext : (xs.extract s j).length ≤ 2 := by
      simp only [List.extract, List.length_take, List.length_drop]
      omega
    cases he : xs.extract s j with
    | nil => rfl
    | cons a t1 =>
      cases t1 with
      | nil => rfl
      | cons b t2 =>
        cases t2 with
        | nil => rfl
        | cons c t3 =>
          rw [he] at hlen_ext
          simp at hlen_ext

/-- 辅助：长度为 2 的段列任意位置均 `CanSeedCenter = false`。 -/
private theorem canSeedCenter_false_of_length_two {A : Type _} [LinearOrder A]
    {xs : List (Seg A)} (hlen : xs.length = 2) (s : Nat) :
    CanSeedCenter xs s = false := by
  unfold CanSeedCenter
  have h1 : xs[s + 2]? = none := List.getElem?_eq_none (by omega)
  cases xs[s]? <;> cases xs[s + 1]? <;> simp [h1]

/-- 辅助：长度为 2 的段列在任意规则参数下 `firstSeedIn` 恒为 `none`。 -/
private theorem firstSeedIn_none_of_length_two {A : Type _} [LinearOrder A]
    {xs : List (Seg A)} (hlen : xs.length = 2) (pos hi : Nat) :
    firstSeedIn xs pos hi = none := by
  unfold firstSeedIn
  split
  · apply List.find?_eq_none.mpr
    intro s _
    simp [canSeedCenter_false_of_length_two hlen s]
  · rfl

/-- 辅助：长度为 2 的段列在默认九段规则下任意 `(k, past, i, j)` 均无合法块评分。 -/
private theorem rank_none_of_length_two {A : Type} [LinearOrder A]
    {xs : List (Seg A)} (hlen : xs.length = 2) (k : Nat) (past : List Nat) (i j : Nat) :
    RRule.{0}.rank k xs past i j = none := by
  cases h : RRule.{0}.rank k xs past i j with
  | none => rfl
  | some sc =>
    exfalso
    have hlaw := carryNine_default_interfaceLaws.{0} k xs []
      (OrderEmb.strict (id : A → A) (fun _ _ h => h)) past i j
    unfold checkStageInterfaceLaws at hlaw
    simp only [h, Option.isSome_some, Bool.not_true, Bool.false_or, Bool.and_eq_true,
      decide_eq_true_eq] at hlaw
    omega

/-- 辅助：长度为 2 的段列在默认九段规则下 `winners` 恒为空。 -/
private theorem winners_nil_of_length_two {A : Type} [LinearOrder A]
    {xs : List (Seg A)} (hlen : xs.length = 2) (k : Nat) (past : List Nat) (i : Nat) :
    winners RRule.{0} k xs past i = [] := by
  have hends : RRule.{0}.ends k xs past i = [] := by
    unfold BlockRule.ends
    have hfm : ∀ l : List Nat,
        l.filterMap (fun j =>
          if i < j then (RRule.{0}.rank k xs past i j).map (fun s => (j, s)) else none) = [] := by
      intro l
      induction l with
      | nil => rfl
      | cons a tl ih =>
        simp [rank_none_of_length_two hlen k past i a, ih]
    exact hfm _
  unfold winners
  rw [hends]
  rfl

/-- 辅助：长度为 2 的段列在默认规则下 `walkRow` 恒为空。 -/
private theorem walkRow_nil_of_length_two {A : Type} [LinearOrder A]
    {xs : List (Seg A)} (hlen : xs.length = 2) (k : Nat) (past : List Nat) (i : Nat) :
    walkRow RRule.{0} k xs past i = [] := by
  unfold walkRow
  rw [winners_nil_of_length_two hlen k past i]

/-- 辅助：长度为 2 的段列 `confirmedWalk` 恒为空。 -/
private theorem confirmedWalk_nil_of_length_two {A : Type} [LinearOrder A]
    {xs : List (Seg A)} (hlen : xs.length = 2) (k : Nat) (past : List Nat) (i : Nat) :
    confirmedWalk RRule.{0} k xs past i = [] := by
  unfold confirmedWalk
  rw [winners_nil_of_length_two hlen k past i]

/-- 辅助：长度为 2 的段列 `confirmedRow` 恒为空。 -/
private theorem confirmedRow_nil_of_length_two {A : Type} [LinearOrder A]
    {xs : List (Seg A)} (hlen : xs.length = 2) (k : Nat) :
    confirmedRow RRule.{0} k xs = [] :=
  confirmedWalk_nil_of_length_two hlen k [] 0

/-- 辅助：长度为 2 的段列 `greedyCenters` 恒为空。 -/
private theorem greedyCenters_nil_of_length_two {A : Type _} [LinearOrder A]
    {xs : List (Seg A)} (hlen : xs.length = 2) (pol : CenterPolicy) (pos hi : Nat) :
    greedyCenters pol xs pos hi = [] := by
  rw [greedyCenters.eq_def]
  have hfs := firstSeedIn_none_of_length_two hlen pos hi
  split
  · rfl
  · rename_i s hs
    rw [hfs] at hs
    cases hs

/-- 辅助：长度为 2 的任意段列在 `origin ≤ 2` 时 `decompAtDepth0?` 必返回无中枢的深度 0 分解。 -/
private theorem decompAtDepth0?_of_length_two {A : Type} [LinearOrder A]
    (pol : CenterPolicy) {xs : List (Seg A)} (hlen : xs.length = 2)
    (origin : Nat) (ho : origin ≤ 2) :
    ∃ d : Decomposition A,
      decompAtDepth0? pol RRule.{0} origin xs = some d ∧
      d.depth = 0 ∧ d.origin = origin ∧ d.steps.length = 2 ∧ d.ledger.centers = [] := by
  have hrow : walkRow RRule.{0} 0 xs [] 0 = [] := walkRow_nil_of_length_two hlen 0 [] 0
  have horg : origin ≤ xs.length := by omega
  have hval : ([0] : List Nat) ≠ [] ∧ ([0] : List Nat).IsChain (· < ·) ∧ (∀ j ∈ ([0] : List Nat), j ≤ xs.length) := by
    refine ⟨by simp, by simp, ?_⟩
    intro j hj; simp at hj; omega
  have hleg : ∀ p ∈ (([0] : List Nat).zip ([0] : List Nat).tail).zipIdx,
      (RRule.{0}.rank 0 xs (([0] : List Nat).take p.2).reverse p.1.1 p.1.2).isSome = true := by
    intro p hp; simp at hp
  unfold decompAtDepth0?
  rw [hrow]
  unfold certifyStage
  dsimp only
  split_ifs
  refine ⟨_, rfl, rfl, rfl, hlen, ?_⟩
  show (mkFinishedList pol xs ([] : List (Nat × Nat)) _).flatMap Finished.centers ++
      greedyCenters pol xs 0 xs.length = []
  rw [greedyCenters_nil_of_length_two hlen]
  rfl

/-- 辅助：当两个分解都没有任何中枢（`recent = none`）且深度、起点与步表长度相同时，
全部阶段与信号谓词在所有切点与方向上均一致。 -/
private theorem signals_eq_of_no_centers {A B : Type _} [LinearOrder A] [LinearOrder B]
    (d1 : Decomposition A) (d2 : Decomposition B)
    (hdepth : d1.depth = d2.depth)
    (horig : d1.origin = d2.origin) (hlen : d1.steps.length = d2.steps.length)
    (hrec1 : ∀ cut, d1.recent d1.origin cut = none)
    (hrec2 : ∀ cut, d2.recent d2.origin cut = none) :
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
      isConfirmedOscillationSell d1 cut = isConfirmedOscillationSell d2 cut := by
  intro cut side
  have hph : phaseAt d1 cut = phaseAt d2 cut := by
    unfold phaseAt
    rw [hrec1 cut, hrec2 cut, horig, hlen]
  have htg_false : ∀ s, thirdGeometry d1 s cut = false ∧ thirdGeometry d2 s cut = false := by
    intro s
    unfold thirdGeometry
    rw [hrec1 cut, hrec2 cut]
    simp
  have htp_false : ∀ s, thirdPoint d1 s cut = false ∧ thirdPoint d2 s cut = false := by
    intro s
    unfold thirdPoint
    rw [(htg_false s).1, (htg_false s).2]
    simp
  have hop_false : ∀ s, oscillationPoint d1 s cut = false ∧ oscillationPoint d2 s cut = false := by
    intro s
    unfold oscillationPoint
    rw [hrec1 cut, hrec2 cut]
    simp
  have htg : thirdGeometry d1 side cut = thirdGeometry d2 side cut := by
    rw [(htg_false side).1, (htg_false side).2]
  have htp : thirdPoint d1 side cut = thirdPoint d2 side cut := by
    rw [(htp_false side).1, (htp_false side).2]
  have hop : oscillationPoint d1 side cut = oscillationPoint d2 side cut := by
    rw [(hop_false side).1, (hop_false side).2]
  refine ⟨hph, htg, htp, ?_, ?_, ?_, ?_, hop, ?_, ?_, ?_, ?_⟩
  · unfold isThirdBuy; rw [hdepth, (htp_false .up).1, (htp_false .up).2]
  · unfold isThirdSell; rw [hdepth, (htp_false .down).1, (htp_false .down).2]
  · unfold isPseudoThirdBuy; rw [hdepth, (htp_false .up).1, (htp_false .up).2]
  · unfold isPseudoThirdSell; rw [hdepth, (htp_false .down).1, (htp_false .down).2]
  · unfold isOscillationBuy; rw [(hop_false .up).1, (hop_false .up).2]
  · unfold isOscillationSell; rw [(hop_false .down).1, (hop_false .down).2]
  · unfold isConfirmedOscillationBuy isOscillationBuy; rw [(hop_false .up).1, (hop_false .up).2]; simp
  · unfold isConfirmedOscillationSell isOscillationSell; rw [(hop_false .down).1, (hop_false .down).2]; simp

/-- 2 段最短反例 `iso2A = [0, 2, 1]` 与 `iso2B = [1, 2, 0]` 满足完整的单层 `StructIso RRule`。 -/
theorem iso2A_iso2B_structIso : StructIso RRule.{0} iso2A iso2B := by
  have hlenA : iso2A.length = 2 := by decide +kernel
  have hlenB : iso2B.length = 2 := by decide +kernel
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rcases i with _ | _ | k
    · decide +kernel
    · decide +kernel
    · simp [iso2A, iso2B, segsOfPricesNat, mkSegNat]
  · intro k past i
    rw [walkRow_nil_of_length_two hlenA, walkRow_nil_of_length_two hlenB]
  · intro k
    rw [confirmedRow_nil_of_length_two hlenA, confirmedRow_nil_of_length_two hlenB]
  · intro s j
    rw [window?_none_of_length_two hlenA, window?_none_of_length_two hlenB]
  · intro pol pos hi
    rw [greedyCenters_nil_of_length_two hlenA, greedyCenters_nil_of_length_two hlenB]
  · intro pol origin
    by_cases ho : origin ≤ 2
    · obtain ⟨d1, h1, hd1, ho1, hl1, hc1⟩ := decompAtDepth0?_of_length_two pol hlenA origin ho
      obtain ⟨d2, h2, hd2, ho2, hl2, hc2⟩ := decompAtDepth0?_of_length_two pol hlenB origin ho
      rw [h1, h2]
      refine signals_eq_of_no_centers d1 d2 (by omega) (by omega) (by omega) ?_ ?_
      · intro cut; unfold Decomposition.recent; rw [hc1]; rfl
      · intro cut; unfold Decomposition.recent; rw [hc2]; rfl
    · have h1 : decompAtDepth0? pol RRule.{0} origin iso2A = none := by
        unfold decompAtDepth0? certifyStage
        have : ¬ origin ≤ iso2A.length := by omega
        simp [this]
      have h2 : decompAtDepth0? pol RRule.{0} origin iso2B = none := by
        unfold decompAtDepth0? certifyStage
        have : ¬ origin ≤ iso2B.length := by omega
        simp [this]
      rw [h1, h2]
      trivial

/-- `iso2A` 与 `iso2B` 在整座规范级别塔切点表上也完全一致，满足 `TowerStructIso`。 -/
theorem iso2A_iso2B_towerStructIso (dir : CoarseDirPolicy) :
    TowerStructIso RRule.{0} dir iso2AAlt iso2BAlt := by
  refine ⟨iso2A_iso2B_structIso, ?_⟩
  cases dir
  decide +kernel

/-- 但 `iso2A = [0, 2, 1]` 与 `iso2B = [1, 2, 0]` 序型不同（首尾端点次序 `0 < 1` 与 `1 > 0` 相反）。 -/
theorem iso2A_iso2B_not_sameSegOrderType : ¬ SameSegOrderType iso2A iso2B := by
  intro h
  have hord := h.2.2 0 1 (iso2A[0]'(by decide +kernel)) (iso2A[1]'(by decide +kernel))
    (iso2B[0]'(by decide +kernel)) (iso2B[1]'(by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0 3
  have h1 : segEnd (iso2A[0]'(by decide +kernel)) 0 ≤ segEnd (iso2A[1]'(by decide +kernel)) 3 := by
    decide +kernel
  have h2 : ¬ (segEnd (iso2B[0]'(by decide +kernel)) 0 ≤ segEnd (iso2B[1]'(by decide +kernel)) 3) := by
    decide +kernel
  exact h2 (hord.mp h1)

/-- 3 段有中枢核心的异序型同构见证：`iso3A` 与 `iso3B` 在深度 0 上切点、中枢与全部信号一致，但序型不同。 -/
theorem iso3A_iso3B_nontrivial_witness :
    CanSeedCenter iso3A 0 = true ∧
    CanSeedCenter iso3B 0 = true ∧
    walkRow RRule.{0} 0 iso3A [] 0 = walkRow RRule.{0} 0 iso3B [] 0 ∧
    (greedyCenters .maxExt iso3A 0 3).map (fun z => (z.start, z.stop)) =
      (greedyCenters .maxExt iso3B 0 3).map (fun z => (z.start, z.stop)) ∧
    ¬ SameSegOrderType iso3A iso3B := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro h
  have hord := h.2.2 2 0 (iso3A[2]'(by decide +kernel)) (iso3A[0]'(by decide +kernel))
    (iso3B[2]'(by decide +kernel)) (iso3B[0]'(by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 1 1
  have h1 : segEnd (iso3A[2]'(by decide +kernel)) 1 ≤ segEnd (iso3A[0]'(by decide +kernel)) 1 := by
    decide +kernel
  have h2 : ¬ (segEnd (iso3B[2]'(by decide +kernel)) 1 ≤ segEnd (iso3B[0]'(by decide +kernel)) 1) := by
    decide +kernel
  exact h2 (hord.mp h1)

/-- 4 段有切点的异序型同构见证：`iso4A = [0, 1, 0, 3, 2]` 与 `iso4B = [0, 2, 1, 4, 3]`
均在 `cut = 3` 切出首块且中枢起止相同，但序型不同。 -/
theorem iso4A_iso4B_cut_witness :
    walkRow RRule.{0} 0 iso4A [] 0 = [3] ∧
    walkRow RRule.{0} 0 iso4B [] 0 = [3] ∧
    (greedyCenters .maxExt iso4A 0 3).map (fun z => (z.start, z.stop)) = [(0, 3)] ∧
    (greedyCenters .maxExt iso4B 0 3).map (fun z => (z.start, z.stop)) = [(0, 3)] ∧
    ¬ SameSegOrderType iso4A iso4B := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro h
  have hord := h.2.2 1 0 (iso4A[1]'(by decide +kernel)) (iso4A[0]'(by decide +kernel))
    (iso4B[1]'(by decide +kernel)) (iso4B[0]'(by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0 0
  have h1 : segEnd (iso4A[1]'(by decide +kernel)) 0 ≤ segEnd (iso4A[0]'(by decide +kernel)) 0 := by
    decide +kernel
  have h2 : ¬ (segEnd (iso4B[1]'(by decide +kernel)) 0 ≤ segEnd (iso4B[0]'(by decide +kernel)) 0) := by
    decide +kernel
  exact h2 (hord.mp h1)

/-- 5 段带三买的异序型同构见证：`iso5A = [1, 0, 1, 0, 3, 2]` 与 `iso5B = [1, 0, 2, 0, 3, 2]`
均在 `cut = 4` 切出首块、`0..4` 形成唯一最大延伸中枢且在 `cut = 5` 构成标准三买几何，但序型不同。 -/
theorem iso5A_iso5B_thirdBuy_witness :
    walkRow RRule.{0} 0 iso5A [] 0 = [4] ∧
    walkRow RRule.{0} 0 iso5B [] 0 = [4] ∧
    (greedyCenters .maxExt iso5A 0 4).map (fun z => (z.start, z.stop)) = [(0, 4)] ∧
    (greedyCenters .maxExt iso5B 0 4).map (fun z => (z.start, z.stop)) = [(0, 4)] ∧
    (match Center.window? iso5A 0 4, Center.window? iso5B 0 4 with
      | some z1, some z2 => z1.thirdAt .up iso5A 3 && z2.thirdAt .up iso5B 3
      | _, _ => false) = true ∧
    ¬ SameSegOrderType iso5A iso5B := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro h
  have hord := h.2.2 1 0 (iso5A[1]'(by decide +kernel)) (iso5A[0]'(by decide +kernel))
    (iso5B[1]'(by decide +kernel)) (iso5B[0]'(by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 1 1
  have h1 : segEnd (iso5A[1]'(by decide +kernel)) 1 ≤ segEnd (iso5A[0]'(by decide +kernel)) 1 := by
    decide +kernel
  have h2 : ¬ (segEnd (iso5B[1]'(by decide +kernel)) 1 ≤ segEnd (iso5B[0]'(by decide +kernel)) 1) := by
    decide +kernel
  exact h2 (hord.mp h1)

/-- Q1 看跌/正股最短 2-tick 反例核验：取法 (a) 高低倒挂且与取法 (b) 真实高低均不相等。 -/
theorem q1PutBar_kernel :
    q1PutBar.ratioHighA < q1PutBar.ratioLowA ∧
    q1PutBar.ratioHighA ≠ q1PutBar.ratioHighB ∧
    q1PutBar.ratioLowA ≠ q1PutBar.ratioLowB := by
  unfold q1PutBar SyncBar.ratioHighA SyncBar.ratioLowA SyncBar.ratioHighB SyncBar.ratioLowB
    SyncBar.highA SyncBar.lowA SyncBar.highB SyncBar.lowB listMax listMin
  simp only [List.map, List.foldl]
  norm_num

/-- Q1 一般两独立标的 3 根同步 K 线的具体比价端值。 -/
theorem q1Indep_values :
    q1IndepBar0.ratioLowA = 3 ∧ q1IndepBar0.ratioHighA = 4 ∧
    q1IndepBar1.ratioLowA = 1 ∧ q1IndepBar1.ratioHighA = 2 ∧
    q1IndepBar2.ratioLowA = 3 ∧ q1IndepBar2.ratioHighA = 4 ∧
    q1IndepBar0.ratioLowB = 3 ∧ q1IndepBar0.ratioHighB = 4 ∧
    q1IndepBar1.ratioLowB = (1 : ℚ) / 2 ∧ q1IndepBar1.ratioHighB = 4 ∧
    q1IndepBar2.ratioLowB = 3 ∧ q1IndepBar2.ratioHighB = 4 := by
  unfold q1IndepBar0 q1IndepBar1 q1IndepBar2
    SyncBar.ratioLowA SyncBar.ratioHighA SyncBar.ratioLowB SyncBar.ratioHighB
    SyncBar.lowA SyncBar.highA SyncBar.lowB SyncBar.highB listMin listMax
  simp only [List.map, List.foldl]
  norm_num

/-- Q1 一般两独立标的 3 根同步 K 线反例核验：取法 (a) 全部合法但三段不成核，取法 (b) 三段成核。 -/
theorem q1Indep_kernel :
    ∃ (h0 : q1IndepBar0.ratioLowA ≤ q1IndepBar0.ratioHighA)
      (h1 : q1IndepBar1.ratioLowA ≤ q1IndepBar1.ratioHighA)
      (h2 : q1IndepBar2.ratioLowA ≤ q1IndepBar2.ratioHighA)
      (hb0 : q1IndepBar0.ratioLowB ≤ q1IndepBar0.ratioHighB)
      (hb1 : q1IndepBar1.ratioLowB ≤ q1IndepBar1.ratioHighB)
      (hb2 : q1IndepBar2.ratioLowB ≤ q1IndepBar2.ratioHighB),
      CanSeedCenter (mkIndepSegsA q1IndepBar0 q1IndepBar1 q1IndepBar2 h0 h1 h2) 0 = false ∧
      CanSeedCenter (mkIndepSegsB q1IndepBar0 q1IndepBar1 q1IndepBar2 hb0 hb1 hb2) 0 = true := by
  obtain ⟨v0l, v0h, v1l, v1h, v2l, v2h, b0l, b0h, b1l, b1h, b2l, b2h⟩ := q1Indep_values
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩
  · unfold CanSeedCenter mkIndepSegsA seedBounds
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, v0l, v0h, v1l, v1h, v2l, v2h]
    norm_num
  · unfold CanSeedCenter mkIndepSegsB seedBounds
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, b0l, b0h, b1l, b1h, b2l, b2h]
    norm_num

/-- 3 段成核分离内核见证汇总（支撑 Q2/P1、Q2/P5、P3、P3b 与原 P4 归属图否证）。 -/
theorem threeSeg_separation_kernels :
    (Center.window? stockNoSeed3 0 3).isSome = false ∧
    (Center.window? stockSeed3 0 3).isSome = true ∧
    (Center.window? crossTimeRatio3 0 3).isSome = false ∧
    (Center.window? parityStock3 0 3).isSome = true ∧
    (Center.window? paritySynth3 0 3).isSome = false ∧
    (Center.window? holdStock3 0 3).isSome = false ∧
    (Center.window? holdPut3 0 3).isSome = true ∧
    (Center.window? expiryStock3 0 3).isSome = false ∧
    (Center.window? expiryIntrinsic3 0 3).isSome = true := by
  decide +kernel

end

end ChanLab.Option.Ratio
