module

public import ChanLab.Proved.Signal.StructIsoWitnesses
public import ChanLab.Proved.Option.RatioMonotone
public import ChanLab.Proved.Option.RatioHomogeneityParity
import Chan.Proofs.InterfaceLaws

/-! # 比价、平价与行权区反例

正股与比价的自然数折线均用 `Tower.segsOfPricesNat`；到期截断用 `mapSegTotalNat` 保留原段及其来源。
-/

-- Lean 按需生成方程和消去原理。这里先解析签名，下面的 export 才能把旧名直接指向同一条声明。
namespace ChanLab.Tower
variable (_ : type_of% @mkSegNat.eq_1) (_ : type_of% @mkSegNat.eq_def) (_ : type_of% @mkSegNat.eq_unfold)
variable (_ : type_of% @mkSegNat.fun_cases)
variable (_ : type_of% @segsOfPricesNat.eq_1) (_ : type_of% @segsOfPricesNat.eq_2)
variable (_ : type_of% @segsOfPricesNat.eq_3) (_ : type_of% @segsOfPricesNat.eq_def)
variable (_ : type_of% @segsOfPricesNat.eq_unfold) (_ : type_of% @segsOfPricesNat.induct)
variable (_ : type_of% @segsOfPricesNat.fun_cases) (_ : type_of% @segsOfPricesNat.induct_unfolding)
variable (_ : type_of% @mapSegTotalNat.eq_1) (_ : type_of% @mapSegTotalNat.eq_def)
variable (_ : type_of% @mapSegTotalNat.eq_unfold) (_ : type_of% @mapSegTotalNat.fun_cases)
end ChanLab.Tower

namespace ChanLab.Signal
variable (_ : type_of% @iso2A.eq_1) (_ : type_of% @iso2A.eq_def) (_ : type_of% @iso2A.eq_unfold)
variable (_ : type_of% @iso2A.fun_cases)
variable (_ : type_of% @iso2B.eq_1) (_ : type_of% @iso2B.eq_def) (_ : type_of% @iso2B.eq_unfold)
variable (_ : type_of% @iso2B.fun_cases)
variable (_ : type_of% @iso2AAlt.eq_1) (_ : type_of% @iso2AAlt.eq_def) (_ : type_of% @iso2AAlt.eq_unfold)
variable (_ : type_of% @iso2AAlt.fun_cases)
variable (_ : type_of% @iso2BAlt.eq_1) (_ : type_of% @iso2BAlt.eq_def) (_ : type_of% @iso2BAlt.eq_unfold)
variable (_ : type_of% @iso2BAlt.fun_cases)
variable (_ : type_of% @iso3A.eq_1) (_ : type_of% @iso3A.eq_def) (_ : type_of% @iso3A.eq_unfold)
variable (_ : type_of% @iso3A.fun_cases)
variable (_ : type_of% @iso3B.eq_1) (_ : type_of% @iso3B.eq_def) (_ : type_of% @iso3B.eq_unfold)
variable (_ : type_of% @iso3B.fun_cases)
variable (_ : type_of% @iso4A.eq_1) (_ : type_of% @iso4A.eq_def) (_ : type_of% @iso4A.eq_unfold)
variable (_ : type_of% @iso4A.fun_cases)
variable (_ : type_of% @iso4B.eq_1) (_ : type_of% @iso4B.eq_def) (_ : type_of% @iso4B.eq_unfold)
variable (_ : type_of% @iso4B.fun_cases)
variable (_ : type_of% @iso5A.eq_1) (_ : type_of% @iso5A.eq_def) (_ : type_of% @iso5A.eq_unfold)
variable (_ : type_of% @iso5A.fun_cases)
variable (_ : type_of% @iso5B.eq_1) (_ : type_of% @iso5B.eq_def) (_ : type_of% @iso5B.eq_unfold)
variable (_ : type_of% @iso5B.fun_cases)
end ChanLab.Signal

namespace ChanLab.Option.Ratio

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order Chan.Defs.Path Chan.Defs.Signal
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws
open ChanLab.Tower ChanLab.Signal

@[expose] public section

export ChanLab.Tower (mkSegNat segsOfPricesNat mapSegTotalNat)

export ChanLab.Signal (iso2A iso2B iso2AAlt iso2BAlt iso3A iso3B iso4A iso4B iso5A iso5B iso2A_iso2B_structIso
  iso2A_iso2B_towerStructIso iso2A_iso2B_not_sameSegOrderType iso3A_iso3B_nontrivial_witness
  iso4A_iso4B_cut_witness iso5A_iso5B_thirdBuy_witness)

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

export ChanLab.Tower (mkSegNat.eq_1 mkSegNat.eq_def mkSegNat.eq_unfold mkSegNat.fun_cases)
export ChanLab.Tower (segsOfPricesNat.eq_1 segsOfPricesNat.eq_2 segsOfPricesNat.eq_3 segsOfPricesNat.eq_def
  segsOfPricesNat.eq_unfold segsOfPricesNat.induct segsOfPricesNat.fun_cases
  segsOfPricesNat.induct_unfolding)
export ChanLab.Tower (mapSegTotalNat.eq_1 mapSegTotalNat.eq_def mapSegTotalNat.eq_unfold
  mapSegTotalNat.fun_cases)
export ChanLab.Signal (iso2A.eq_1 iso2A.eq_def iso2A.eq_unfold iso2A.fun_cases)
export ChanLab.Signal (iso2B.eq_1 iso2B.eq_def iso2B.eq_unfold iso2B.fun_cases)
export ChanLab.Signal (iso2AAlt.eq_1 iso2AAlt.eq_def iso2AAlt.eq_unfold iso2AAlt.fun_cases)
export ChanLab.Signal (iso2BAlt.eq_1 iso2BAlt.eq_def iso2BAlt.eq_unfold iso2BAlt.fun_cases)
export ChanLab.Signal (iso3A.eq_1 iso3A.eq_def iso3A.eq_unfold iso3A.fun_cases)
export ChanLab.Signal (iso3B.eq_1 iso3B.eq_def iso3B.eq_unfold iso3B.fun_cases)
export ChanLab.Signal (iso4A.eq_1 iso4A.eq_def iso4A.eq_unfold iso4A.fun_cases)
export ChanLab.Signal (iso4B.eq_1 iso4B.eq_def iso4B.eq_unfold iso4B.fun_cases)
export ChanLab.Signal (iso5A.eq_1 iso5A.eq_def iso5A.eq_unfold iso5A.fun_cases)
export ChanLab.Signal (iso5B.eq_1 iso5B.eq_def iso5B.eq_unfold iso5B.fun_cases)

end

end ChanLab.Option.Ratio
