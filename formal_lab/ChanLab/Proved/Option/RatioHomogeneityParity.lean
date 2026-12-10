module

public import ChanLab.Proved.Option.RatioStructIso
public import ChanLab.Proved.Option.RatioMonotone
public import ChanLab.Proved.Tower.StructuralStopLoss
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# 齐次性与价值度（P2）、美式平价合成正股（P3）与美式看跌行权区精确对偶（P3b）（#2634 猜想第三批癸）

本模块以模型无关前提证明三组不变量与充分条件：

1. **P2（齐次性与价值度）**：
   - 一次齐次 `C(λS, λK) = λ·C(S, K)` 时，`C/K = C(m, 1)`、`C/S = C(m, 1)/m` 仅依赖价值度 `m = S/K`；
   - 正股 `S`、价值度 `m = S/K`（`K > 0`）、对数价格 `ln S`（`S > 0`）互为严格保序嵌入 `OrderEmb`，
     因而在单层与整塔上两两满足 `StructIso` / `TowerStructIso`；
   - 「`K ≤ GG`」精确等价于无量纲价值度条件「`1 ≤ GG / K`」，在任意正缩放 `(S, K) ↦ (λS, λK)` 下保持不变，
     说明结构给出的行权价选择与价格尺度无关。
2. **P3（合成正股与无股息美式平价不等式）**：
   - 仅用模型无关平价不等式 `S - K ≤ C - P ≤ S - K·D`（基差 `δ = S - (C - P) ∈ [K·D, K]`）；
   - 给出两条充分条件（全局带宽 `K·(1 - D_min)` 版与逐对贴现差加带内位置差版），保证合成正股与正股 `SameSegOrderType` 进而 `StructIso`；
   - `r = 0`（`D = 1`，带宽为 0）时平价夹逼为精确平移 `C - P = S - K`，无需任何价差条件、跨时间跨 `σ` 恒 `StructIso` 与 `TowerStructIso`。
3. **P3b（美式看跌提前行权区精确对偶）**：
   - 提前行权区内 `P = K - S` 是严格单调减仿射映射，全程处于行权区时跨时间跨 `σ` 恒与正股 `StructDualIso`（买点对卖点），
     且逐段幅度等距 `|P₂ - P₁| = |S₂ - S₁|`；
   - 离开行权区进入持有区后，同一 `(τ, σ)` 下只要 `Δ_P < 0`（严格单调减）仍保持 `StructDualIso`。
-/

namespace ChanLab.Option.Ratio

open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Center
open Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.InterfaceLaws
open ChanLab.Tower ChanLab.Signal

universe u

@[expose] public section

/-! ## 一、P2：一次齐次性、价值度、对数价格与尺度无关性 -/

/-- 固定正行权价 `K > 0` 的价值度嵌入 `S ↦ S / K`。 -/
def moneynessEmb {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (K : F) (hK : 0 < K) : OrderEmb F F :=
  OrderEmb.strict (fun s => s / K) (fun _ _ hlt => div_lt_div_of_pos_right hlt hK)

/-- 固定正行权价 `K > 0` 的正半轴价值度嵌入 `Pos F → F`。 -/
def posMoneynessEmb {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (K : F) (hK : 0 < K) : OrderEmb (Pos F) F :=
  OrderEmb.strict (fun s => s.val / K) (fun _ _ hlt => div_lt_div_of_pos_right hlt hK)

/-- 固定正缩放因子 `λ > 0` 的价格尺度嵌入 `S ↦ λ * S`。 -/
def scaleEmb {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (lam : F) (hlam : 0 < lam) : OrderEmb F F :=
  OrderEmb.strict (fun s => lam * s) (fun _ _ hlt => mul_lt_mul_of_pos_left hlt hlam)

/-- 正实数上的对数价格嵌入 `S ↦ Real.log S`（`Pos ℝ → ℝ`）。 -/
noncomputable def logEmb : OrderEmb (Pos ℝ) ℝ :=
  OrderEmb.strict (fun s => Real.log s.val) (fun a b hlt =>
    Real.strictMonoOn_log (Set.mem_Ioi.mpr a.property) (Set.mem_Ioi.mpr b.property) hlt)

/-- 单段四个端点的贴现因子与合成正股记录（用于 P3）。 -/
structure ParitySegData (F : Type u) where
  disc : Fin 4 → F

/-- 美式看跌提前行权区仿射映射 `S ↦ K - S`（用于 P3b）。 -/
def exercisePutMap {F : Type u} [AddCommGroup F] (K : F) (s : F) : F :=
  K - s

end

public section

section P2Homogeneity

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- **P2 齐次约简一（`C / K` 仅依赖价值度 `m = S / K`）**：
若定价函数满足正一次齐次 `C(λS, λK) = λ·C(S, K)`，则对任意 `K > 0` 有 `C(S, K) / K = C(S / K, 1)`。 -/
theorem homog_call_div_strike_eq (C : F → F → F)
    (hHom : ∀ lam S K, 0 < lam → C (lam * S) (lam * K) = lam * C S K)
    {S K : F} (hK : 0 < K) :
    C S K / K = C (S / K) 1 := by
  have hKinv : 0 < K⁻¹ := inv_pos.mpr hK
  have h := hHom K⁻¹ S K hKinv
  rw [inv_mul_cancel₀ (ne_of_gt hK)] at h
  rw [← inv_mul_eq_div, ← inv_mul_eq_div, h]

/-- **P2 齐次约简二（`C / S` 仅依赖价值度 `m = S / K`）**：
在正一次齐次下，对任意 `S > 0, K > 0` 有 `C(S, K) / S = C(S / K, 1) / (S / K)`。 -/
theorem homog_call_div_spot_eq (C : F → F → F)
    (hHom : ∀ lam S K, 0 < lam → C (lam * S) (lam * K) = lam * C S K)
    {S K : F} (hS : 0 < S) (hK : 0 < K) :
    C S K / S = C (S / K) 1 / (S / K) := by
  have h1 := homog_call_div_strike_eq C hHom (S := S) hK
  rw [← h1]
  have hs0 : S ≠ 0 := ne_of_gt hS
  have hk0 : K ≠ 0 := ne_of_gt hK
  field_simp [hs0, hk0]

omit [IsStrictOrderedRing F] in
/-- **P2 尺度不变性**：同时按 `λ > 0` 缩放 `(S, K) ↦ (λS, λK)`，价值度 `m`、`C/K` 与 `C/S` 均保持不变。 -/
theorem homog_scale_invariance (C : F → F → F)
    (hHom : ∀ lam S K, 0 < lam → C (lam * S) (lam * K) = lam * C S K)
    {lam S K : F} (hlam : 0 < lam) (hS : 0 < S) (hK : 0 < K) :
    (lam * S) / (lam * K) = S / K ∧
    C (lam * S) (lam * K) / (lam * K) = C S K / K ∧
    C (lam * S) (lam * K) / (lam * S) = C S K / S := by
  have hlm : lam ≠ 0 := ne_of_gt hlam
  have hs0 : S ≠ 0 := ne_of_gt hS
  have hk0 : K ≠ 0 := ne_of_gt hK
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hlm, hk0]
  · rw [hHom lam S K hlam]; field_simp [hlm, hk0]
  · rw [hHom lam S K hlam]; field_simp [hlm, hs0]

/-- **P2 价值度结构同构定理**：固定 `K > 0` 时，正股段列与价值度段列 `m = S / K`
在单层与整塔上完全结构同构。 -/
theorem moneyness_structIso {r : BlockRule.{u}} (hlaws : InterfaceLaws r)
    (K : F) (hK : 0 < K) (xs : List (Seg F)) :
    StructIso r xs (xs.map (Seg.mapEmb (moneynessEmb K hK))) :=
  structIso_of_mapEmb hlaws (moneynessEmb K hK) xs

/-- **P2 价值度整塔结构同构推论（默认九段规则）**。 -/
theorem moneyness_towerStructIso_carry_default (dir : CoarseDirPolicy)
    (K : F) (hK : 0 < K) (base : AltSeq F) :
    TowerStructIso RRule dir base (base.mapEmb (moneynessEmb K hK)) :=
  towerStructIso_of_mapEmb carryNine_default_interfaceLaws dir (moneynessEmb K hK) base

/-- **P2 「`K ≤ GG` 改写为价值度条件 `1 ≤ GG / K`」及其尺度无关性**：
对任意正行权价 `K > 0`、正缩放因子 `λ > 0` 与任意中枢 `z : Center F`：
1. `K ≤ z.zZone.hull.hi ↔ 1 ≤ z.zZone.hull.hi / K`（且严格版 `K < GG ↔ 1 < GG / K`）；
2. 价值度映射后中枢上沿恰为 `GG / K`；
3. 价格按 `λ` 缩放后，中枢上沿恰为 `λ * GG`，因而 `K ≤ GG ↔ λ * K ≤ GG' ↔ 1 ≤ GG' / (λ * K)`，
   结构给出的行权价选择完全与价格尺度无关。 -/
theorem strike_le_GG_iff_moneyness_ge_one (z : Center F) {K : F} (hK : 0 < K) :
    (K ≤ z.zZone.hull.hi ↔ (1 : F) ≤ z.zZone.hull.hi / K) ∧
    (K < z.zZone.hull.hi ↔ (1 : F) < z.zZone.hull.hi / K) ∧
    (centerMapEmb (moneynessEmb K hK) z).zZone.hull.hi = z.zZone.hull.hi / K := by
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ hK, one_mul]
  · rw [lt_div_iff₀ hK, one_mul]
  · rw [zZone_mapEmb]
    rfl

/-- **P2 行权价选择尺度无关主定理（含切点与首中枢位置不变）**：
将整条段列按正因子 `λ > 0` 缩放，行权价同步按 `λ` 缩放：
1. 规则 `R` 的切点行 `walkRow`、首成核位置 `firstSeedFrom` 与中枢窗口位置全部保持不变；
2. 缩放后中枢 `z'` 的 `GG'` 等于 `λ * GG`，价值度比值 `GG' / (λK) = GG / K` 恒等；
3. 行权价条件 `K ≤ GG` 与缩放后条件 `λK ≤ GG'` 及价值度条件 `1 ≤ GG_m` 三者完全等价；
4. 若进一步结合结构止损位 `GG < s.range.lo`（第二批甲 `structural_stop_up_head`），
   在 `K ≤ GG` 下凡守住结构保护价位的后续段自动保持严格实值 `1 < s.range.lo / K`。 -/
theorem strike_le_GG_scale_invariant (xs : List (Seg F)) {seed j : Nat} {z : Center F}
    (hw : Center.window? xs seed j = some z)
    {K lam : F} (hK : 0 < K) (hlam : 0 < lam) :
    let xsScaled := xs.map (Seg.mapEmb (scaleEmb lam hlam))
    let zScaled := centerMapEmb (scaleEmb lam hlam) z
    let zMon := centerMapEmb (moneynessEmb K hK) z
    Center.window? xsScaled seed j = some zScaled ∧
    (∀ k past i, walkRow RRule k xsScaled past i = walkRow RRule k xs past i) ∧
    zScaled.zZone.hull.hi = lam * z.zZone.hull.hi ∧
    zScaled.zZone.hull.hi / (lam * K) = z.zZone.hull.hi / K ∧
    (K ≤ z.zZone.hull.hi ↔ lam * K ≤ zScaled.zZone.hull.hi) ∧
    (K ≤ z.zZone.hull.hi ↔ (1 : F) ≤ zMon.zZone.hull.hi) ∧
    (K ≤ z.zZone.hull.hi → ∀ s : Seg F, z.zZone.hull.hi < s.range.lo →
      (1 : F) < (Seg.mapEmb (moneynessEmb K hK) s).range.lo) := by
  intro xsScaled zScaled zMon
  have hgg_sc : zScaled.zZone.hull.hi = lam * z.zZone.hull.hi := by
    change (centerMapEmb (scaleEmb lam hlam) z).zZone.hull.hi = lam * z.zZone.hull.hi
    rw [zZone_mapEmb]; rfl
  have hgg_mon : zMon.zZone.hull.hi = z.zZone.hull.hi / K := by
    change (centerMapEmb (moneynessEmb K hK) z).zZone.hull.hi = z.zZone.hull.hi / K
    rw [zZone_mapEmb]; rfl
  refine ⟨?_, ?_, hgg_sc, ?_, ?_, ?_, ?_⟩
  · change Center.window? (xs.map (Seg.mapEmb (scaleEmb lam hlam))) seed j = some zScaled
    rw [window?_mapEmb, hw]; rfl
  · intro k past i
    exact walkRow_carry_default_mapEmb k (scaleEmb lam hlam) xs past i
  · rw [hgg_sc]
    have hlm : lam ≠ 0 := ne_of_gt hlam
    have hk0 : K ≠ 0 := ne_of_gt hK
    field_simp [hlm, hk0]
  · rw [hgg_sc]
    exact (mul_le_mul_iff_right₀ hlam).symm
  · rw [hgg_mon, le_div_iff₀ hK, one_mul]
  · intro hle s hgt
    change (1 : F) < s.range.lo / K
    rw [lt_div_iff₀ hK, one_mul]
    exact lt_of_le_of_lt hle hgt

end P2Homogeneity

section P2LogReal

/-- **P2 对数价格结构同构定理**：在正实数价格 `Pos ℝ` 上，正股 K 线、价值度 K 线 `S / K`
与对数价格 K 线 `ln S` 互为严格保序嵌入，因而三者在任意满足 `InterfaceLaws` 的规则下
单层与整塔两两结构同构。 -/
theorem moneyness_and_log_structIso {r : BlockRule.{0}} (hlaws : InterfaceLaws r)
    (dir : CoarseDirPolicy) (K : ℝ) (hK : 0 < K) (base : AltSeq (Pos ℝ)) :
    let baseMon := base.mapEmb (posMoneynessEmb K hK)
    let baseLog := base.mapEmb logEmb
    TowerStructIso r dir base baseMon ∧
    TowerStructIso r dir base baseLog ∧
    TowerStructIso r dir baseMon baseLog := by
  intro baseMon baseLog
  have h1 : TowerStructIso r dir base baseMon :=
    towerStructIso_of_mapEmb hlaws dir (posMoneynessEmb K hK) base
  have h2 : TowerStructIso r dir base baseLog :=
    towerStructIso_of_mapEmb hlaws dir logEmb base
  refine ⟨h1, h2, ?_⟩
  exact ⟨structIso_trans (structIso_symm h1.1) h2.1, h1.2.symm.trans h2.2⟩

end P2LogReal

/-! ## 二、P3：美式平价不等式与合成正股 `C - P` -/

section P3SyntheticParity

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- **P3 逐对端点保序引理（贴现差 + 带内位置差版）**：
设两处正股价 `S₁ < S₂`，合成正股价 `Y₁, Y₂` 满足无股息美式平价不等式
`S_i - K ≤ Y_i ≤ S_i - K * D_i`，令带内偏移 `u_i := (S_i - Y_i) - K * D_i ∈ [0, K * (1 - D_i)]`。
只要 `S₂ - S₁ > K * (D₂ - D₁) + (u₂ - u₁)`，即有 `Y₁ < Y₂`。 -/
theorem parity_pair_strict_preserve (K S1 S2 Y1 Y2 D1 D2 : F)
    (hmargin : K * (D2 - D1) + (((S2 - Y2) - K * D2) - ((S1 - Y1) - K * D1)) < S2 - S1) :
    Y1 < Y2 := by
  linarith

/-- **P3 全局带宽保序引理**：若下点满足 `Y₁ ≤ S₁ - K * D_min` 且上点满足 `S₂ - K ≤ Y₂`
（特别地，两点基差均落于宽度 `W = K * (1 - D_min)` 的带 `[K * D_min, K]` 内），
且 `S₂ - S₁ > K * (1 - D_min)`，则 `Y₁ < Y₂`。 -/
theorem parity_band_strict_preserve (K Dmin S1 S2 Y1 Y2 : F)
    (hb1_hi : Y1 ≤ S1 - K * Dmin)
    (hb2_lo : S2 - K ≤ Y2)
    (hmargin : K * (1 - Dmin) < S2 - S1) :
    Y1 < Y2 := by
  have h1 : Y2 - Y1 ≥ (S2 - K) - (S1 - K * Dmin) := by linarith
  have h2 : (S2 - K) - (S1 - K * Dmin) = (S2 - S1) - K * (1 - Dmin) := by ring
  linarith

/-- **P3 主定理一（全局带宽充分条件，模型无关）**：
若正股段列 `xs` 与合成正股段列 `ys` 等长、逐段同向同源，且每个端点均满足无股息美式平价
`S - K ≤ Y ≤ S - K * D_min`（即基差落于宽度 `K * (1 - D_min)` 的带内），
且对每对要比较的端点：
- 若 `S_a < S_b`，则 `S_b - S_a > K * (1 - D_min)`；
- 若 `S_a = S_b`，则 `Y_a = Y_b`；
则两张图端点序型相同（`SameSegOrderType`），从而在任意满足 `InterfaceLaws` 的规则下结构同构。 -/
theorem synthetic_structIso_of_band_margin {r : BlockRule.{u}} (hlaws : InterfaceLaws r)
    (K Dmin : F) (xs ys : List (Seg F))
    (hlen : xs.length = ys.length)
    (hds : ∀ (i : Nat) (x y : Seg F), xs[i]? = some x → ys[i]? = some y → x.dir = y.dir ∧ x.source = y.source)
    (hband : ∀ (i : Nat) (x y : Seg F) (c : Fin 4),
      xs[i]? = some x → ys[i]? = some y →
        segEnd x c - K ≤ segEnd y c ∧ segEnd y c ≤ segEnd x c - K * Dmin)
    (hmargin : ∀ (i j : Nat) (x x' : Seg F) (a b : Fin 4),
      xs[i]? = some x → xs[j]? = some x' → segEnd x a < segEnd x' b →
        K * (1 - Dmin) < segEnd x' b - segEnd x a)
    (heq : ∀ (i j : Nat) (x x' y y' : Seg F) (a b : Fin 4),
      xs[i]? = some x → xs[j]? = some x' → ys[i]? = some y → ys[j]? = some y' →
        segEnd x a = segEnd x' b → segEnd y a = segEnd y' b) :
    SameSegOrderType xs ys ∧ StructIso r xs ys := by
  have hsot : SameSegOrderType xs ys := by
    refine ⟨hlen, hds, ?_⟩
    intro i j x x' y y' hx hx' hy hy' a b
    have hb1 := hband i x y a hx hy
    have hb2 := hband j x' y' b hx' hy'
    constructor
    · intro hle
      rcases eq_or_lt_of_le hle with hEq | hLt
      · exact le_of_eq (heq i j x x' y y' a b hx hx' hy hy' hEq)
      · exact le_of_lt (parity_band_strict_preserve K Dmin
          (segEnd x a) (segEnd x' b) (segEnd y a) (segEnd y' b)
          hb1.2 hb2.1 (hmargin i j x x' a b hx hx' hLt))
    · intro hyle
      by_contra hnot
      have hgt : segEnd x' b < segEnd x a := lt_of_not_ge hnot
      have hylt := parity_band_strict_preserve K Dmin
        (segEnd x' b) (segEnd x a) (segEnd y' b) (segEnd y a)
        hb2.2 hb1.1 (hmargin j i x' x b a hx' hx hgt)
      exact not_lt_of_ge hyle hylt
  exact ⟨hsot, structIso_of_sameSegOrderType hlaws hsot⟩

/-- **P3 主定理二（逐对贴现差 + 带内位置差充分条件，模型无关）**：
对每个端点记录贴现因子 `D_i`，记基差带内相对位置 `u_i := (S_i - Y_i) - K * D_i`
（满足平价时 `0 ≤ u_i ≤ K * (1 - D_i)`）。
若对每对要比较的端点：
- 若 `S_a < S_b`，正股价差大于贴现差与带内位置差之和 `K * (D_b - D_a) + (u_b - u_a) < S_b - S_a`；
- 若 `S_a = S_b`，`Y_a = Y_b`；
则两张图 `SameSegOrderType` 且 `StructIso`。 -/
theorem synthetic_structIso_of_pair_margin {r : BlockRule.{u}} (hlaws : InterfaceLaws r)
    (K : F) (xs ys : List (Seg F)) (ds : List (ParitySegData F))
    (hlen : xs.length = ys.length) (hlenD : ds.length = xs.length)
    (hds : ∀ (i : Nat) (x y : Seg F), xs[i]? = some x → ys[i]? = some y → x.dir = y.dir ∧ x.source = y.source)
    (hmargin : ∀ (i j : Nat) (x x' y y' : Seg F) (di dj : ParitySegData F) (a b : Fin 4),
      xs[i]? = some x → xs[j]? = some x' → ys[i]? = some y → ys[j]? = some y' →
      ds[i]? = some di → ds[j]? = some dj →
      segEnd x a < segEnd x' b →
        K * (dj.disc b - di.disc a) +
          (((segEnd x' b - segEnd y' b) - K * dj.disc b) -
           ((segEnd x a - segEnd y a) - K * di.disc a)) < segEnd x' b - segEnd x a)
    (heq : ∀ (i j : Nat) (x x' y y' : Seg F) (a b : Fin 4),
      xs[i]? = some x → xs[j]? = some x' → ys[i]? = some y → ys[j]? = some y' →
        segEnd x a = segEnd x' b → segEnd y a = segEnd y' b) :
    SameSegOrderType xs ys ∧ StructIso r xs ys := by
  have hsot : SameSegOrderType xs ys := by
    refine ⟨hlen, hds, ?_⟩
    intro i j x x' y y' hx hx' hy hy' a b
    have hi : i < ds.length := hlenD ▸ (List.getElem?_eq_some_iff.mp hx).1
    have hj : j < ds.length := hlenD ▸ (List.getElem?_eq_some_iff.mp hx').1
    have hdi : ds[i]? = some ds[i] := List.getElem?_eq_getElem hi
    have hdj : ds[j]? = some ds[j] := List.getElem?_eq_getElem hj
    constructor
    · intro hle
      rcases eq_or_lt_of_le hle with hEq | hLt
      · exact le_of_eq (heq i j x x' y y' a b hx hx' hy hy' hEq)
      · exact le_of_lt (parity_pair_strict_preserve K
          (segEnd x a) (segEnd x' b) (segEnd y a) (segEnd y' b) (ds[i].disc a) (ds[j].disc b)
          (hmargin i j x x' y y' ds[i] ds[j] a b hx hx' hy hy' hdi hdj hLt))
    · intro hyle
      by_contra hnot
      have hgt : segEnd x' b < segEnd x a := lt_of_not_ge hnot
      have hylt := parity_pair_strict_preserve K
        (segEnd x' b) (segEnd x a) (segEnd y' b) (segEnd y a) (ds[j].disc b) (ds[i].disc a)
        (hmargin j i x' x y' y ds[j] ds[i] b a hx' hx hy' hy hdj hdi hgt)
      exact not_lt_of_ge hyle hylt
  exact ⟨hsot, structIso_of_sameSegOrderType hlaws hsot⟩

/-- **P3 主定理三（`r = 0` 即 `D = 1` 时带宽为 0，合成正股与正股无条件全结构同构）**：
无股息且利率 `r = 0` 时，平价不等式夹逼为 `Y = S - K`（跨时间、跨隐含波动率均精确成立），
因而合成正股段列与正股段列无条件满足 `SameSegOrderType`、`StructIso` 与整塔 `TowerStructIso`。 -/
theorem synthetic_structIso_zero_rate {r : BlockRule.{u}} (hlaws : InterfaceLaws r)
    (dir : CoarseDirPolicy) (K : F) (xs ys : AltSeq F)
    (hlen : xs.items.length = ys.items.length)
    (hds : ∀ (i : Nat) (x y : Seg F),
      xs.items[i]? = some x → ys.items[i]? = some y → x.dir = y.dir ∧ x.source = y.source)
    (hband : ∀ (i : Nat) (x y : Seg F) (c : Fin 4),
      xs.items[i]? = some x → ys.items[i]? = some y →
        segEnd x c - K ≤ segEnd y c ∧ segEnd y c ≤ segEnd x c - K * 1) :
    SameSegOrderType xs.items ys.items ∧ TowerStructIso r dir xs ys := by
  have hshift : ∀ (i : Nat) (x y : Seg F) (c : Fin 4),
      xs.items[i]? = some x → ys.items[i]? = some y → segEnd y c = segEnd x c - K := by
    intro i x y c hx hy
    have hb := hband i x y c hx hy
    rw [mul_one] at hb
    exact le_antisymm hb.2 hb.1
  have hsot : SameSegOrderType xs.items ys.items := by
    refine ⟨hlen, hds, ?_⟩
    intro i j x x' y y' hx hx' hy hy' a b
    rw [hshift i x y a hx hy, hshift j x' y' b hx' hy']
    exact ⟨fun h => sub_le_sub_right h K, fun h => by linarith⟩
  exact ⟨hsot, towerStructIso_of_sameSegOrderType hlaws dir hsot⟩

end P3SyntheticParity

/-! ## 三、P3b：美式看跌提前行权区精确对偶与持有区同刻对偶 -/

section P3bPutExercise

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- 提前行权区函数 `S ↦ K - S` 是严格单调减仿射映射。 -/
theorem exercisePutMap_strictAnti (K : F) : StrictAnti (exercisePutMap K) := by
  intro a b hlt
  unfold exercisePutMap
  linarith

omit [IsStrictOrderedRing F] in
/-- **P3b 提前行权区仿射等距性质**：行权区内任意两点的看跌价差绝对值与正股价差绝对值精确相等。 -/
theorem put_exerciseZone_preserves_amp (K s1 s2 : F) :
    |exercisePutMap K s2 - exercisePutMap K s1| = |s2 - s1| := by
  unfold exercisePutMap
  have h : (K - s2) - (K - s1) = -(s2 - s1) := by ring
  rw [h, abs_neg]

/-- **P3b 主定理一（提前行权区 `P = K - S` 全程精确对偶，跨时间跨 `σ` 亦成立）**：
只要一段 K 线全程处于美式看跌提前行权区（逐点满足 `P = K - S`，与 `τ, σ` 无关），
看跌段列与正股段列在任意满足 `InterfaceLaws` 的规则下满足完整的单层与整塔结构对偶同构（买点对卖点）。 -/
theorem put_exerciseZone_structDualIso {r : BlockRule.{u}} (hlaws : InterfaceLaws r)
    (dir : CoarseDirPolicy) (K : F) (base : AltSeq F) :
    TowerStructDualIso r dir base (altSeqMapAnti (exercisePutMap K) (exercisePutMap_strictAnti K) base) :=
  towerStructDualIso_of_mapAnti hlaws dir (exercisePutMap K) (exercisePutMap_strictAnti K) base

/-- **P3b 默认九段规则实例推论**：提前行权区美式看跌与正股的整塔结构对偶同构。 -/
theorem put_exerciseZone_towerStructDualIso_carry_default (dir : CoarseDirPolicy)
    (K : F) (base : AltSeq F) :
    TowerStructDualIso RRule dir base (altSeqMapAnti (exercisePutMap K) (exercisePutMap_strictAnti K) base) :=
  put_exerciseZone_structDualIso carryNine_default_interfaceLaws dir K base

/-- **P3b 主定理二（离开行权区进入持有区，同一 `(τ, σ)` 且 `Δ_P < 0` 时仍保持结构对偶同构）**：
进入持有区后 `P(S)` 不再是仿射函数（一般不保幅度等距且跨时间受 `τ, σ` 影响），
但在同一时刻 `τ`、同一 `σ` 下，只要差分 `Δ_P(S₁, S₂) < 0`（严格单调减），
看跌期权段列仍与正股段列满足整塔结构对偶同构（买点对卖点）。 -/
theorem put_holdZone_sameTime_structDualIso {r : BlockRule.{u}} (hlaws : InterfaceLaws r)
    (dir : CoarseDirPolicy) (P : Pos F → F)
    (hDelta : ∀ s1 s2 : Pos F, s1 < s2 → secantDelta P s1 s2 < 0)
    (base : AltSeq (Pos F)) :
    TowerStructDualIso r dir base (altSeqMapAnti P (by
      intro s1 s2 hlt
      have hd := hDelta s1 s2 hlt
      unfold secantDelta at hd
      have hdiff : 0 < s2.val - s1.val := sub_pos.mpr hlt
      have hnum : P s2 - P s1 < 0 := by
        have := mul_neg_of_neg_of_pos hd hdiff
        rwa [div_mul_cancel₀ _ (ne_of_gt hdiff)] at this
      exact sub_neg.mp hnum) base) :=
  towerStructDualIso_of_mapAnti hlaws dir P _ base

end P3bPutExercise

end

end ChanLab.Option.Ratio
