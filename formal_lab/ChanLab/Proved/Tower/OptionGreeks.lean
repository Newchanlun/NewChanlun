module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import ChanLab.Proved.Base.KlineExpiryBounds
public import ChanLab.Proved.Tower.OptionCallReplacement

/-!
# 期权替代正股的希腊值定理族（模型无关层，#2634 猜想第三批庚 G1 至 G4）

本模块在 `ℝ` 上建立模型无关的看涨期权定价接口 `CallPricingModel`，仅以标准希腊值性质作前提
（`C > 0`、`Δ ∈ (0, 1)`、`Γ > 0` 对应的 `Δ` 随 `S` 严格递增、有效杠杆 `Ω = Δ · S / C ≥ 1` 且随 `S` 严格递减、
`Δ` 随 `K` 严格递减、一阶/零阶正齐次性以及 `Θ < 0` 对应的时间衰减下界）。

**模型实例来源声明**：上述性质对无股息美式看涨期权（与欧式看涨等价，无提前行权）的 CRR 二叉树模型与
Black-Scholes 连续极限均成立；第三批壬工位正在研究库中定义美式期权 CRR 二叉树并证明对应性质
（单调性、差分 Δ 界、凸性、价值界、无股息美式看涨等于欧式看涨、剩余步数增加价值不减、`Ω ≥ 1` 等），
待壬工位合入后可直接实例化本模块的 `CallPricingModel`。
（注：R1 至 R4 的到期内在价值结论保留在 `OptionCallReplacement.lean`，作为 `τ → 0⁺` 时的到期极限情形。）

本模块证明四条核心定理：
1. **G1（Δ 等值替代，保护区横截面界）**（`g1_delta_equiv_protection_bounds`）：
   在结构保护前提（回试段起所有段严格高于前枢 `GG`）下，同一时刻（固定 `τ > 0`）且固定 `σ > 0` 时，
   行权价 `0 < K ≤ GG` 的看涨满足 `Δ(K, S) > Δ(K, GG)`、`1 ≤ Ω(K, S) < Ω(K, GG)`，
   Δ 等值仓位 `N = 1 / Δ(K, p)` 的实时敞口有严格正下界 `Δ(K, GG) / Δ(K, p)`；
2. **G2（结构失效时的杠杆与敞口）**（`g2_rewrite_failure_greeks`、`g2_deeper_drop_higher_leverage`）：
   结合 R2/O2 时间引理，首块切点改写首次被观察到的前缀 `ys.take j'` 上必存在回试段起段端点 `S ≤ GG`，
   同一时刻、固定 `σ` 下此处 `Δ(K, S) ≤ Δ(K, GG)`、`Ω(K, S) ≥ Ω(K, GG)`；价格越低，有效杠杆越大、敞口越小；
3. **G3（等待确认的时间成本）**（`g3_confirm_delay_time_cost_lower_bound`、`g3_confirm_delay_time_cost_unbounded`）：
   联合 O1 的基底段 K 线数下界与 `Θ < 0`，证出等待 `L` 段确认（至少 `12 * L` 或 `15 * L` 根原始 K 线）
   的最低时间价值损失下界，并由 O1 无上界定理证出时间成本没有上界；
4. **G4（滚动时的希腊值变化）**（`g4_roll_greeks_step`、`g4_roll_greeks_chain`）：
   由正齐次性与 `Ω` 随 `S` 严格递减，先证出 `Ω` 随行权价 `K` 严格递增；由此在 R4 滚动规则
   （沿两两 `.separatedUp` 中枢把行权价升至新 `GG`）下，同一时刻滚动后 `Δ` 严格下降、`Ω` 严格上升，
   维持 Δ 等值所需张数严格增加。
-/

namespace ChanLab.Tower

open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.CanonicalTower
open ChanLab.Base

@[expose] public section

/-- 模型无关看涨期权定价接口 `C(K, S, τ, σ)`：以标准希腊值性质作显式前提，
可由第三批壬工位证明的无股息美式看涨 CRR 模型或 BS 连续模型直接实例化。 -/
structure CallPricingModel where
  /-- 看涨期权价格 `C(K, S, τ, σ)`。 -/
  price : ℝ → ℝ → ℝ → ℝ → ℝ
  /-- 价格敏感度 `Δ(K, S, τ, σ) = ∂C/∂S`（或在离散二叉树中为差分 Δ）。 -/
  delta : ℝ → ℝ → ℝ → ℝ → ℝ
  /-- 时间衰减率 `Θ(K, S, τ, σ) = -∂C/∂τ < 0`（时间流逝方向，负值表示随时间推移价值减少）。 -/
  theta : ℝ → ℝ → ℝ → ℝ → ℝ
  /-- 严格正价值。 -/
  price_pos : ∀ {K S τ σ}, 0 < K → 0 < S → 0 < τ → 0 < σ → 0 < price K S τ σ
  /-- `Δ ∈ (0, 1)`。 -/
  delta_bounds : ∀ {K S τ σ}, 0 < K → 0 < S → 0 < τ → 0 < σ →
    0 < delta K S τ σ ∧ delta K S τ σ < 1
  /-- `Γ > 0`（严格凸性）：固定 `K, τ, σ` 时，`Δ` 随标的价 `S` 严格递增。 -/
  delta_strictMono_S : ∀ {K S₁ S₂ τ σ}, 0 < K → 0 < S₁ → S₁ < S₂ → 0 < τ → 0 < σ →
    delta K S₁ τ σ < delta K S₂ τ σ
  /-- 有效杠杆 `Ω = Δ · S / C ≥ 1`。 -/
  omega_ge_one : ∀ {K S τ σ}, 0 < K → 0 < S → 0 < τ → 0 < σ →
    1 ≤ delta K S τ σ * S / price K S τ σ
  /-- 有效杠杆 `Ω` 随标的价 `S` 严格递减（固定 `K, τ, σ`）。 -/
  omega_strictAnti_S : ∀ {K S₁ S₂ τ σ}, 0 < K → 0 < S₁ → S₁ < S₂ → 0 < τ → 0 < σ →
    delta K S₂ τ σ * S₂ / price K S₂ τ σ < delta K S₁ τ σ * S₁ / price K S₁ τ σ
  /-- 固定 `S, τ, σ` 时，`Δ` 随行权价 `K` 严格递减。 -/
  delta_strictAnti_K : ∀ {K₁ K₂ S τ σ}, 0 < K₁ → K₁ < K₂ → 0 < S → 0 < τ → 0 < σ →
    delta K₂ S τ σ < delta K₁ S τ σ
  /-- 价格关于 `(K, S)` 的一阶正齐次性（无股息美式 CRR 与 BS 均成立）：
  `C(λ K, λ S, τ, σ) = λ * C(K, S, τ, σ)`。 -/
  price_homog : ∀ {lam K S τ σ}, 0 < lam → 0 < K → 0 < S → 0 < τ → 0 < σ →
    price (lam * K) (lam * S) τ σ = lam * price K S τ σ
  /-- `Δ` 关于 `(K, S)` 的零阶正齐次性：`Δ(λ K, λ S, τ, σ) = Δ(K, S, τ, σ)`。 -/
  delta_homog : ∀ {lam K S τ σ}, 0 < lam → 0 < K → 0 < S → 0 < τ → 0 < σ →
    delta (lam * K) (lam * S) τ σ = delta K S τ σ
  /-- 时间衰减为负：`Θ < 0`。 -/
  theta_neg : ∀ {K S τ σ}, 0 < K → 0 < S → 0 < τ → 0 < σ → theta K S τ σ < 0
  /-- 时间价值衰减下界：在固定 `K, S, σ` 下，若剩余期限自 `τ₁` 缩短至 `τ₂`（`0 < τ₂ ≤ τ₁`）
  期间恒有 `|Θ(K, S, τ, σ)| = -Θ(K, S, τ, σ) ≥ θMin ≥ 0`，则期权价值至少损失 `(τ₁ - τ₂) * θMin`。 -/
  time_decay_lower : ∀ {K S τ₁ τ₂ σ θMin},
    0 < K → 0 < S → 0 < τ₂ → τ₂ ≤ τ₁ → 0 < σ → 0 ≤ θMin →
    (∀ τ, τ₂ ≤ τ → τ ≤ τ₁ → θMin ≤ -theta K S τ σ) →
    (τ₁ - τ₂) * θMin ≤ price K S τ₁ σ - price K S τ₂ σ

/-- 有效杠杆 `Ω(K, S, τ, σ) := Δ(K, S, τ, σ) · S / C(K, S, τ, σ)`。 -/
noncomputable def CallPricingModel.omega (M : CallPricingModel) (K S τ σ : ℝ) : ℝ :=
  M.delta K S τ σ * S / M.price K S τ σ

/-- Δ 等值替代一股正股所需的看涨期权张数 `N := 1 / Δ(K, S₀, τ, σ)`。 -/
noncomputable def CallPricingModel.deltaEquivQty (M : CallPricingModel) (K S₀ τ σ : ℝ) : ℝ :=
  1 / M.delta K S₀ τ σ

end

public section

/-! ## 基础希腊值推论：由正齐次性与 `Ω` 随 `S` 递减导出 `Ω` 随 `K` 严格递增 -/

/-- **核心引理**：对满足正齐次性与 `Ω` 随 `S` 严格递减的任意 `CallPricingModel`，
在固定同一时刻 `(S, τ, σ)` 下，提高行权价 `K₁ < K₂` 必然使有效杠杆 `Ω` 严格上升：
`Ω(K₁, S, τ, σ) < Ω(K₂, S, τ, σ)`。 -/
theorem CallPricingModel.omega_strictMono_K (M : CallPricingModel)
    {K₁ K₂ S τ σ : ℝ} (hK₁ : 0 < K₁) (hK : K₁ < K₂) (hS : 0 < S) (hτ : 0 < τ) (hσ : 0 < σ) :
    M.omega K₁ S τ σ < M.omega K₂ S τ σ := by
  have hK₂ : 0 < K₂ := lt_trans hK₁ hK
  let lam : ℝ := K₁ / K₂
  have hlam_pos : 0 < lam := div_pos hK₁ hK₂
  have hlam_lt_one : lam < 1 := (div_lt_one hK₂).mpr hK
  have hlamK₂ : lam * K₂ = K₁ := div_mul_cancel₀ K₁ (ne_of_gt hK₂)
  have hlamS_pos : 0 < lam * S := mul_pos hlam_pos hS
  have hlamS_lt : lam * S < S := by
    simpa [one_mul] using mul_lt_mul_of_pos_right hlam_lt_one hS
  have hhom : M.omega K₂ S τ σ = M.omega K₁ (lam * S) τ σ := by
    unfold CallPricingModel.omega
    have hp := M.price_homog hlam_pos hK₂ hS hτ hσ
    have hd := M.delta_homog hlam_pos hK₂ hS hτ hσ
    rw [hlamK₂] at hp hd
    rw [← hd, hp]
    have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
    have hmul : M.delta K₁ (lam * S) τ σ * (lam * S) = lam * (M.delta K₁ (lam * S) τ σ * S) :=
      mul_left_comm (M.delta K₁ (lam * S) τ σ) lam S
    rw [hmul, mul_div_mul_left _ _ hlam_ne]
  rw [hhom]
  exact M.omega_strictAnti_S hK₁ hlamS_pos hlamS_lt hτ hσ

/-! ## G1：Δ 等值替代（结构保护区内的横截面敞口下界与杠杆上界） -/

/-- **G1 主定理（Δ 等值替代，结构保护区横截面界）**：
在结构保护成立的延长 `xs <+: ys` 上（`structural_stop_up_head` 前提：回试段 `j` 起全部段严格高于前枢 `GG`），
取任意行权价 `0 < K ≤ GG`，**固定同一剩余期限 `τ > 0` 与同一隐含波动率 `σ > 0`**，
以回试段入场价 `p := leave.zigEnd` 建 Δ 等值仓位 `N := 1 / Δ(K, p, τ, σ)` 张看涨：
1. 首块切点保持为 `j`；
2. 对回试段起每一段 `ys[t]`（`j ≤ t`）的任一端点 `S ∈ {seg.zigStart, seg.zigEnd}`：
   - `Δ(K, GG, τ, σ) < Δ(K, S, τ, σ)`（单张 Δ 严格高于失效价处的 Δ）；
   - `1 ≤ Ω(K, S, τ, σ) < Ω(K, GG, τ, σ)`（有效杠杆有严格上界 `Ω(K, GG, τ, σ)`）；
   - 组合实时 Δ 敞口 `N * Δ(K, S, τ, σ)` 满足严格正下界 `Δ(K, GG, τ, σ) / Δ(K, p, τ, σ) < N * Δ(K, S, τ, σ)`。
（注：以上界仅在同一时刻 `τ` 与同一隐含波动率 `σ` 下成立。） -/
theorem g1_delta_equiv_protection_bounds (M : CallPricingModel)
    {xs ys : List (Seg ℝ)} (hpre : xs <+: ys)
    {k i seed j : Nat} {past : List Nat} {zMax : Center ℝ} {leave : Seg ℝ}
    {K τ σ : ℝ}
    (hx : (walkRow (carryNineRule CarryNineParams.default) k xs past i).head? = some j)
    (hseed : firstSeedFrom xs i = some seed)
    (hw : Center.window? xs seed j = some zMax)
    (hlv : xs[j]? = some leave)
    (hguard : ∀ t, j ≤ t → ∀ s, ys[t]? = some s → zMax.zZone.hull.hi < s.range.lo)
    (hKpos : 0 < K) (hKleGG : K ≤ zMax.zZone.hull.hi)
    (hτ : 0 < τ) (hσ : 0 < σ) :
    let GG := zMax.zZone.hull.hi
    let N := M.deltaEquivQty K leave.zigEnd τ σ
    (walkRow (carryNineRule CarryNineParams.default) k ys past i).head? = some j ∧
    ∀ t, j ≤ t → ∀ seg, ys[t]? = some seg →
      ∀ S, (S = seg.zigStart ∨ S = seg.zigEnd) →
        M.delta K GG τ σ < M.delta K S τ σ ∧
        1 ≤ M.omega K S τ σ ∧
        M.omega K S τ σ < M.omega K GG τ σ ∧
        M.delta K GG τ σ / M.delta K leave.zigEnd τ σ < N * M.delta K S τ σ := by
  intro GG N
  have hkeep := structural_stop_up_head hpre hx hseed hw hguard
  have hGGpos : 0 < GG := lt_of_lt_of_le hKpos hKleGG
  have hjlt : j < xs.length := (List.getElem?_eq_some_iff.mp hlv).1
  have hlvy : ys[j]? = some leave := by rw [← getElem?_of_prefix hpre hjlt, hlv]
  have hp_gt : GG < leave.zigEnd :=
    lt_of_lt_of_le (hguard j le_rfl leave hlvy) (seg_endpoints_ge_lo leave).2
  have hp_pos : 0 < leave.zigEnd := lt_trans hGGpos hp_gt
  have hdp_pos : 0 < M.delta K leave.zigEnd τ σ := (M.delta_bounds hKpos hp_pos hτ hσ).1
  refine ⟨hkeep, ?_⟩
  intro t ht seg hseg S hS
  have hlo := hguard t ht seg hseg
  have hS_gt : GG < S := by
    rcases hS with rfl | rfl
    · exact lt_of_lt_of_le hlo (seg_endpoints_ge_lo seg).1
    · exact lt_of_lt_of_le hlo (seg_endpoints_ge_lo seg).2
  have hS_pos : 0 < S := lt_trans hGGpos hS_gt
  have hd_lt : M.delta K GG τ σ < M.delta K S τ σ :=
    M.delta_strictMono_S hKpos hGGpos hS_gt hτ hσ
  have hom_ge : 1 ≤ M.omega K S τ σ := M.omega_ge_one hKpos hS_pos hτ hσ
  have hom_lt : M.omega K S τ σ < M.omega K GG τ σ :=
    M.omega_strictAnti_S hKpos hGGpos hS_gt hτ hσ
  have hexp_lt : M.delta K GG τ σ / M.delta K leave.zigEnd τ σ < N * M.delta K S τ σ := by
    dsimp only [N, CallPricingModel.deltaEquivQty]
    rw [one_div_mul_eq_div]
    exact div_lt_div_of_pos_right hd_lt hdp_pos
  exact ⟨hd_lt, hom_ge, hom_lt, hexp_lt⟩

/-! ## G2：结构失效时的杠杆与敞口 -/

/-- **G2 主定理（结构失效首次可观察时的希腊值状态）**：
在 `xs ys : Zigzag ℝ` 上，若首块在 `j` 处向上脱核（回试段 `leave = xs[j]`）并在 `ys` 上被改写为 `j' ≠ j`，
则由 R2/O2 时间引理，在改写首次被观察到的前缀 `ys.take j'` 上，存在回试段起的段下标 `t`（`j ≤ t < j'`）
与端点价 `S := seg.zigEnd ≤ GG`；只要 `0 < S`、`0 < K ≤ GG` 且 `0 < leave.zigEnd`，
在同一时刻 `τ > 0` 与隐含波动率 `σ > 0` 下：
1. `Δ(K, S, τ, σ) ≤ Δ(K, GG, τ, σ)`（若严格跌穿 `S < GG` 则严格 `<`）；
2. `Ω(K, GG, τ, σ) ≤ Ω(K, S, τ, σ)`（若严格跌穿 `S < GG` 则严格 `>`）；
3. Δ 等值组合（`N = 1 / Δ(K, leave.zigEnd, τ, σ)`）实时敞口萎缩至 `≤ Δ(K, GG) / Δ(K, leave.zigEnd)`
   （且当入场价 `GG < leave.zigEnd` 时，实时敞口严格小于入场时的 `1`）。 -/
theorem g2_rewrite_failure_greeks (M : CallPricingModel)
    {xs ys : Zigzag ℝ} (hpre : xs.toAltSeq.items <+: ys.toAltSeq.items)
    {k i seed j j' : Nat} {past : List Nat} {zMax : Center ℝ} {leave : Seg ℝ}
    {K τ σ : ℝ}
    (hx : winners (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i = [j])
    (hy : winners (carryNineRule CarryNineParams.default) k ys.toAltSeq.items past i = [j'])
    (hne : j' ≠ j)
    (hseed : firstSeedFrom xs.toAltSeq.items i = some seed)
    (hw : Center.window? xs.toAltSeq.items seed j = some zMax)
    (hlv : xs.toAltSeq.items[j]? = some leave)
    (hup : zMax.leavesUp leave)
    (hKpos : 0 < K) (hKleGG : K ≤ zMax.zZone.hull.hi)
    (hp_pos : 0 < leave.zigEnd)
    (hpos_all : ∀ t seg, j ≤ t → t < j' → ys.toAltSeq.items[t]? = some seg → 0 < seg.zigEnd)
    (hτ : 0 < τ) (hσ : 0 < σ) :
    let GG := zMax.zZone.hull.hi
    let N := M.deltaEquivQty K leave.zigEnd τ σ
    ∃ t seg, j ≤ t ∧ t < j' ∧ ys.toAltSeq.items[t]? = some seg ∧
      seg.zigEnd ≤ GG ∧
      M.delta K seg.zigEnd τ σ ≤ M.delta K GG τ σ ∧
      M.omega K GG τ σ ≤ M.omega K seg.zigEnd τ σ ∧
      N * M.delta K seg.zigEnd τ σ ≤ M.delta K GG τ σ / M.delta K leave.zigEnd τ σ ∧
      (GG < leave.zigEnd → N * M.delta K seg.zigEnd τ σ < 1) := by
  intro GG N
  obtain ⟨t, seg, hjt, htj', hget, hle⟩ :=
    o2_first_rewrite_touches_GG_endpoint_zigzag hpre hx hy hne hseed hw hlv hup
  have hSpos : 0 < seg.zigEnd := hpos_all t seg hjt htj' hget
  have hGGpos : 0 < GG := lt_of_lt_of_le hKpos hKleGG
  have hdp_pos : 0 < M.delta K leave.zigEnd τ σ := (M.delta_bounds hKpos hp_pos hτ hσ).1
  have hdelta_le : M.delta K seg.zigEnd τ σ ≤ M.delta K GG τ σ := by
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq]
    · exact le_of_lt (M.delta_strictMono_S hKpos hSpos hlt hτ hσ)
  have homega_ge : M.omega K GG τ σ ≤ M.omega K seg.zigEnd τ σ := by
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq]
    · exact le_of_lt (M.omega_strictAnti_S hKpos hSpos hlt hτ hσ)
  have hexp_le : N * M.delta K seg.zigEnd τ σ ≤ M.delta K GG τ σ / M.delta K leave.zigEnd τ σ := by
    dsimp only [N, CallPricingModel.deltaEquivQty]
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hdelta_le (le_of_lt hdp_pos)
  refine ⟨t, seg, hjt, htj', hget, hle, hdelta_le, homega_ge, hexp_le, ?_⟩
  intro hGGp
  have hd_lt : M.delta K GG τ σ < M.delta K leave.zigEnd τ σ :=
    M.delta_strictMono_S hKpos hGGpos hGGp hτ hσ
  have hratio_lt : M.delta K GG τ σ / M.delta K leave.zigEnd τ σ < 1 :=
    (div_lt_one hdp_pos).mpr hd_lt
  exact lt_of_le_of_lt hexp_le hratio_lt

/-- **G2 单调推论（越接近或越深跌穿失效价，有效杠杆越大、敞口越小）**：
在同一时刻 `(τ, σ)`、固定行权价 `K > 0` 与入场价 `p > 0` 下，
若 `0 < S₂ < S₁`，则 `Ω(K, S₁) < Ω(K, S₂)` 且 Δ 等值实时敞口 `N * Δ(K, S₂) < N * Δ(K, S₁)`。 -/
theorem g2_deeper_drop_higher_leverage (M : CallPricingModel)
    {K p S₁ S₂ τ σ : ℝ} (hK : 0 < K) (hp : 0 < p) (hS₂ : 0 < S₂) (hS : S₂ < S₁)
    (hτ : 0 < τ) (hσ : 0 < σ) :
    M.omega K S₁ τ σ < M.omega K S₂ τ σ ∧
    M.deltaEquivQty K p τ σ * M.delta K S₂ τ σ < M.deltaEquivQty K p τ σ * M.delta K S₁ τ σ := by
  have hdp : 0 < M.delta K p τ σ := (M.delta_bounds hK hp hτ hσ).1
  refine ⟨M.omega_strictAnti_S hK hS₂ hS hτ hσ, ?_⟩
  unfold CallPricingModel.deltaEquivQty
  rw [one_div_mul_eq_div, one_div_mul_eq_div]
  exact div_lt_div_of_pos_right (M.delta_strictMono_S hK hS₂ hS hτ hσ) hdp

/-! ## G3：等待确认的时间成本（结合 O1 下界与无上界） -/

/-- **G3 主定理一（等待 `L` 个基底段确认的时间价值损失下界）**：
在 `segmentBase policy r start cfg` 产出的基底段列中，若切点已定前至少需要再走过 `L ≥ 1` 段
（对应第二批已证的 `L = 1, 2, 4`），则按 O1 至少经过 `Δk ≥ 3 * penRawStep r * L` 根原始 K 线
（`oldPenRule` / `newPenRule`：`12 * L` 根；`sixBarPenRule`：`15 * L` 根）。
设每根原始 K 线对应时间步长 `dt > 0`（与 `τ` 同单位，如日线 `dt = 1 / 252` 年），
在固定标的价格 `S > 0`、行权价 `K > 0`、隐含波动率 `σ > 0` 且剩余期限未到期（`0 < τ₀ - (Δk : ℝ) * dt`）下，
若等待期间恒有 `|Θ(K, S, τ, σ)| ≥ θMin ≥ 0`，则：
1. 单张看涨的时间价值损失至少为 `((3 * penRawStep r * L : Nat) : ℝ) * dt * θMin`；
2. Δ 等值仓位 `N := 1 / Δ(K, S₀, τ₀, σ)` 的时间价值损失至少为
   `N * (((3 * penRawStep r * L : Nat) : ℝ) * dt * θMin)`。 -/
theorem g3_confirm_delay_time_cost_lower_bound (M : CallPricingModel)
    {P : Type _} [LinearOrder P]
    (policy : InitIncludePolicy) (r : PenRule) (start : Nat) (cfg : SegRuleConfig)
    (raw : List (Bar P)) {c L : Nat} (hL : 1 ≤ L)
    (hbound : c + L ≤ ((segmentBase policy r start cfg).build raw).seq.items.length)
    {K S S₀ τ₀ σ dt θMin : ℝ}
    (hK : 0 < K) (hS : 0 < S) (hS₀ : 0 < S₀) (hσ : 0 < σ) (hdt : 0 < dt) (hθ : 0 ≤ θMin)
    (hrem :
      0 < τ₀ - (((((segmentBase policy r start cfg).build raw).seq.items[c + L - 1]'(by omega)).source.last -
        (((segmentBase policy r start cfg).build raw).seq.items[c]'(by omega)).source.first : Nat) : ℝ) * dt)
    (hTheta :
      let dk : Nat :=
        (((segmentBase policy r start cfg).build raw).seq.items[c + L - 1]'(by omega)).source.last -
        (((segmentBase policy r start cfg).build raw).seq.items[c]'(by omega)).source.first
      ∀ τ, τ₀ - (dk : ℝ) * dt ≤ τ → τ ≤ τ₀ → θMin ≤ -M.theta K S τ σ) :
    let dk : Nat :=
      (((segmentBase policy r start cfg).build raw).seq.items[c + L - 1]'(by omega)).source.last -
      (((segmentBase policy r start cfg).build raw).seq.items[c]'(by omega)).source.first
    let τ₁ : ℝ := τ₀ - (dk : ℝ) * dt
    let minLoss : ℝ := ((3 * penRawStep r * L : Nat) : ℝ) * dt * θMin
    minLoss ≤ M.price K S τ₀ σ - M.price K S τ₁ σ ∧
    M.deltaEquivQty K S₀ τ₀ σ * minLoss ≤
      M.deltaEquivQty K S₀ τ₀ σ * (M.price K S τ₀ σ - M.price K S τ₁ σ) := by
  intro dk τ₁ minLoss
  have hspan := segmentBase_consecutive_span_lower_bound policy r start cfg raw hL hbound
  have hdk_ge : 3 * penRawStep r * L ≤ dk := by
    dsimp only [dk]; omega
  have hdk_real : ((3 * penRawStep r * L : Nat) : ℝ) ≤ (dk : ℝ) := Nat.cast_le.mpr hdk_ge
  have hdt_nonneg : 0 ≤ (dk : ℝ) * dt := mul_nonneg (Nat.cast_nonneg dk) (le_of_lt hdt)
  have hτ_le : τ₁ ≤ τ₀ := sub_le_self τ₀ hdt_nonneg
  have hτ₀_pos : 0 < τ₀ := lt_of_lt_of_le hrem hτ_le
  have hdecay := M.time_decay_lower hK hS hrem hτ_le hσ hθ hTheta
  have hdiff : τ₀ - τ₁ = (dk : ℝ) * dt := sub_sub_cancel τ₀ ((dk : ℝ) * dt)
  rw [hdiff] at hdecay
  have hmul_le : minLoss ≤ (dk : ℝ) * dt * θMin := by
    dsimp only [minLoss]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdk_real (le_of_lt hdt)) hθ
  have hsingle : minLoss ≤ M.price K S τ₀ σ - M.price K S τ₁ σ := le_trans hmul_le hdecay
  have hNpos : 0 < M.deltaEquivQty K S₀ τ₀ σ := by
    unfold CallPricingModel.deltaEquivQty
    exact one_div_pos.mpr (M.delta_bounds hK hS₀ hτ₀_pos hσ).1
  exact ⟨hsingle, mul_le_mul_of_nonneg_left hsingle (le_of_lt hNpos)⟩

/-- **G3 主定理二（等待确认的时间成本没有上界）**：
对三条主线笔规则与任意给定的时间成本预算 `B : ℝ`、每根 K 线时间步长 `dt > 0` 与最小衰减率 `θMin > 0`，
均存在仅产出 1 条基底段的原始 K 线列 `raw : List (Bar Nat)`，使得仅走完该单段所消耗的线性时间成本下界
`((s.source.last - s.source.first : Nat) : ℝ) * dt * θMin ≥ B`。 -/
theorem g3_confirm_delay_time_cost_unbounded (r : PenRule)
    (hr : r = oldPenRule ∨ r = newPenRule ∨ r = sixBarPenRule)
    {dt θMin : ℝ} (hdt : 0 < dt) (hθ : 0 < θMin) (B : ℝ) :
    ∃ (raw : List (Bar Nat)) (s : Seg Nat),
      ((segmentBase ⟨.up⟩ r 0 .main).build raw).seq.items = [s] ∧
      B ≤ ((s.source.last - s.source.first : Nat) : ℝ) * dt * θMin := by
  have hrate : 0 < dt * θMin := mul_pos hdt hθ
  obtain ⟨N, hN⟩ := exists_nat_gt (B / (dt * θMin))
  obtain ⟨raw, s, hitems, hspan⟩ := o1_unbounded_single_segment_raw r hr N
  refine ⟨raw, s, hitems, ?_⟩
  have hle_real : (N : ℝ) ≤ ((s.source.last - s.source.first : Nat) : ℝ) := Nat.cast_le.mpr hspan
  have h1 : B / (dt * θMin) < ((s.source.last - s.source.first : Nat) : ℝ) := lt_of_lt_of_le hN hle_real
  have h2 : B < ((s.source.last - s.source.first : Nat) : ℝ) * (dt * θMin) :=
    (div_lt_iff₀ hrate).mp h1
  rw [mul_assoc]
  exact le_of_lt h2

/-! ## G4：滚动时的希腊值变化（同一时刻 `Δ` 严格下降、`Ω` 严格上升、Δ 等值张数增加） -/

/-- **G4 主定理一（单步滚动希腊值变化）**：
两中枢满足 `relPos z₁.zZone z₂.zZone = .separatedUp` 且 `0 < z₁.zZone.hull.hi` 时，
按 R4 规则在**同一时刻**（同一标的价 `S > 0`、同一剩余期限 `τ > 0`、同一隐含波动率 `σ > 0`）
把看涨行权价自 `GG₁` 滚动至 `GG₂`：
1. 行权价严格上升：`GG₁ < GG₂`；
2. 滚动后单张 `Δ` 严格下降：`M.delta GG₂ S τ σ < M.delta GG₁ S τ σ`；
3. 滚动后有效杠杆 `Ω` 严格上升：`M.omega GG₁ S τ σ < M.omega GG₂ S τ σ`；
4. 维持 1 股正股 Δ 等值所需张数严格增加：`M.deltaEquivQty GG₁ S τ σ < M.deltaEquivQty GG₂ S τ σ`
   （若保持原张数 `N₁` 不变，滚动后实时组合 Δ 敞口严格跌破 `1`：`N₁ * M.delta GG₂ S τ σ < 1`）。 -/
theorem g4_roll_greeks_step (M : CallPricingModel)
    {z₁ z₂ : Center ℝ} (hsep : relPos z₁.zZone z₂.zZone = .separatedUp)
    {S τ σ : ℝ} (hGG₁ : 0 < z₁.zZone.hull.hi) (hS : 0 < S) (hτ : 0 < τ) (hσ : 0 < σ) :
    let GG₁ := z₁.zZone.hull.hi
    let GG₂ := z₂.zZone.hull.hi
    GG₁ < GG₂ ∧
    M.delta GG₂ S τ σ < M.delta GG₁ S τ σ ∧
    M.omega GG₁ S τ σ < M.omega GG₂ S τ σ ∧
    M.deltaEquivQty GG₁ S τ σ < M.deltaEquivQty GG₂ S τ σ ∧
    M.deltaEquivQty GG₁ S τ σ * M.delta GG₂ S τ σ < 1 := by
  intro GG₁ GG₂
  have hlt : GG₁ < GG₂ := r4_separatedUp_GG_strict_mono_step hsep
  have hGG₂ : 0 < GG₂ := lt_trans hGG₁ hlt
  have hd_lt : M.delta GG₂ S τ σ < M.delta GG₁ S τ σ :=
    M.delta_strictAnti_K hGG₁ hlt hS hτ hσ
  have hom_lt : M.omega GG₁ S τ σ < M.omega GG₂ S τ σ :=
    M.omega_strictMono_K hGG₁ hlt hS hτ hσ
  have hd1_pos : 0 < M.delta GG₁ S τ σ := (M.delta_bounds hGG₁ hS hτ hσ).1
  have hd2_pos : 0 < M.delta GG₂ S τ σ := (M.delta_bounds hGG₂ hS hτ hσ).1
  have hqty_lt : M.deltaEquivQty GG₁ S τ σ < M.deltaEquivQty GG₂ S τ σ := by
    unfold CallPricingModel.deltaEquivQty
    exact one_div_lt_one_div_of_lt hd2_pos hd_lt
  have hexp_lt : M.deltaEquivQty GG₁ S τ σ * M.delta GG₂ S τ σ < 1 := by
    unfold CallPricingModel.deltaEquivQty
    rw [one_div_mul_eq_div]
    exact (div_lt_one hd1_pos).mpr hd_lt
  exact ⟨hlt, hd_lt, hom_lt, hqty_lt, hexp_lt⟩

/-- **G4 主定理二（链式滚动希腊值单调性）**：
对任意连续若干个两两 `.separatedUp` 的正外缘中枢列 `zs`，在同一时刻 `(S, τ, σ)` 下，
按 R4 沿 `GG` 滚动时：
1. 单张 `Δ` 序列严格递减；
2. 有效杠杆 `Ω` 序列严格递增；
3. Δ 等值所需张数 `1 / Δ` 序列严格递增。 -/
theorem g4_roll_greeks_chain (M : CallPricingModel) (zs : List (Center ℝ))
    (hch : zs.IsChain (fun a b => relPos a.zZone b.zZone = .separatedUp))
    (hpos : ∀ z ∈ zs, 0 < z.zZone.hull.hi)
    {S τ σ : ℝ} (hS : 0 < S) (hτ : 0 < τ) (hσ : 0 < σ) :
    (zs.map fun z => M.delta z.zZone.hull.hi S τ σ).IsChain (· > ·) ∧
    (zs.map fun z => M.omega z.zZone.hull.hi S τ σ).IsChain (· < ·) ∧
    (zs.map fun z => M.deltaEquivQty z.zZone.hull.hi S τ σ).IsChain (· < ·) := by
  induction zs with
  | nil => simp
  | cons a tl ih =>
    cases tl with
    | nil => simp
    | cons b rest =>
      obtain ⟨hab, htail⟩ := List.isChain_cons_cons.mp hch
      have ha_pos : 0 < a.zZone.hull.hi := hpos a (by simp)
      have hstep := g4_roll_greeks_step M hab ha_pos hS hτ hσ
      have hrec := ih htail (fun z hz => hpos z (List.mem_cons_of_mem _ hz))
      refine ⟨List.isChain_cons_cons.mpr ⟨hstep.2.1, hrec.1⟩,
        List.isChain_cons_cons.mpr ⟨hstep.2.2.1, hrec.2.1⟩,
        List.isChain_cons_cons.mpr ⟨hstep.2.2.2.1, hrec.2.2⟩⟩

end

end ChanLab.Tower
