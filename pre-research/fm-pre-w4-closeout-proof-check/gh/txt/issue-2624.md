# issue-2624: [task] FM-40a M16a 证明：指数均线与 MACD 的精确核恒等式、零轴回拉界
URL: https://github.com/Newchanlun/NewChanlun/issues/2624

## BODY

Part of #2293

## 目标

总计划第 2.4 节把 M16a（`Chan/Proxy`，精确核）归 FM-40a。模块的声明在主干 `37cb70ab3d02c490e6c244e5d694de530c5bad6b` 的 `formal_math/Chan/Proxy/Ema.lean`、`Macd.lean`、`MaArea.lean` 三个文件里。本票把模块卡片与计划附录列的恒等式证出来，把见证入库。这些读数全部是代理读数（总计划第 1.5 节），本票不把任何一个定为力度的定义。

## 开工时核到的一件事：这个模块的声明不在声明锁里

主干 `37cb70ab3d` 的 `formal_math/statement-lock.json`（3664 条）里以 `Chan.Proxy.` 开头的键是 0 个；我用正则从上述三个文件取出的 35 个顶层声明名都不在锁里。`formal_math/verification/auditor/Auditor/EnvGates.lean` 第 33 行列的受锁前缀是 `Chan.Defs`、`Chan.Hypotheses`、`Chan.Audit.Literal`、`ChanChallenge`，没有 `Chan.Proxy`。`formal_math/verification/precheck/precheck.py` 第 28 至 32 行把 `Chan/Proxy/` 列在 `decl` 角色的可写路径里，`proof` 与 `audit` 角色不能改它。#2296 冻结收尾结论第一节列的冻结字节也不含 `Chan/Proxy/`。

本票的处置：照已入锁模块同样对待，只做第 7、8 步，不改 `Chan/Proxy/`；冻结陈述时把这三个文件的 SHA-256 一并记下，证明后核对它们没有变。是否把 `Chan.Proxy` 加进受锁前缀是闸门（`infra` 角色）的事，登记到 #2598，不在本票做。

## 待证清单

下列各项是目标，不是已证事实。来源：总计划第 2.4、2.5、5.2 节（本机 `/home/workspace/fm/FM-MASTER-PLAN-v2.md`，SHA-256 `051c25e62759ac4a01204dec6e3d054d334dd08cc717e677989e67e54c48447b`）；#2296 计划附录 r2（本机 `/home/workspace/fm/w2-2296-plan-appendix.md`，SHA-256 `881a1cc7673c7d9462ee6eb90cf8ab38b7f5e488a439140b05f2b5bff9633292`，该附录自述是规划稿，待证对象是目标，不是已证事实）。

1. 序列减去自己的指数均线，等于系数乘以该均线的增量，带窗口与播种条件（附录第六节；M16a 卡片）。
2. 四种柱和与四种变差的恒等式：红柱和、绿柱和、绝对值和、带号和分别等于系数乘以正变差、负变差、全变差、端点差（附录第六节；M16a 卡片）。两边各取哪条序列、窗口两端怎么对齐、播种条件是什么，立项时定陈述形状。
3. 零轴回拉界：`ZeroAxisBoundData.difWithinSeedBound` 与 `difWithinBound` 在各自前提下成立（附录第六节「零轴回拉界」；M16a 卡片「0 轴回拉引理」）。
4. 均线面积的两条已登记引理（附录第六节与第九节）。主干已证，见下一节，本票引用，不另证。
5. M16a 卡片另列的四项：同色柱组等于 DEA 的单调腿；核表示与常数 56；匀速路径的暂态公式；均线面积恒等式。立项时逐项定陈述形状，定不出来的在本票登记为未决并写明缺什么。
6. 见证与反例（M16a 卡片）：红柱和与带号和判定相反的路径；跨周期等价说法的反例（`063:24` 一类说法归审计线 B 组的，只在本票给代数见证，登记归审计票）。

M16a 卡片的工程约定：12、26、9 只出现在符号恒等式里；判例用小参数配 `decide` 或 `norm_num`。

## 主干现状（`37cb70ab3d`，2026-12-08 检索）

- `formal_math/Chan/Proofs/DivergenceCloseout.lean` 有 `maAvgForce_eq_abs_signed_of_sameSide`（第 45 行）与 `maSignedArea_eq_endpointDiff`（第 84 行）。
- `formal_math/ChanTest/Closeout2322Regressions.lean` 有具体输入上的回归 `w1`（第 64 行，`emaSeq` 三种播种）、`w2`（68，零轴界的数据）、`w3`（71，`macdSeq`）、`w4`（74，反向窗口）、`w5`（77，均线力度两种读数）。
- 用文件检索 `Chan/Proofs`、`ChanTest`、`Chan/Audit`、`ChanExplore`、`ChanDyn`，引用 `Chan.Proxy` 声明的只有上面两个文件。立项时逐项对照主干，检索不替代那一步。

## 依赖

总计划第 5.2 节：FM-40a 依赖 FM-13（#2591），已关闭。

## 做法

本票承接八步（总计划第 3.3 节）里的第 7、8 步，不改 `Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Proxy/`。走法沿用 W3（#2590 至 #2593、#2596）：

1. **立项。** 主控把待证清单每一项写成 Lean 陈述（`theorem … := by sorry`，本机过类型检查），贴在本票评论里。与主干已有定理同题的，直接引用主干定理，不另证。
2. **反例先行（总计划第 3.5 节）。** 非作者对每条陈述做有界穷举找反例、跑平凡战术探针、读陈述；穷举域要包含字段乱填但仍合法的输入。阻断清单封闭：有反例、前提不可满足、与票面对应项的意思不符、类型检查不过。搜到反例的陈述退回第 1 步，反例入 `ChanTest/`。
3. **冻结陈述。** 过了第 2 步的陈述文件进只放冻结件的孤立分支，SHA-256 贴在本票评论里。此后证不出不改陈述，交不可证报告（总计划第 3.8 节的模板）。
4. **证明。** 三级阶梯（用户 2026-12-07 在 W3 线程选定）：第一级 Mac 上 `gemini-4-neon`（`thought_level` 取 `high`）把冻结陈述跑一遍；第二级 Mac 上 `gpt-6.2-astra`（`reasoningEffort` 取 `xhigh`）只跑第一级失败的；第三级主控在本机串行；仍证不出交不可证报告。每一级至多试两次。各级尝试数与通过数记在本票。
5. **证明后审计。** 主控用脚本比对入库定理的签名与冻结件，本机编译，查 `#print axioms` 与禁用构造。
6. 证明进 `formal_math/Chan/Proofs/`，见证与反例进 `formal_math/ChanTest/`，分支角色 `proof`。发现受锁声明本身有问题时不改声明，在本票登记；确需新增受锁声明时从八步的第 1 步走，只增不改，开 `decl` 角色的 PR 之前在本票留评论。

## 验收

- 待证清单每一项有结论：定理（全限定名）、反例（内核见证），或未决（附不可证报告）。
- 入库 PR 的七步闸门通过；零 `sorry`、零 `native_decide`、零自定义公理。
- 非作者独立核验给出绑定 `head_sha`、`base_sha`、`base_branch` 与 `git patch-id --stable` 的 `PASS` 或 `PASS+NOTES` 后，由主控按 `.agents/playbooks/shipping.md` 合入。
- 各级尝试数与通过数贴在本票。
- 关票前发结论对账评论（起草、非作者核对、发布）。
- 需要动 `formalization.yaml` 或 `HISTORY.md` 的登记，由 `decl` 角色的收尾 PR 做，同批的票合成一批。


## COMMENTS

### Comment 1 | https://github.com/Newchanlun/NewChanlun/issues/2624#issuecomment-7501481584 | 2026-12-08T01:07:19Z | xy7365527-lang
## 立项：陈述草稿（62 条）

主控起草，基线主干 `37cb70ab3d02c490e6c244e5d694de530c5bad6b`，本机断网沙箱里 `lake env lean` 过类型检查（证明体是 `sorry` 占位）。文件名 `Fm40aStmts.lean`，SHA-256 `811566176cfe6fca7b1d73b04f1bdb6c18ea05c806bc63cc7ccbebf4966ed793`（对下面代码块的内容，结尾一个换行）。这是草稿，等反例先行之后才冻结。

对应票面待证清单：第一节对第 1 项与第 5 项的核表示、匀速路径暂态；第二节与第三节对第 2 项（柱取 `macdSeq` 的 `hist`，变差取 `dea`，系数是信号周期减一；窗口是柱从 `s + 1` 到 `e`、DEA 从 `s` 到 `e`）与第 5 项的同色柱组；第四节对第 5 项的常数 56（写成匀加速路径上定态播种时的精确读数，另给匀速路径上 DIF 的定态读数）；第五节对第 3 项；第六节是均线面积的几条补充（票面第 4 项的两条引理主干已有，不重列）；第七节对第 6 项的跨周期说法。

基线上 `Chan/Proxy/` 三个文件的 SHA-256（这个模块不在声明锁里，见票面）：`Ema.lean` `2b7a742c10651504540ed9a5230c26c6c9d914a94aa5a597deeaeed0a09bc1fd`，`Macd.lean` `b60ddb55cc8137b770580a564622eb34c6c4dfc57fdd1ed8932efb914c5d10ec`，`MaArea.lean` `e4ed632a080a6b0cd51f8423a8df3c9d359c9ca692fde7ee5faeaef1f3d8e23f`。

起草时用有理数脚本抽查过的几项（玩具读数，不是证明）：匀速路径暂态式、核表示、匀速与匀加速定态读数（三组周期）、柱高与 DEA 增量的关系（50 组随机参数与播种）、零轴界（3000 组随机输入，三种播种，无违反）、DIF 核在滞后 0 至 8 非负、9 至 199 非正。

```lean
module

public import Chan.Proxy.Ema
public import Chan.Proxy.Macd
public import Chan.Proxy.MaArea
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace Chan.Proofs.ProxyKernel

open Chan.Proxy

/-! ## 辅助定义 -/

/-- 周期 `N` 的指数均线的滞后系数 `(N - 1) / 2`。 -/
def lag (N : ℕ+) : ℚ := ((N.val : ℚ) - 1) / 2

/-- 标准 DIF 的价格核在滞后 `j` 处的系数。 -/
def difKernel (j : ℕ) : ℚ :=
  (1 - ZeroAxisBoundData.q12) * ZeroAxisBoundData.q12 ^ j -
    (1 - ZeroAxisBoundData.q26) * ZeroAxisBoundData.q26 ^ j

/-- 细周期上的两条价格路径：只在时刻 2 不同，奇数时刻（粗周期的收盘采样点）处处相同。 -/
def fineA : ℕ → ℚ := fun _ => 0

/-- 见 `fineA`。 -/
def fineB : ℕ → ℚ := fun t => if t = 2 then 1 else 0

/-! ## 一、指数均线：残差等于系数乘增量 -/

theorem ofPeriod_alpha (N : ℕ+) (seed : EmaSeed) :
    (EmaParams.ofPeriod N seed).alpha = 2 / ((N.val : ℚ) + 1) := by sorry

theorem one_sub_ofPeriod_alpha (N : ℕ+) (seed : EmaSeed) :
    1 - (EmaParams.ofPeriod N seed).alpha = emaDecay N := by sorry

theorem ema_residual_succ (p : EmaParams) (price : ℕ → ℚ) (t : ℕ) :
    p.alpha * (price (t + 1) - emaSeq p price (t + 1)) =
      (1 - p.alpha) * (emaSeq p price (t + 1) - emaSeq p price t) := by sorry

theorem ema_residual_succ_period (N : ℕ+) (seed : EmaSeed) (price : ℕ → ℚ) (t : ℕ) :
    price (t + 1) - emaSeq (EmaParams.ofPeriod N seed) price (t + 1) =
      lag N * (emaSeq (EmaParams.ofPeriod N seed) price (t + 1) -
        emaSeq (EmaParams.ofPeriod N seed) price t) := by sorry

theorem ema_residual_zero_firstValue (p : EmaParams) (price : ℕ → ℚ)
    (h : p.seed = .firstValue) : price 0 - emaSeq p price 0 = 0 := by sorry

theorem ema_residual_zero_priorState (p : EmaParams) (price : ℕ → ℚ) (pre : ℚ)
    (h : p.seed = .priorState pre) :
    p.alpha * (price 0 - emaSeq p price 0) = (1 - p.alpha) * (emaSeq p price 0 - pre) := by sorry

theorem emaSeq_kernel (p : EmaParams) (price : ℕ → ℚ) (t : ℕ) :
    emaSeq p price t = (1 - p.alpha) ^ t * p.init (price 0) +
      p.alpha * ∑ i ∈ Finset.range t, (1 - p.alpha) ^ i * price (t - i) := by sorry

theorem emaSeq_mem_band (p : EmaParams) (price : ℕ → ℚ) (t : ℕ) (lo hi : ℚ)
    (h0 : lo ≤ p.init (price 0) ∧ p.init (price 0) ≤ hi)
    (h : ∀ k, 1 ≤ k → k ≤ t → lo ≤ price k ∧ price k ≤ hi) :
    lo ≤ emaSeq p price t ∧ emaSeq p price t ≤ hi := by sorry

theorem emaSeq_const (p : EmaParams) (c : ℚ) (t : ℕ) (h : p.seed = .firstValue) :
    emaSeq p (fun _ => c) t = c := by sorry

theorem emaSeq_add_const (p : EmaParams) (price : ℕ → ℚ) (c : ℚ) (t : ℕ)
    (h : p.seed = .firstValue) :
    emaSeq p (fun k => price k + c) t = emaSeq p price t + c := by sorry

theorem emaSeq_mul_const (p : EmaParams) (price : ℕ → ℚ) (c : ℚ) (t : ℕ)
    (h : p.seed = .firstValue) :
    emaSeq p (fun k => c * price k) t = c * emaSeq p price t := by sorry

theorem emaSeq_linear_firstValue (p : EmaParams) (a v : ℚ) (t : ℕ) (h : p.seed = .firstValue) :
    p.alpha * emaSeq p (fun k : ℕ => a + v * (k : ℚ)) t =
      p.alpha * (a + v * (t : ℚ)) - v * (1 - p.alpha) * (1 - (1 - p.alpha) ^ t) := by sorry

theorem emaSeq_linear_steady (p : EmaParams) (a v : ℚ) (t : ℕ)
    (h : p.seed = .priorState (a - v / p.alpha)) :
    p.alpha * emaSeq p (fun k : ℕ => a + v * (k : ℚ)) t =
      p.alpha * (a + v * (t : ℚ)) - v * (1 - p.alpha) := by sorry

/-! ## 二、柱和与变差 -/

theorem posSum_nonneg (bars : ℕ → ℚ) (s e : ℕ) : 0 ≤ posSum bars s e := by sorry

theorem negSum_nonneg (bars : ℕ → ℚ) (s e : ℕ) : 0 ≤ negSum bars s e := by sorry

theorem posSum_sub_negSum (bars : ℕ → ℚ) (s e : ℕ) :
    posSum bars s e - negSum bars s e = signedSum bars s e := by sorry

theorem posSum_add_negSum (bars : ℕ → ℚ) (s e : ℕ) :
    posSum bars s e + negSum bars s e = absSum bars s e := by sorry

theorem signedSum_append (bars : ℕ → ℚ) (s m e : ℕ) (hs : s ≤ m + 1) (he : m ≤ e) :
    signedSum bars s m + signedSum bars (m + 1) e = signedSum bars s e := by sorry

theorem posVar_nonneg (x : ℕ → ℚ) (s e : ℕ) : 0 ≤ posVar x s e := by sorry

theorem negVar_nonneg (x : ℕ → ℚ) (s e : ℕ) : 0 ≤ negVar x s e := by sorry

theorem posVar_append (x : ℕ → ℚ) (s m e : ℕ) (hs : s ≤ m) (he : m ≤ e) :
    posVar x s m + posVar x m e = posVar x s e := by sorry

theorem posVar_sub_negVar (x : ℕ → ℚ) (s e : ℕ) :
    posVar x s e - negVar x s e = endpointDiff x s e := by sorry

theorem abs_endpointDiff_le_totalVar (x : ℕ → ℚ) (s e : ℕ) :
    |endpointDiff x s e| ≤ totalVar x s e := by sorry

theorem endpointDiff_le_posVar (x : ℕ → ℚ) (s e : ℕ) : endpointDiff x s e ≤ posVar x s e := by
  sorry

theorem posVar_eq_endpointDiff_of_monotone (x : ℕ → ℚ) (s e : ℕ)
    (h : ∀ t, s ≤ t → t < e → x t ≤ x (t + 1)) :
    posVar x s e = endpointDiff x s e ∧ negVar x s e = 0 := by sorry

theorem posVar_eq_posSum_diff (x : ℕ → ℚ) (s e : ℕ) :
    posVar x s e = posSum (fun t => x t - x (t - 1)) (s + 1) e := by sorry

theorem negVar_eq_negSum_diff (x : ℕ → ℚ) (s e : ℕ) :
    negVar x s e = negSum (fun t => x t - x (t - 1)) (s + 1) e := by sorry

theorem totalVar_eq_absSum_diff (x : ℕ → ℚ) (s e : ℕ) :
    totalVar x s e = absSum (fun t => x t - x (t - 1)) (s + 1) e := by sorry

theorem endpointDiff_eq_signedSum_diff (x : ℕ → ℚ) (s e : ℕ) :
    endpointDiff x s e = signedSum (fun t => x t - x (t - 1)) (s + 1) e := by sorry

/-! ## 三、MACD：柱高等于系数乘 DEA 的增量 -/

theorem macdSeq_dif (p : MacdParams) (price : ℕ → ℚ) (t : ℕ) :
    (macdSeq p price t).dif =
      emaSeq (EmaParams.ofPeriod p.fast p.fastSeed) price t -
        emaSeq (EmaParams.ofPeriod p.slow p.slowSeed) price t := by sorry

theorem macdSeq_dea (p : MacdParams) (price : ℕ → ℚ) (t : ℕ) :
    (macdSeq p price t).dea =
      emaSeq (EmaParams.ofPeriod p.signal p.sigSeed) (fun k => (macdSeq p price k).dif) t := by
  sorry

theorem macdSeq_hist (p : MacdParams) (price : ℕ → ℚ) (t : ℕ) :
    (macdSeq p price t).hist = 2 * ((macdSeq p price t).dif - (macdSeq p price t).dea) := by sorry

theorem macdSeq_dif_succ (p : MacdParams) (price : ℕ → ℚ) (t : ℕ) :
    (macdSeq p price (t + 1)).dif =
      lag p.slow * (emaSeq (EmaParams.ofPeriod p.slow p.slowSeed) price (t + 1) -
          emaSeq (EmaParams.ofPeriod p.slow p.slowSeed) price t) -
        lag p.fast * (emaSeq (EmaParams.ofPeriod p.fast p.fastSeed) price (t + 1) -
          emaSeq (EmaParams.ofPeriod p.fast p.fastSeed) price t) := by sorry

theorem macdSeq_hist_succ (p : MacdParams) (price : ℕ → ℚ) (t : ℕ) :
    (macdSeq p price (t + 1)).hist =
      ((p.signal.val : ℚ) - 1) * ((macdSeq p price (t + 1)).dea - (macdSeq p price t).dea) := by
  sorry

theorem macdSeq_hist_zero_firstValue (p : MacdParams) (price : ℕ → ℚ)
    (h : p.sigSeed = .firstValue) : (macdSeq p price 0).hist = 0 := by sorry

theorem macdSeq_hist_pos_iff (p : MacdParams) (price : ℕ → ℚ) (t : ℕ) (h : 1 < p.signal) :
    0 < (macdSeq p price (t + 1)).hist ↔
      (macdSeq p price t).dea < (macdSeq p price (t + 1)).dea := by sorry

theorem macdSeq_hist_neg_iff (p : MacdParams) (price : ℕ → ℚ) (t : ℕ) (h : 1 < p.signal) :
    (macdSeq p price (t + 1)).hist < 0 ↔
      (macdSeq p price (t + 1)).dea < (macdSeq p price t).dea := by sorry

theorem macdSeq_hist_eq_zero_of_signal_one (p : MacdParams) (price : ℕ → ℚ) (t : ℕ)
    (h : p.signal = 1) : (macdSeq p price (t + 1)).hist = 0 := by sorry

theorem macd_posSum_eq (p : MacdParams) (price : ℕ → ℚ) (s e : ℕ) :
    posSum (fun t => (macdSeq p price t).hist) (s + 1) e =
      ((p.signal.val : ℚ) - 1) * posVar (fun t => (macdSeq p price t).dea) s e := by sorry

theorem macd_negSum_eq (p : MacdParams) (price : ℕ → ℚ) (s e : ℕ) :
    negSum (fun t => (macdSeq p price t).hist) (s + 1) e =
      ((p.signal.val : ℚ) - 1) * negVar (fun t => (macdSeq p price t).dea) s e := by sorry

theorem macd_absSum_eq (p : MacdParams) (price : ℕ → ℚ) (s e : ℕ) :
    absSum (fun t => (macdSeq p price t).hist) (s + 1) e =
      ((p.signal.val : ℚ) - 1) * totalVar (fun t => (macdSeq p price t).dea) s e := by sorry

theorem macd_signedSum_eq (p : MacdParams) (price : ℕ → ℚ) (s e : ℕ) :
    signedSum (fun t => (macdSeq p price t).hist) (s + 1) e =
      ((p.signal.val : ℚ) - 1) * endpointDiff (fun t => (macdSeq p price t).dea) s e := by sorry

/-! ## 四、匀速与匀加速路径上的定态读数 -/

theorem macd_dif_linear_steady (fast slow signal : ℕ+) (h : fast < slow) (sig : EmaSeed)
    (v : ℚ) (t : ℕ) :
    (macdSeq ⟨fast, slow, signal, h, .priorState (-v - v * lag fast),
        .priorState (-v - v * lag slow), sig⟩ (fun k : ℕ => v * (k : ℚ)) t).dif =
      v * (lag slow - lag fast) := by sorry

theorem macd_hist_quadratic_steady (fast slow signal : ℕ+) (h : fast < slow) (c : ℚ) (t : ℕ) :
    let st : ℕ+ → ℚ := fun N => c + 2 * c * lag N + c * lag N * (1 + 2 * lag N)
    let g : ℚ := 2 * c * (lag slow - lag fast)
    (macdSeq ⟨fast, slow, signal, h, .priorState (st fast), .priorState (st slow),
        .priorState (st fast - st slow - lag signal * g)⟩ (fun k : ℕ => c * (k : ℚ) ^ 2) t).hist =
      ((signal.val : ℚ) - 1) * ((slow.val : ℚ) - (fast.val : ℚ)) * c := by sorry

theorem macd_standard_gain :
    2 * lag 9 * (lag 26 - lag 12) = 56 ∧ lag 9 * (lag 26 - lag 12) = 28 ∧
      lag 26 - lag 12 = 7 := by sorry

/-! ## 五、零轴回拉界 -/

theorem difKernel_nonneg_of_lt_nine (j : ℕ) (h : j < 9) : 0 ≤ difKernel j := by sorry

theorem difKernel_nonpos_of_nine_le (j : ℕ) (h : 9 ≤ j) : difKernel j ≤ 0 := by sorry

theorem coefA_eq_kernel_sum :
    ZeroAxisBoundData.coefA = ∑ j ∈ Finset.range 9, difKernel j := by sorry

theorem coefA_pos : 0 < ZeroAxisBoundData.coefA := by sorry

theorem delta_nonneg (d : ZeroAxisBoundData) : 0 ≤ d.delta := by sorry

theorem seedWithinDelta_firstValue_delta (d : ZeroAxisBoundData) :
    d.SeedWithinDelta .firstValue d.delta := by sorry

theorem delta_le_of_seedWithinDelta (d : ZeroAxisBoundData) (δ : ℚ)
    (h : d.SeedWithinDelta .firstValue δ) : d.delta ≤ δ := by sorry

theorem bound_mono (d : ZeroAxisBoundData) (δ δ' : ℚ) (h : δ ≤ δ') : d.bound δ ≤ d.bound δ' := by
  sorry

theorem abs_dif_le_bound (d : ZeroAxisBoundData) (seed : EmaSeed) (δ : ℚ)
    (h : d.SeedWithinDelta seed δ) : |d.dif seed| ≤ d.bound δ := by sorry

theorem difWithinSeedBound_iff (d : ZeroAxisBoundData) (seed : EmaSeed) (δ : ℚ) :
    d.difWithinSeedBound seed δ ↔ d.SeedWithinDelta seed δ := by sorry

theorem difWithinBound_holds (d : ZeroAxisBoundData) : d.difWithinBound := by sorry

/-! ## 六、均线面积 -/

theorem maSignedArea_eq_signedSum (fast slow : ℕ → ℚ) (s e : ℕ) :
    maSignedArea fast slow s e = signedSum (fun t => fast t - slow t) s e := by sorry

theorem maPosArea_sub_maNegArea (fast slow : ℕ → ℚ) (s e : ℕ) :
    maPosArea fast slow s e - maNegArea fast slow s e = maSignedArea fast slow s e := by sorry

theorem maAvgForce_nonneg (fast slow : ℕ → ℚ) (s e : ℕ) (h : s ≤ e) :
    0 ≤ maAvgForce fast slow s e h := by sorry

theorem abs_maSignedAvgForce_le_maAvgForce (fast slow : ℕ → ℚ) (s e : ℕ) (h : s ≤ e) :
    |maSignedAvgForce fast slow s e h| ≤ maAvgForce fast slow s e h := by sorry

/-! ## 七、细周期上调参数读不出粗周期的图 -/

theorem fine_paths_agree_on_coarse_samples : ∀ t : ℕ, fineA (2 * t + 1) = fineB (2 * t + 1) := by
  sorry

theorem fine_ema_separates (p : EmaParams) (h : p.alpha < 1) :
    emaSeq p fineA 3 ≠ emaSeq p fineB 3 := by sorry

end Chan.Proofs.ProxyKernel
```


### Comment 2 | https://github.com/Newchanlun/NewChanlun/issues/2624#issuecomment-7501482471 | 2026-12-08T01:07:22Z | xy7365527-lang
## 立项：判例草稿（3 条）

主控起草，同一基线。文件名 `Fm40aWitnesses.lean`，SHA-256 `36bc37b403b2ab9525690e36704ce0ef8ea7a303328fbc2c1b8152ee54ce8bad`（对下面代码块的内容，结尾一个换行）。3 条在本机把 `sorry` 换成 `decide +kernel` 后都编过。数字是构造的。

```lean
module

public import Chan.Proxy.Macd

@[expose] public section

namespace ChanTest.ProxyKernelWitnesses

open Chan.Proxy

/-- 把有限表读成序列，表外取零。 -/
def seqOf (l : List ℚ) : ℕ → ℚ := fun t => l.getD t 0

/-! ## 红柱和与带号和给出相反的强弱次序 -/

def barsA : ℕ → ℚ := seqOf [3, -5, 3]

def barsB : ℕ → ℚ := seqOf [2, 0, 2]

theorem red_sum_vs_signed_sum_opposite :
    [posSum barsA 0 2, posSum barsB 0 2, signedSum barsA 0 2, signedSum barsB 0 2] =
      [6, 4, 1, 4] := by sorry

/-! ## 四种柱和与四种变差在一条具体路径上的读数 -/

def pathX : ℕ → ℚ := seqOf [0, 3, 1, 4, 4, 2]

theorem variations_on_pathX :
    [posVar pathX 0 5, negVar pathX 0 5, totalVar pathX 0 5, endpointDiff pathX 0 5] =
      [6, 4, 10, 2] := by sorry

/-! ## 小参数 MACD：柱高等于信号周期减一乘以 DEA 的增量 -/

def smallMacd : MacdParams := MacdParams.firstValue 1 3 3 (by decide)

def pathY : ℕ → ℚ := seqOf [10, 14, 12, 18]

theorem small_macd_hist_is_scaled_dea_step :
    (List.range 3).map (fun t => (macdSeq smallMacd pathY (t + 1)).hist) =
      (List.range 3).map (fun t =>
        2 * ((macdSeq smallMacd pathY (t + 1)).dea - (macdSeq smallMacd pathY t).dea)) := by sorry

end ChanTest.ProxyKernelWitnesses
```


### Comment 3 | https://github.com/Newchanlun/NewChanlun/issues/2624#issuecomment-7501483343 | 2026-12-08T01:07:25Z | xy7365527-lang
## 反例先行任务书（派 Mac，`gpt-6.2-astra`，`reasoningEffort` 取 `xhigh`）

以下是任务书原文，贴在这里备查。

你是 #2624（FM-40a）的非作者核验工位。本任务只做「反例先行」（缠论形式化总计划第 3.5 节）：对主控写的 Lean 陈述草稿逐条找反例、查是否空洞。不写入库证明。

## 对象

- 仓库 `Newchanlun/NewChanlun`，票 https://github.com/Newchanlun/NewChanlun/issues/2624 （先读票面的「待证清单」与「主干现状」）。
- 陈述草稿在该票评论 https://github.com/Newchanlun/NewChanlun/issues/2624#issuecomment-7501481584 的 Lean 代码块里，62 条 `theorem`，证明体是 `sorry` 占位。取法：`gh api repos/Newchanlun/NewChanlun/issues/comments/7501481584 -q .body`，截出 ```lean 与结尾 ``` 之间的内容存成 `Fm40aStmts.lean`。它的 SHA-256 应为 `811566176cfe6fca7b1d73b04f1bdb6c18ea05c806bc63cc7ccbebf4966ed793`；对不上先检查行尾换行，仍对不上就停下报告。
- 判例草稿在评论 https://github.com/Newchanlun/NewChanlun/issues/2624#issuecomment-7501482471 的 Lean 代码块里，3 条，文件名 `Fm40aWitnesses.lean`，SHA-256 `36bc37b403b2ab9525690e36704ce0ef8ea7a303328fbc2c1b8152ee54ce8bad`，取法同上（评论号 7501482471）。对判例只做两件事：把 `sorry` 换成 `decide +kernel` 看能否编过；读它是否说明了注释所称的现象。
- 基线：主干 `37cb70ab3d02c490e6c244e5d694de530c5bad6b` 的 `formal_math/`。草稿在这个基线上已过类型检查（`lake env lean`）。

## 对每条 theorem 做三件事

1. **有界穷举找反例。** 这个模块的对象是 `ℕ → ℚ` 上的序列与有理参数，穷举改为有界枚举加随机抽查：序列取长度至少到 6、取值在小整数格上的有限表（表外取零或取常数两种延拓都试），窗口端点 `s`、`e` 取 0 到 7 的全部组合（含 `s > e` 的倒窗与 `s = e`），周期取 1 到 5 的全部组合，三种播种都要跑；可以用任务目录里的有理数脚本做大批量检查，但每条陈述至少有一组读数是在 Lean 里用 `decide +kernel` 或 `norm_num` 核出来的， 在界内枚举全部输入，检查陈述的可判定版本（`decide`，或任务目录里的 `#eval` 枚举器）。带函数参数或类型类实例参数的陈述，手工构造至少两个实例检验。枚举界与检查过的输入个数写进报告。穷举域必须包含「字段乱填但仍合法」的输入：周期等于 1（平滑系数为 1）；`atZero`、`priorState` 播种取离群值；倒窗与空窗；`ZeroAxisBoundData` 里 `oldCount = 0`、`R = 0`、`n` 恰为 9、旧价远离价带、`atZero` 播种且 `oldCount = 0`（此时 `SeedWithinDelta` 应为假）；对带「播种为首值」这类前提的陈述，另外检查换成其余两种播种时是否仍成立（仍成立的记为观察「前提可去」，不成立的给出分离例）。
2. **平凡战术探针。** 依次单独试 `rfl`、`decide`、`simp`、`omega`、`grind`、`aesop`，记录哪一个一步证完。被一步证完不等于陈述有问题；你要判断它是否空洞（前提不可满足、结论恒真、量词次序使其平凡）。
3. **读陈述本身。** 前提是否可满足（给一个满足全部前提的具体实例）；是否漏前提；方向是否写反；与票面待证清单第几项对应；与主干已有定理是否同题（同题的给出主干定理的全限定名，并用 `#check` 核过）。

另外核四件事，结论写进「观察」：(1) 第五节 `abs_dif_le_bound` 是本票最难的一条，请给出纸面证明思路或指出它在哪类输入上可能失败（`atZero` 播种时零时刻价格不进均线、`oldCount = 0` 时首价既是播种又在价带内，这两处要专门算）；(2) 第四节两条定态读数的播种值是否算对（手算或脚本核对三组周期）；(3) 票面待证清单第 5 项的四个小项，草稿各自覆盖到什么程度，还缺什么；(4) 草稿与主干 `Chan.Proofs.DivergenceCloseout` 里已有的定理有没有同题的。

## 环境与纪律（照做）

- 你在 Mac（Apple Silicon）上。Mac 主检出 `/Users/silencehan/Projects/NewChanlun` 与 `/Users/silencehan/.sandcastle-host/acceptance-2104.0P7t5f/worker-env-fix` 只读，不得修改、不得在其中 `git fetch` 或建工作树。共享依赖缓存 `/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages` 与只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 不得写入、不得改权限。严禁从源码编译 Mathlib；看到 Lake 开始编译 Mathlib 立刻中止并报告。严禁触碰仓库里的旧目录 `formal/`。
- 先 `df -h` 看空间并写进报告。任务目录：`/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm40a`（目录名必须以 `fm-pre-` 开头），只放报告、脚本、日志与陈述文件；外置盘空间紧，源码解包目录与构建产物放 OrbStack 原生文件系统（Linux 里的 `/var/tmp` 之类），用完删除。源码取法：`gh api repos/Newchanlun/NewChanlun/tarball/37cb70ab3d02c490e6c244e5d694de530c5bad6b > src.tar.gz` 后解包，只用其中的 `formal_math/` 与 `scripts/fm_env.sh`。
- 编译在 OrbStack 的 Linux 里用 Lean 4.36.0。依赖用只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0`，以只读方式挂给本任务的 `formal_math/.lake/packages`（只读绑定或只读链接），不拷独占副本；Lake 若因此要写依赖目录，停止并报告，不改金源权限。做法细节见该提交 `formal_math/verification/runner/README.md` 里讲 Mac 依赖副本的一节。本任务不跑七步闸门。
- 每完成一条陈述的检查就把结论追加进任务目录的 `REPORT.md`，不要攒到最后。
- 每条 shell 命令保持短、单一用途；多行脚本先写成文件再运行；命令里不写 `rm -rf` 指向本任务目录以外的路径。后台任务没有结束之前不结束回合。
- 禁用 `native_decide`、`axiom`、`unsafe`、`implemented_by`。探索用的 `#eval` 与 `sorry` 只出现在任务目录的草稿里。
- 不要向主控提问后等待；拿不准的地方照你的判断做，在报告的「观察」一节写明。
- 只做核验：不推任何业务分支，不开 PR，不评论或改动任何 issue 与 PR。唯一允许的推送是收尾时运行 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-pre-w4-cex-fm40a"`，把任务目录同步到 `wip/fm-pre-research-mirror` 分支，并回报新提交的 SHA。
- 所有输出用简体中文，不用破折号，不用装饰性表情符号，不打印任何凭据。

## 交付

任务目录里的 `REPORT.md`，结构固定：

1. 环境一节：Lean 版本、依赖用的哪种方式、陈述文件的 SHA-256 核对结果、磁盘读数。
2. 逐条表：`名字 | 穷举（无反例 / 有反例 / 未检，附枚举界与输入个数）| 探针（被哪个战术一步证完，或都不行）| 判断（可冻结 / 须改 / 须删）| 一句说明`。
3. 须改与须删各条的细节：反例给可直接编译的 Lean 片段（用 `decide`）；须改的给改后的完整签名，并自己过类型检查。
4. 遗漏：票面「待证清单」里有、草稿没有覆盖的项。
5. 观察：阻断清单之外的发现（含与主干同题的定理名）。

阻断清单是封闭的，只有这四种情形把一条陈述判为不能冻结：(a) 有反例；(b) 前提不可满足；(c) 与票面对应项的意思不符；(d) 类型检查不过。其余一律记为观察。

回复正文里直接写出：逐条表的统计（可冻结、须改、须删各几条）、每条须改或须删陈述的名字与完整的替换签名、与主干同题的定理清单、遗漏项、镜像提交 SHA。不要只写「见报告」，主控跨机读不到 Mac 的路径。最后一行写 `RESULT: <可冻结数>/<总数>，镜像 <SHA>`。


### Comment 4 | https://github.com/Newchanlun/NewChanlun/issues/2624#issuecomment-7501873518 | 2026-12-08T01:25:12Z | xy7365527-lang
反例先行结论与冻结（2026-12-08，W4 主控 Claude Fable 5.2）。

- 非作者核验（Mac `gpt-6.2-astra` `xhigh`）：62 条全部可冻结，须改 0、须删 0；3 条判例过 `decide +kernel`。零轴界 `abs_dif_le_bound` 保留现签名，在 494,595 组输入上无反例；`atZero` 分支的 `0 < oldCount` 不能删，有内核反例。报告在 `wip/fm-pre-research-mirror` 提交 `3467efa24f37c5776632586142e5e44d770cdb84` 的 `pre-research/fm-pre-w4-cex-fm40a/REPORT.md`。
- 冻结件在孤立分支 `pack/w4-stmts` 提交 `2128f2267a8d7f89f070e3595f865651ce8cd38b`：`Fm40aFrozen.lean` SHA-256 `811566176cfe6fca7b1d73b04f1bdb6c18ea05c806bc63cc7ccbebf4966ed793`（与原草稿逐字节相同），`Fm40aWitnesses.lean` SHA-256 `ad8f1cb616fd8a70e04f0be3cd3402cc8c6ccad11121ca7bd2114bd8bccb3337`（只改了一处节标题：原写「四种柱和与四种变差」，判例实际只核四种变差）。此后证不出不改陈述，交不可证报告。
- `Chan/Proxy/` 三文件不在声明锁（已记 #2598），本票照受锁模块对待。冻结时主干 `37cb70ab3d` 上的 SHA-256：`Ema.lean` `2b7a742c10651504540ed9a5230c26c6c9d914a94aa5a597deeaeed0a09bc1fd`，`MaArea.lean` `e4ed632a080a6b0cd51f8423a8df3c9d359c9ca692fde7ee5faeaef1f3d8e23f`，`Macd.lean` `b60ddb55cc8137b770580a564622eb34c6c4dfc57fdd1ed8932efb914c5d10ec`。
- 核验方列的覆盖差额，不在本次冻结，另起一轮补充陈述（起草外派，再过反例先行）：同色柱组的整组陈述与平柱是否切组；一般价格路径上倍柱作用于二阶差分的复合核与播种边界项（56 那条）；首播 DIF、DEA 与柱的完整匀速暂态；跨周期分离与强弱反转判例改用价格路径见证（核验方已给两组）。均线面积两条恒等式由主干 `Chan.Proofs.DivergenceCloseout` 的同题定理覆盖，不另证。


### Comment 5 | https://github.com/Newchanlun/NewChanlun/issues/2624#issuecomment-7502532111 | 2026-12-08T01:53:19Z | xy7365527-lang
证明阶梯第一级读数与证明后审计（2026-12-08，W4 主控 Claude Fable 5.2）。

- 第一级（Mac `gemini-4-neon`，`thought_level` 取 `high`）：62 条证出 62 条（54 条第一轮，8 条第二轮），3 条判例全过 `decide +kernel`；第二、三级不需要。零轴界 `abs_dif_le_bound` 证明 127 行。工位回报全包 `lake build --wfail` 退出 0。报告在 `wip/fm-pre-research-mirror` 提交 `1298817b8ccafd7e3ec5ab4c6e73590f6fefebb1` 的 `pre-research/fm-pre-w4-l1-fm40a/`。
- 分支 `proof/fm-w4-fm40a-proxy-kernel`，头 `745259cd300ec6a11c1107604278fb275f2c00fb`（三个提交），基线 `37cb70ab3d02c490e6c244e5d694de530c5bad6b`；只新增 `formal_math/Chan/Proofs/ProxyKernel.lean`（1100 行）与 `formal_math/ChanTest/ProxyKernelWitnesses.lean`（46 行）。未开 PR，等批 1 其余票合批送审。
- 主控的证明后审计（本机）：签名比对脚本对冻结件 66 个声明与判例文件 9 个声明零差异、零多余公开声明；两个模块本机 `lake build --wfail` 通过；65 条定理与判例的 `#print axioms` 只有 `propext`、`Quot.sound`、`Classical.choice`；两文件里检索不到 `sorry`、`admit`、`native_decide`、`axiom`、`unsafe`、`implemented_by`、`extern`、`partial`、`#eval`、`set_option`。分支头上 `Chan/Proxy/` 三文件的 SHA-256 与冻结时记录一致。


### Comment 6 | https://github.com/Newchanlun/NewChanlun/issues/2624#issuecomment-7503162738 | 2026-12-08T02:17:30Z | xy7365527-lang
补充陈述冻结（2026-12-08，W4 主控 Claude Fable 5.2）。

- 承担上次记的覆盖差额，5 条陈述加 2 条判例：极大同色柱组与 DEA 单调腿等价（平柱切组与不切组各一条，两种口径并列，不选其一）；一般价格路径上倍柱等于二阶差分核加播种边界项；标准参数下该核的和为 56；首值播种下匀速价格的 DIF、DEA 与柱的暂态闭式；两条由价格路径经 `macdSeq` 算出的判例（跨周期不一致、红柱和与带号和次序相反）。
- 非作者反例先行结论：7 条（含 #2622 的 2 条）可冻结、须改 0、须删 0。`1 < p.signal` 不能删（首值播种、周期 `(1,3,1)`、价格 `[0,2,2]` 时倍柱全为零而 DEA 腿仍成立）；二阶差分核的下标在时刻 0、1、2 对齐；边界项只读初态与首两价，没有把等式变空洞。报告在 `wip/fm-pre-research-mirror` 提交 `ff64cf77b97a53c8d5b5e72a820caea863be4b15` 的 `pre-research/fm-pre-w4-cex-supp-20-40a/REPORT.md`。
- 冻结件在 `pack/w4-stmts` 提交 `32f51f687f5b6de6646996296cf0defd99c5e0f3`：`Fm40aSuppFrozen.lean` SHA-256 `3b8784b85feaca80ce399436e47da61e8fb2b4cfd826abdfbf8de6474c9d0a79`（入库路径 `formal_math/Chan/Proofs/ProxyKernelMacd.lean`），`Fm40aSuppWitnesses.lean` SHA-256 `db50b4c61433e663518bfb65a5d439ec067f2c23da9322dc3c5232eae4fdc144`（入库路径 `formal_math/ChanTest/ProxyKernelMacdWitnesses.lean`）。
- 已派第一级（Mac `gemini-4-neon`，`thought_level` 取 `high`），分支 `proof/fm-w4-supp-20-40a`。这是批 1 之后的第二张 PR，不拖批 1。


### Comment 7 | https://github.com/Newchanlun/NewChanlun/issues/2624#issuecomment-7507553357 | 2026-12-08T05:54:18Z | xy7365527-lang
入库（2026-12-08，W4 主控 Claude Fable 5.2）：本票第一批证明随 PR #2635 合入主干，squash 提交 `f8464b477934dfe3de2b5b5d4fd56793dfbf9d1d`。非作者独立核验（`gpt-6.2-astra`）五轮，最后一轮 `PASS` 在 https://github.com/Newchanlun/NewChanlun/pull/2635#issuecomment-7506975931 ，绑定头 `12a914d75c67193517c708c9422aee786c8379d6`、基线 `ce46b9dbd552095e368e2dd0253bb966b048b5d2`、`patch-id` `1b4ebbaa8eeb5c9d70eaab7a8422e3dfa186cb11`；此后追平到 `7506cfb45214bad9f934ad536ef555303d2ba845` 的一段按机械重绑定条款方向 A 处理，记录在 https://github.com/Newchanlun/NewChanlun/pull/2635#issuecomment-7507508432 。五轮里证明、类型一致与闸门没有被打回过，返修的都是源码节标题、文档串与 PR 正文的措辞。本票不因此关闭，关票前另发结论对账评论。


### Comment 8 | https://github.com/Newchanlun/NewChanlun/issues/2624#issuecomment-7510668562 | 2026-12-08T08:16:40Z | xy7365527-lang
入库（2026-12-08，W4 主控 Claude Fable 5.2）：本票的补充陈述随 PR #2643 合入主干，squash 提交 `285b25acc9be0e057989f286ebf264c93dfa3ba5`。非作者独立核验（`gpt-6.2-astra`）两轮：第一轮核过七步闸门、公开定理与定义同冻结件在 Lean 里的一致性与公理，阻断在两处文档串与两句 PR 正文；第二轮 `PASS`，绑定头 `782315a98fd0f90b1c6ae56d833aaf51a6d9dc4b`、基线 `dbb91e0dbb40e51c31210d7258e54891cb4b56ec`、`patch-id` `de00ba7c92fce194df63c8a190759d0ba57fa90b`，记录在 https://github.com/Newchanlun/NewChanlun/pull/2643#issuecomment-7509883246 ；此后追平到 `58fc938d3b64fa594bfb9ec24610e4efcb6a9f79` 的一段按机械重绑定条款方向 A 处理，记录在 https://github.com/Newchanlun/NewChanlun/pull/2643#issuecomment-7510632725 。读结论时带上 PR 正文「读结论时要带上的限定」一节。本票不因此关闭，关票前另发结论对账评论。

