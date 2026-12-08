# #2624（FM-40a）证明阶梯第一级报告

## 一、交付摘要

1. 仓库：`Newchanlun/NewChanlun`
2. 分支：`proof/fm-w4-fm40a-proxy-kernel`
3. 基线提交：`37cb70ab3d02c490e6c244e5d694de530c5bad6b`（经 `git merge-base --is-ancestor` 核验为当前分支祖先）
4. 头提交：`745259cd300ec6a11c1107604278fb275f2c00fb`
5. 入库文件：
   - `formal_math/Chan/Proofs/ProxyKernel.lean`：1100 行，62 条公开定理与 4 个公开辅助定义，SHA-256 `b1e9d7a7fe186bc37e63caf3869394d21d2142f7af2323475df7c32b8bd03b13`
   - `formal_math/ChanTest/ProxyKernelWitnesses.lean`：46 行，3 条判例与 6 个辅助定义，SHA-256 `836958ba90e77c25500f18a238a678cd63ab7bf0f581d23701dc48ffcaa8d576`
6. 统计：62/62 条定理证出，3/3 条判例通过 `decide +kernel`，0 条不可证，0 个 `sorry`。
7. 公理核验：全部 65 条声明经 `#print axioms` 核查，仅依赖标准公理（`propext`、`Classical.choice`、`Quot.sound` 或无公理），见 `axioms.log`。
8. 冻结件与受锁模块核对：
   - `pack/w4-stmts/Fm40aFrozen.lean` SHA-256 `811566176cfe6fca7b1d73b04f1bdb6c18ea05c806bc63cc7ccbebf4966ed793`
   - `pack/w4-stmts/Fm40aWitnesses.lean` SHA-256 `ad8f1cb616fd8a70e04f0be3cd3402cc8c6ccad11121ca7bd2114bd8bccb3337`
   - `formal_math/Chan/Proxy/Ema.lean` 开工与交卷前 SHA-256 均为 `2b7a742c10651504540ed9a5230c26c6c9d914a94aa5a597deeaeed0a09bc1fd`
   - `formal_math/Chan/Proxy/MaArea.lean` 开工与交卷前 SHA-256 均为 `e4ed632a080a6b0cd51f8423a8df3c9d359c9ca692fde7ee5faeaef1f3d8e23f`
   - `formal_math/Chan/Proxy/Macd.lean` 开工与交卷前 SHA-256 均为 `b60ddb55cc8137b770580a564622eb34c6c4dfc57fdd1ed8932efb914c5d10ec`
9. 依赖方式：OrbStack 原生文件系统独占依赖副本 `/var/tmp/fm-pre-w4-l1-fm40a-lake/packages`（只读权限 `dr-xr-xr-x`，未从源码编译 Mathlib，通过 `formal_math/.lake` 软链指向 `/var/tmp/fm-pre-w4-l1-fm40a-lake`）。
10. 全包构建：`LEAN_NUM_THREADS=4 lake build --wfail` 退出码 `0`（3858 个任务，耗时 1 分 46 秒），日志见 `full_build.log`。

## 二、62 条定理与 3 条判例逐条表

说明：第一至三节 42 条定理与 3 条判例起始移植自上一轮工作树草稿（只读复制），在本任务克隆内独立逐条核验签名并经 Lean 4.36.0 重新编译通过；第四、五、六、七节 20 条定理为本轮新证。

| 序号 | 定理名 | 结果 | 证明行数 | 第几轮 |
|---:|:---|:---|---:|---:|
| 1 | `ofPeriod_alpha` | 证出 | 1 | 1 |
| 2 | `one_sub_ofPeriod_alpha` | 证出 | 4 | 1 |
| 3 | `ema_residual_succ` | 证出 | 2 | 1 |
| 4 | `ema_residual_succ_period` | 证出 | 6 | 1 |
| 5 | `ema_residual_zero_firstValue` | 证出 | 1 | 1 |
| 6 | `ema_residual_zero_priorState` | 证出 | 2 | 1 |
| 7 | `emaSeq_kernel` | 证出 | 14 | 1 |
| 8 | `emaSeq_mem_band` | 证出 | 9 | 1 |
| 9 | `emaSeq_const` | 证出 | 5 | 1 |
| 10 | `emaSeq_add_const` | 证出 | 5 | 1 |
| 11 | `emaSeq_mul_const` | 证出 | 5 | 1 |
| 12 | `emaSeq_linear_firstValue` | 证出 | 11 | 1 |
| 13 | `emaSeq_linear_steady` | 证出 | 15 | 1 |
| 14 | `posSum_nonneg` | 证出 | 2 | 1 |
| 15 | `negSum_nonneg` | 证出 | 2 | 1 |
| 16 | `posSum_sub_negSum` | 证出 | 5 | 1 |
| 17 | `posSum_add_negSum` | 证出 | 5 | 1 |
| 18 | `signedSum_append` | 证出 | 8 | 1 |
| 19 | `posVar_nonneg` | 证出 | 2 | 1 |
| 20 | `negVar_nonneg` | 证出 | 1 | 1 |
| 21 | `posVar_append` | 证出 | 8 | 1 |
| 22 | `posVar_sub_negVar` | 证出 | 16 | 1 |
| 23 | `abs_endpointDiff_le_totalVar` | 证出 | 5 | 1 |
| 24 | `endpointDiff_le_posVar` | 证出 | 3 | 1 |
| 25 | `posVar_eq_endpointDiff_of_monotone` | 证出 | 10 | 1 |
| 26 | `posVar_eq_posSum_diff` | 证出 | 9 | 1 |
| 27 | `negVar_eq_negSum_diff` | 证出 | 11 | 1 |
| 28 | `totalVar_eq_absSum_diff` | 证出 | 1 | 1 |
| 29 | `endpointDiff_eq_signedSum_diff` | 证出 | 1 | 1 |
| 30 | `macdSeq_dif` | 证出 | 3 | 1 |
| 31 | `macdSeq_dea` | 证出 | 8 | 1 |
| 32 | `macdSeq_hist` | 证出 | 1 | 1 |
| 33 | `macdSeq_dif_succ` | 证出 | 4 | 1 |
| 34 | `macdSeq_hist_succ` | 证出 | 4 | 1 |
| 35 | `macdSeq_hist_zero_firstValue` | 证出 | 4 | 1 |
| 36 | `macdSeq_hist_pos_iff` | 证出 | 5 | 1 |
| 37 | `macdSeq_hist_neg_iff` | 证出 | 5 | 1 |
| 38 | `macdSeq_hist_eq_zero_of_signal_one` | 证出 | 2 | 1 |
| 39 | `macd_posSum_eq` | 证出 | 12 | 1 |
| 40 | `macd_negSum_eq` | 证出 | 17 | 1 |
| 41 | `macd_absSum_eq` | 证出 | 2 | 1 |
| 42 | `macd_signedSum_eq` | 证出 | 1 | 1 |
| 43 | `macd_dif_linear_steady` | 证出 | 2 | 2 |
| 44 | `macd_hist_quadratic_steady` | 证出 | 33 | 2 |
| 45 | `macd_standard_gain` | 证出 | 1 | 1 |
| 46 | `difKernel_nonneg_of_lt_nine` | 证出 | 1 | 1 |
| 47 | `difKernel_nonpos_of_nine_le` | 证出 | 14 | 1 |
| 48 | `coefA_eq_kernel_sum` | 证出 | 1 | 1 |
| 49 | `coefA_pos` | 证出 | 1 | 1 |
| 50 | `delta_nonneg` | 证出 | 4 | 1 |
| 51 | `seedWithinDelta_firstValue_delta` | 证出 | 11 | 1 |
| 52 | `delta_le_of_seedWithinDelta` | 证出 | 8 | 2 |
| 53 | `bound_mono` | 证出 | 3 | 1 |
| 54 | `abs_dif_le_bound` | 证出 | 127 | 2 |
| 55 | `difWithinSeedBound_iff` | 证出 | 1 | 1 |
| 56 | `difWithinBound_holds` | 证出 | 1 | 1 |
| 57 | `maSignedArea_eq_signedSum` | 证出 | 1 | 1 |
| 58 | `maPosArea_sub_maNegArea` | 证出 | 6 | 2 |
| 59 | `maAvgForce_nonneg` | 证出 | 10 | 2 |
| 60 | `abs_maSignedAvgForce_le_maAvgForce` | 证出 | 14 | 2 |
| 61 | `fine_paths_agree_on_coarse_samples` | 证出 | 4 | 1 |
| 62 | `fine_ema_separates` | 证出 | 7 | 2 |
| W1 | `red_sum_vs_signed_sum_opposite` | 通过 | 1 | 1 |
| W2 | `variations_on_pathX` | 通过 | 1 | 1 |
| W3 | `small_macd_hist_is_scaled_dea_step` | 通过 | 1 | 1 |
