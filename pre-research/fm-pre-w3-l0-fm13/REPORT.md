# FM-13（#2591）证明工位第一级报告

## 1. 逐条结果表

| 序号 | 定理名 | 结果 | 证明行数 | 轮次 |
|---:|---|---|---:|---|
| 1 | `confirmed_append` | 证出 | 2 | 第 1 轮 |
| 2 | `confirmed_of_isPrefix` | 证出 | 2 | 第 1 轮 |
| 3 | `confirmed_iff_forall_extension` | 证出 | 5 | 第 1 轮 |
| 4 | `confirmedOn_of_confirmed` | 证出 | 2 | 第 1 轮 |
| 5 | `confirmed_iff_forall_confirmedOn` | 证出 | 5 | 第 2 轮 |
| 6 | `pendingCandidates_mem` | 证出 | 1 | 第 1 轮 |
| 7 | `pendingCandidates_witness` | 证出 | 1 | 第 1 轮 |
| 8 | `finiteImage_values_perm` | 证出 | 3 | 第 1 轮 |
| 9 | `confirmed_iff_values_eq_singleton` | 证出 | 12 | 第 1 轮 |
| 10 | `sampleCandidatesOn_subset` | 证出 | 6 | 第 1 轮 |
| 11 | `sampleCandidatesOn_nodup` | 证出 | 1 | 第 1 轮 |
| 12 | `revision_rewritten_eq_zero_iff` | 证出 | 8 | 第 1 轮 |
| 13 | `revision_deepest_eq_none_iff` | 证出 | 2 | 第 1 轮 |
| 14 | `revision_zero_of_confirmed` | 证出 | 7 | 第 1 轮 |
| 15 | `revision_nil_tail` | 证出 | 7 | 第 1 轮 |
| 16 | `revision_rewritten_le` | 证出 | 2 | 第 1 轮 |
| 17 | `revision_deepest_spec` | 证出 | 14 | 第 1 轮 |
| 18 | `revision_unbounded` | 证出 | 14 | 第 2 轮 |
| 19 | `delayedCausal_succ` | 证出 | 11 | 第 1 轮 |
| 20 | `delayedCausal_of_le` | 证出 | 3 | 第 1 轮 |
| 21 | `delayedCausal_iff_confirmed` | 证出 | 17 | 第 1 轮 |
| 22 | `delayedCausalOn_of_delayedCausal` | 证出 | 3 | 第 1 轮 |
| 23 | `not_delayedCausal_length` | 证出 | 3 | 第 1 轮 |
| 24 | `limitStableTo_unique` | 证出 | 4 | 第 1 轮 |
| 25 | `limitStableTo_of_confirmed_prefix` | 证出 | 19 | 第 2 轮 |
| 26 | `limitStableTo_iff_stableBetween` | 证出 | 8 | 第 1 轮 |
| 27 | `limitStableTo_iff_spectrum_singleton` | 证出 | 17 | 第 1 轮 |

备注：额外包含 1 条 `private theorem eq_singleton_of_nodup_of_mem_of_forall`（10 行），供第 9 条与第 27 条共用；无冻结清单以外的公开声明。

## 2. 统计

- 冻结总数：27 条（`Fm13Stmts.lean` SHA-256 `bced83915632d4e25dd1d94a6dfde84a182b3214dfdb50ca9e7c71dbbe7ccdec`，核验一致）
- 证出：27 条
- 未证出：0 条

## 3. 不可证报告

无未证出定理。

## 4. 构建、分支与预检信息

- 入库文件：`formal_math/Chan/Proofs/HistoryBasics.lean`
- 分支名：`proof/fm13-history-basics`（已推送至 `origin`）
- 基线提交：`4f151271be6c716cac7cea797d02f02b5a54b4cd`
- 头提交：`2e35f8deb18d8bd9e6c68ccc3b6933f6287360df`
- 依赖方式：检查空间见 macOS 根卷可用 11 GiB（低于 12 GiB 阈值），未向 Orb `/var/tmp` 复制依赖副本；改为在 OrbStack Linux（Lean 4.36.0）内经 `bwrap --ro-bind` 将只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 以只读方式挂载到本任务 `formal_math/.lake/packages`，全程未改金源权限，未触发 Mathlib 源码编译。
- 全包 `lake build --wfail`：退出码 0（3800 个作业通过；首轮 4 线程并行构建时 `ChanTest.Fm2500RealEndpoints` 与 `ChanExplore.PenBudgetExhaustive` 因内存受限以 137 退出，改以 `LEAN_NUM_THREADS=1` 逐个构建通过后再在分支头跑完整个 `lake build --wfail`，退出码 0）。
- 公理核验：对 27 条定理逐条运行 `#print axioms`，仅使用标准公理（`propext`、`Classical.choice`、`Quot.sound`）或无公理。
- 预检结果：在 OrbStack Linux 中运行 `python3 -I formal_math/verification/precheck/precheck.py <repo> <base> <head> proof/fm13-history-basics` 退出码 2，输出 `PRECHECK FAULT GIT a661678e15c3e567d559c4329f3785c1c7af1bf9 对象缺失`。经核对，该对象为 `.github/workflows/formal-math.yml`；因本任务按要求使用 `--filter=blob:none` 与稀疏检出（仅取 `formal_math/` 与 `scripts/`），而 `precheck.py` 以 `GIT_NO_LAZY_FETCH=1` 禁止按需拉取且须校验该受信文件，导致本地稀疏部分克隆无法跑通该步。
