# #2596 第一组证明报告（笔的四种状态及转移）

- 分支：`proof/fm-w3-pen-state-machine`
- 基线提交：`4f151271be6c716cac7cea797d02f02b5a54b4cd`
- 头提交：`bb6892e259524f9fe5756dbc6ebe4738b96a4058`
- 依赖方式：macOS 根卷可用空间仅 10 GiB（低于 12 GiB 阈值），未复制依赖副本到 Orb `/var/tmp`，改为在 OrbStack 内将只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 以 `mount --bind` 加 `mount -o remount,bind,ro` 只读挂载到本任务 `formal_math/.lake/packages`。
- 全包构建：`lake build --wfail` 退出码 `0`（3802 jobs）。
- 预检：`precheck.py` 在 OrbStack Linux 下运行，输出 `PRECHECK GREEN OK bb6892e259524f9fe5756dbc6ebe4738b96a4058 role=proof`，退出码 `0`（说明：初始部分克隆缺少基线 `.github/workflows/formal-math.yml` 单个 blob，按需取回该 blob 后通过；macOS 宿主无 `/usr/bin/prlimit`，故在 OrbStack Linux 内运行）。

## 逐条结果（17 条冻结定理）

| 定理名 | 所在模块 | 结果 | 证明行数 | 第几轮证出 |
|---|---|---|---:|---:|
| `up_extending_to_down_extending` | `ChanTest.PenStateMachineWitnesses` | 证出 | 1 | 第 1 轮 |
| `down_extending_to_up_extending` | `ChanTest.PenStateMachineWitnesses` | 证出 | 1 | 第 1 轮 |
| `up_extending_to_down_extending_without_break` | `ChanTest.PenStateMachineWitnesses` | 证出 | 1 | 第 1 轮 |
| `code_injective` | `Chan.Proofs.PenStateMachine` | 证出 | 2 | 第 1 轮 |
| `code_mem` | `Chan.Proofs.PenStateMachine` | 证出 | 2 | 第 1 轮 |
| `code_surjective_on` | `Chan.Proofs.PenStateMachine` | 证出 | 7 | 第 1 轮 |
| `state_cases` | `Chan.Proofs.PenStateMachine` | 证出 | 2 | 第 1 轮 |
| `state_reachable` | `Chan.Proofs.PenStateMachine` | 证出 | 6 | 第 1 轮 |
| `state_persists` | `Chan.Proofs.PenStateMachine` | 证出 | 14 | 第 1 轮 |
| `transition_allowed091` | `Chan.Proofs.PenStateMachine` | 证出 | 114 | 第 1 轮 |
| `transition_from_up_extending` | `Chan.Proofs.PenStateMachine` | 证出 | 3 | 第 1 轮 |
| `transition_from_down_extending` | `Chan.Proofs.PenStateMachine` | 证出 | 3 | 第 1 轮 |
| `transition_realized` | `Chan.Proofs.PenStateMachine` | 证出 | 13 | 第 1 轮 |
| `transition_from_up_extending_not_down_forming` | `Chan.Proofs.PenStateMachine` | 未证出（已证实为假） | 0 | 无 |
| `transition_from_down_extending_not_up_forming` | `Chan.Proofs.PenStateMachine` | 未证出（已证实为假） | 0 | 无 |
| `transition_from_up_forming` | `Chan.Proofs.PenStateMachine` | 未证出（已证实为假） | 0 | 无 |
| `transition_from_down_forming` | `Chan.Proofs.PenStateMachine` | 未证出（已证实为假） | 0 | 无 |

统计：冻结 17 条里证出 13 条，未证出 4 条（4 条均已在 Lean 4.36.0 内核用 `decide` 构造反例证伪）。

## 不可证报告（4 条，均已证实陈述为假）

四条未证出陈述的共同根因：冻结陈述对任意 `r : PenRule`、任意 `tie : PenTiePolicy`、任意 `bars : List (MergedBar P)` 与 `b : MergedBar P` 只要求 `IsInclusionFree (bars ++ [b])`，未约束 `MergedBar.lowAt` 与 `MergedBar.highAt` 随序列单调递增（也未限定来自 `klineNormalize`）。而 `ValidPenPair` 检查 `a.extremeAt + 1 + r.minRawSpan ≤ b.extremeAt`。利用该条件可以在同极值分型之间选择性阻断连边，从而在追加新根形成新分型 `h` 触发 `stepPivots` 回溯后，`saturatePivots` 的 `prepend`、`replace` 或 `append` 修补可使追加后的末尾保留分型 `g` 落到一个既不同于原末尾分型 `f` 又不同于新分型 `h` 的旧分型上，进而跳过延伸阶段直接落入反向的 `.forming` 状态。

四条反例的完整 Lean 脚本见 `verify_all4_cex.lean`，已用 `lake env lean`（Lean 4.36.0）全部通过 `decide` 内核验算，退出码为 0。

### 1. `transition_from_up_forming`
- 试过的策略：先按 `f.center = g.center` 与 `g.center + 1 = bars.length` 分情形，这两支均可直接推出矛盾（同分型转向时必为 `.extending`，新分型在末位时 `after = [b]` 亦必为 `.extending`）；第三支需证明不存在旧分型跳转，转入反例构造后发现陈述本身为假。
- 卡住的子目标：
  `hsame : ¬f.center = g.center`、`hnew : ¬g.center + 1 = bars.length` 下推 `⊢ False`。
- 是否怀疑陈述为假：已证实为假。
- 反例与 `decide` 结果：`r = newPenRule`，`tie = .preferEarlier`，`bars` 为 12 根点价 `(v, lowAt, highAt)` 序列 `[(20,0,0), (10,10,0), (20,0,0), (15,100,0), (20,0,20), (15,0,0), (10,4,0), (15,0,0), (25,0,0), (30,0,10), (15,100,0), (30,0,20)]`，`b = (20,0,0)`。在 Lean 4.36.0 中 `decide` 证出 `IsInclusionFree (bars ++ [b])`、`penOnlineState newPenRule bars .preferEarlier = some ⟨.up, .forming⟩` 与 `penOnlineState newPenRule (bars ++ [b]) .preferEarlier = some ⟨.down, .forming⟩`，并导出原全称陈述的否定 `disproof_transition_from_up_forming`（退出码 0）。

### 2. `transition_from_down_forming`
- 试过的策略：与 `transition_from_up_forming` 对偶（经 `PenInvariantsDual.inv2_penOnlineState_dual` 等价），卡在同一支旧分型跳转上。
- 卡住的子目标：与上条对偶，`hsame : ¬f.center = g.center`、`hnew : ¬g.center + 1 = bars.length` 下推 `⊢ False`。
- 是否怀疑陈述为假：已证实为假。
- 反例与 `decide` 结果：对上条反例作价格反转 `40 - v` 并交换 `lowAt` 与 `highAt`，`r = newPenRule`，`tie = .preferEarlier`。Lean 4.36.0 `decide` 证出 `IsInclusionFree (bars ++ [b])`、追加前为 `some ⟨.down, .forming⟩`、追加后为 `some ⟨.up, .forming⟩`，并导出否定 `disproof_transition_from_down_forming`（退出码 0）。

### 3. `transition_from_up_extending_not_down_forming`
- 试过的策略：先按 `f.center = g.center` 与 `g.center + 1 = bars.length` 消去两支；进一步证明新分型 `h` 必为顶分型且 `g` 不可能是位于 `f` 与 `h` 之间的顶分型，将剩余可能收缩到 `g` 为底分型（借助 `penRepair` 的 `append` 分支把新顶 `h` 替换为旧同值顶加后续底）或 `g.center < f.center`，随后沿该收缩分支构造出反例。
- 卡住的子目标：
  `hsame : ¬f.center = g.center`、`hnew : ¬g.center + 1 = bars.length` 下推 `⊢ False`。
- 是否怀疑陈述为假：已证实为假。
- 反例与 `decide` 结果：`r = newPenRule`，`tie = .preferLater`，`bars` 为 34 根点价 `(v, lowAt, highAt)` 序列（见 `verify_all4_cex.lean` 中的 `extBars`），`b = (20,100,0)`。追加前 `penPivots` 末分型在索引 30（底 12），追加后末分型跳至索引 21（底 15，被索引 25 的低点 10 跌破且末根 20 未破 10）。Lean 4.36.0 `decide` 证出 `IsInclusionFree (extBars ++ [extB])`、追加前为 `some ⟨.up, .extending⟩`、追加后为 `some ⟨.down, .forming⟩`，并导出否定 `disproof_transition_from_up_extending_not_down_forming`（退出码 0）。

### 4. `transition_from_down_extending_not_up_forming`
- 试过的策略：与 `transition_from_up_extending_not_down_forming` 对偶（经 `PenInvariantsDual.inv2_penOnlineState_dual` 等价），卡在同一支旧分型跳转上。
- 卡住的子目标：与上条对偶，`hsame : ¬f.center = g.center`、`hnew : ¬g.center + 1 = bars.length` 下推 `⊢ False`。
- 是否怀疑陈述为假：已证实为假。
- 反例与 `decide` 结果：对上条反例 `extBars`/`extB` 作价格反转 `40 - v` 并交换 `lowAt` 与 `highAt`，`r = newPenRule`，`tie = .preferLater`。Lean 4.36.0 `decide` 证出 `IsInclusionFree (extDualBars ++ [extDualB])`、追加前为 `some ⟨.down, .extending⟩`、追加后为 `some ⟨.up, .forming⟩`，并导出否定 `disproof_transition_from_down_extending_not_up_forming`（退出码 0）。
