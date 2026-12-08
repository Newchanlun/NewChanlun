# #2634 第三段甲返修：出题约简与平凡探针

从 3,564 条候选留下 87 条，其中 4 条由探针直接证明。其余可交证明工位。

分支 `infra/fm-lab-mine`，最终基线 `285b25acc9be0e057989f286ebf264c93dfa3ba5`，最终头 `761e61e5cc565cef55dc325abf40a2ebc4226dbc`。合入主干的提交为 `607a8acbcfa4b3f989876f19bdd76496b5a2d4c5`。

## 约简读数

| 长度 | 全集 | 非单例带符号等价类 | 规范形蕴含 | 等价式 | 规范形合计 | 单前件 | 双前件 | 基合计 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 3..6 | 1367 | 21 | 109 | 25 | 134 | 11 | 9 | 45 |
| 3..7 | 3139 | 31 | 232 | 35 | 267 | 19 | 22 | 76 |
| 3..8 | 3564 | 33 | 277 | 36 | 313 | 24 | 27 | 87 |

3..8 按原候选的陈述、支持数、逐长度支持、背书与位置比较：与前次 3,564 条逐行一致。
等价类全文见 `classes.json`，普通类 31 个，方向交替类 2 个；正负都在类清单中，逻辑上互为否定的等价式只输出一份。前次主控的「四类」按属性家族合数，这里按带符号文字及适用窗口计数。

基全文：`basis.txt`。全集及派生路径：`candidates-01.txt`、`candidates-02.txt`、`candidates-03.txt`、`candidates-04.txt`。Lean 定义使用 `Candidates.lean`。

## 三条校准

* `EndOverlap+0 ↔ Triple+0`，支持 1,369,160。 派生：`sm_iff_pSeed_p0_to_pEndOverlap_p0`、`sm_iff_pSeed_p0_to_pTriple_p0`。
* `Seed+0 ↔ Window3+0`，支持 1,369,160。 基中直接保留为 `sm_iff_pSeed_p0_to_pWindow3_p0`。
* `!Seed+0 → Seed+1`，支持 75,190。 派生：`sm_implies_nContains1_p1_to_pSeed_p0`、`sm_implies_nSeed_p0_to_nContains1_p0`。

## 单进程探针

| 战术 | 尝试 | 首次成功 | 超限 | 最小 / 中位 / P90 / P99 / 最大（毫秒） |
| :--- | ---: | ---: | ---: | :--- |
| `decide` | 87 | 0 | 0 | 5 / 6 / 6 / 7 / 7 |
| `simp` | 87 | 0 | 0 | 129 / 302 / 401 / 443 / 443 |
| `intro_simp_all` | 87 | 0 | 0 | 4 / 121 / 223 / 293 / 293 |
| `exact?` | 87 | 4 | 0 | 4 / 114 / 183 / 388 / 388 |

`exact?` 命中主线定理 4 条。证明的直接引用：`Chan.Proofs.CenterBasics.canSeedCenter_iff_window3`（4 条）。
导入只发生一次；表中只统计实际尝试的战术。首次建表与读取 134.606 秒；最终复用相同对象表，读取 0.574 秒，挖掘与约简 1.518 秒，探针整批 50.019 秒。逐条耗时见基全文。

## 加长后哪些命题变化

| 长度变化 | 保留 | 新出现 | 消失 | 消失且被否证 | 消失但未被否证 |
| :--- | ---: | ---: | ---: | ---: | ---: |
| 3..6 → 3..7 | 38 | 38 | 7 | 0 | 7 |
| 3..7 → 3..8 | 76 | 11 | 0 | 0 | 0 |

按生成的 Lean ID 比较。缩短范围直接按独立段数筛同一穷举表，再分别挖掘和约简。对消失的命题在加长后的表中复查原前件、后件；等价式查双向。ID 全量变化见 `stability.json`。

## 验收与观察

* 主控离线读数约 30 条单前件、100 至 200 条双前件；本次为 24 和 27。双前件差异主要来自把已经留下的单前件、双前件连同逆否、上下对偶和经实测的偏移实例一起演算，而非只比较候选文本或移除直接包含的前件。3,507 条原蕴含的最终覆盖审计没有缺项。
* 词汇只到 +3。首轮按规范形自身窗口演算时，17 个原蕴含的派生路径不能在原窗口内重建；典型是需要未入词汇的 `GapDown2+4`。最终保留 4 条带 `retained_for_instances` 的规范形供边界实例使用，按实际原窗口生成 `derived_from`。3..8 没有仅在大偏移合格的最终基项；手造对象表使零偏移明确不成立，并检验 `shift_only`。
* 等价类比较的是共同适用对象，不把越界记假。两两等值不保证传递，所以每个类逐对核验；不同偏移的方向交替只列最小式。不同属性在偏移不同但确有内容的等价仍入基，例如 `LeavesDown+0 ↔ GapDown2+1`。要求遍历正负文字，因此两个在共同适用域恒真的负文字也可以成类；不要把这种经验等价扩大成超出窗口的断言。
* `Seed+0 ↔ EndOverlap+0` 未获直接探针证明。`Chan.Proofs.AltBasics.zigzag_triple_overlaps_iff` 接收三个 `getElem?` 取段等式，并写成 `overlapsList a.range [b.range,c.range]`；候选还包着 `CanSeedCenter` 和 `match`。可用窗口长界取得段 `a b c` 及三条取段等式，局部展开成核的 Bool 判据，再将三段公共交改写为主线定理的形状交给 `exact?`。这与已直接命中的 `Seed ↔ Window3` 不同，后者只要引入 Zigzag、位置、长度界并约掉 `i+0`。
* 进程内墙钟计时到期发出 Lean 取消令牌，实际退出取决于战术的中断检查点；超过预算的证明不计命中。共享的定理索引在计时前初始化，计入批次总用时。25 毫秒对照中，`simp`、`exact?` 分别在 27、34 毫秒返回并记超限；同进程随后在正常预算下证明同一命题。正式 87 条没有超限，单次最慢 443 毫秒。
* 开工 `df -h`：Mac 系统卷可用 60 GiB，AgentStorage 当时可用 14 GiB；Orb 原生卷 115 G 总量、58 G 已用、58 G 可用。只用 Orb 内的独占依赖副本，`LEAN_NUM_THREADS=4`。预热时只重编项目，未重编 Mathlib；最终 `lake build --wfail` 退出 0，只回放 `Chan.Smoke`，无模块重编。
* 验收：`LAB GREEN OK 69`，`LAB SELFTEST GREEN 29/29`，小模型自测通过，六段表 3,618 行，主线预检绿，87 个候选声明全部通过类型检查。日志随本报告镜像。Orb 的 HTTPS 只读核验遇 TLS 握手失败，改走仓库已有 Mac SSH 通道；在 Mac 上只操作 Orb 隔离克隆及任务产物。

## 基清单全文（87 条）

| 陈述 | 支持 | 背书 | 探针 |
| :--- | ---: | :--- | :--- |
| `Seed+0 ↔ Window3+0` | 1,369,160 | 全有 | `exact?` |
| `Seed+0 ↔ Triple+0` | 1,369,160 | 全有 | 未证 |
| `Seed+0 ↔ EndOverlap+0` | 1,369,160 | 全有 | 未证 |
| `Seed+0 ↔ ExtRunGe3+0` | 1,369,160 | 全有 | 未证 |
| `Seed+1 ↔ Window3+1` | 1,142,224 | 全有 | `exact?` |
| `Seed+1 ↔ Triple+1` | 1,142,224 | 全有 | 未证 |
| `Seed+1 ↔ EndOverlap+1` | 1,142,224 | 全有 | 未证 |
| `Seed+1 ↔ ExtRunGe3+1` | 1,142,224 | 全有 | 未证 |
| `Seed+2 ↔ Window3+2` | 903,528 | 全有 | `exact?` |
| `Seed+2 ↔ Triple+2` | 903,528 | 全有 | 未证 |
| `Seed+2 ↔ EndOverlap+2` | 903,528 | 全有 | 未证 |
| `Seed+2 ↔ ExtRunGe3+2` | 903,528 | 全有 | 未证 |
| `Seed+3 ↔ Window3+3` | 667,740 | 全有 | `exact?` |
| `Seed+3 ↔ Triple+3` | 667,740 | 全有 | 未证 |
| `Seed+3 ↔ EndOverlap+3` | 667,740 | 全有 | 未证 |
| `Seed+3 ↔ ExtRunGe3+3` | 667,740 | 全有 | 未证 |
| `ExtendsWith+0 ↔ ExtRunGe4+0` | 1,067,034 | 全有 | 未证 |
| `ExtendsWith+1 ↔ ExtRunGe4+1` | 852,088 | 全有 | 未证 |
| `ExtendsWith+2 ↔ ExtRunGe4+2` | 628,264 | 全有 | 未证 |
| `ExtendsWith+3 ↔ ExtRunGe4+3` | 407,434 | 全有 | 未证 |
| `CoresOverlap+0 ↔ ExtRunGe6+0` | 509,292 | 全有 | 未证 |
| `LeavesDown+0 ↔ GapDown2+1` | 37,595 | 不全 | 未证 |
| `LeavesUp+0 ↔ GapUp2+1` | 37,595 | 不全 | 未证 |
| `LeavesDown+1 ↔ GapDown2+2` | 31,610 | 不全 | 未证 |
| `LeavesUp+1 ↔ GapUp2+2` | 31,610 | 不全 | 未证 |
| `LeavesDown+2 ↔ GapDown2+3` | 24,222 | 不全 | 未证 |
| `LeavesUp+2 ↔ GapUp2+3` | 24,222 | 不全 | 未证 |
| `!SeparatedDown+0 ↔ !SeparatedUp+0` | 716,184 | 全有 | 未证 |
| `!SeparatedDown+0 ↔ !GapDown1+0` | 716,184 | 不全 | 未证 |
| `!SeparatedDown+0 ↔ !GapUp1+0` | 716,184 | 不全 | 未证 |
| `!SeparatedDown+0 ↔ !GapDown1+1` | 716,184 | 不全 | 未证 |
| `!SeparatedDown+0 ↔ !GapUp1+1` | 716,184 | 不全 | 未证 |
| `!SeparatedDown+0 ↔ !GapDown1+2` | 716,184 | 不全 | 未证 |
| `!SeparatedDown+0 ↔ !GapUp1+2` | 716,184 | 不全 | 未证 |
| `!SeparatedDown+0 ↔ !GapDown1+3` | 716,184 | 不全 | 未证 |
| `!SeparatedDown+0 ↔ !GapUp1+3` | 716,184 | 不全 | 未证 |
| `GapDown2+0 → !Seed+0` | 1,369,160 | 不全 | 未证 |
| `!Seed+0 → !ExtendsWith+0` | 1,067,034 | 全有 | 未证 |
| `!Seed+1 → !ExtendsWith+0` | 1,067,034 | 全有 | 未证 |
| `ExtendsWith+0 → !LeavesDown+0` | 1,067,034 | 全有 | 未证 |
| `!Seed+0 → !Contains1+0` | 815,184 | 不全 | 未证 |
| `!ExtendsWith+0 → !ExtRunGe5+0` | 757,648 | 全有 | 未证 |
| `!ExtendsWith+1 → !ExtRunGe5+0` | 757,648 | 全有 | 未证 |
| `!Contains1+1 → Seed+0` | 618,022 | 不全 | 未证 |
| `!ExtRunGe5+0 → !CoresOverlap+0` | 509,292 | 全有 | 未证 |
| `!ExtendsWith+2 → !CoresOverlap+0` | 509,292 | 全有 | 未证 |
| `CoresOverlap+0 → !ExpansionDown+0` | 509,292 | 全有 | 未证 |
| `!Contains1+0 → !Contains2+0` | 432,776 | 不全 | 未证 |
| `!Contains1+1 → !Contains2+0` | 432,776 | 不全 | 未证 |
| `!ExtendsWith+0 → !Contains2+0` | 355,392 | 不全 | 未证 |
| `!CoresOverlap+0 → !ExtRunGe7+0` | 296,742 | 全有 | 未证 |
| `!Seed+0 → !ExpansionDown+0` | 60,588 | 全有 | 未证 |
| `!Seed+3 → !ExpansionDown+0` | 60,588 | 全有 | 未证 |
| `ExpansionDown+0 → !ExpansionUp+0` | 60,588 | 全有 | 未证 |
| `ExpansionDown+0 → !LeavesUp+0` | 60,588 | 全有 | 未证 |
| `ExpansionDown+0 → !LeavesUp+1` | 60,588 | 全有 | 未证 |
| `!Up+0 → !GapDown2+0` | 49,471 | 不全 | 未证 |
| `!Seed+0 → !LeavesDown+0` | 37,595 | 全有 | 未证 |
| `LeavesDown+0 → !LeavesUp+0` | 37,595 | 全有 | 未证 |
| `!Up+0 → !LeavesUp+2` | 24,222 | 不全 | 未证 |
| `!GapDown2+0 ∧ !GapUp2+0 → Seed+0` | 1,369,160 | 不全 | 未证 |
| `!ExtendsWith+0 ∧ Seed+0 → !Seed+1` | 1,067,034 | 全有 | 未证 |
| `!ExpansionDown+0 ∧ !GapDown2+0 → !LeavesDown+1` | 631,374 | 不全 | 未证 |
| `!ExpansionDown+0 ∧ !LeavesDown+2 → !LeavesDown+0` | 631,374 | 全有 | 未证 |
| `!ExtRunGe5+0 ∧ Contains1+0 → !ExtendsWith+1` | 449,596 | 不全 | 未证 |
| `!Contains2+0 ∧ Contains1+0 → !Contains1+1` | 432,776 | 不全 | 未证 |
| `Contains2+0 ∧ ExpansionDown+0 → !Seed+2` | 186,272 | 不全 | 未证 |
| `!CoresOverlap+0 ∧ Contains2+0 → !ExtendsWith+2` | 169,664 | 不全 | 未证 |
| `!Contains1+3 ∧ !Up+0 → !ExpansionUp+0` | 157,638 | 不全 | 未证 |
| `!ExtRunGe5+0 ∧ Contains1+2 → !Contains2+0` | 105,312 | 不全 | 未证 |
| `!ExtendsWith+0 ∧ !GapDown2+0 → !LeavesDown+1` | 83,050 | 不全 | 未证 |
| `!ExtendsWith+1 ∧ !LeavesDown+1 → !GapDown2+0` | 83,050 | 不全 | 未证 |
| `!Contains1+3 ∧ !ExtRunGe5+0 → !Contains2+0` | 69,244 | 不全 | 未证 |
| `!Contains1+3 ∧ !ExtRunGe5+0 → !ExtendsWith+0` | 69,244 | 不全 | 未证 |
| `!ExtendsWith+0 ∧ !LeavesDown+0 → !ExpansionDown+0` | 68,182 | 全有 | 未证 |
| `!ExtendsWith+2 ∧ !LeavesDown+1 → !ExpansionDown+0` | 68,182 | 全有 | 未证 |
| `ExpansionDown+0 ∧ ExtendsWith+0 → !LeavesUp+3` | 27,138 | 全有 | 未证 |
| `!Contains1+3 ∧ Contains1+1 → !ExpansionDown+0` | 19,868 | 不全 | 未证 |
| `!Up+0 ∧ Contains1+1 → !ExpansionDown+0` | 19,868 | 不全 | 未证 |
| `Contains1+1 ∧ ExpansionDown+0 → !ExtRunGe5+0` | 19,868 | 不全 | 未证 |
| `!Contains1+2 ∧ !ExtendsWith+3 → !ExtRunGe7+0` | 14,096 | 不全 | 未证 |
| `!ExtendsWith+0 ∧ !ExtendsWith+2 → !ExpansionDown+0` | 13,492 | 全有 | 未证 |
| `!ExpansionDown+0 ∧ !Seed+1 → !LeavesUp+3` | 12,616 | 全有 | 未证 |
| `!CoresOverlap+0 ∧ ExtRunGe5+0 → !LeavesDown+3` | 12,551 | 全有 | 未证 |
| `!Up+0 ∧ ExpansionUp+0 → !ExtRunGe5+0` | 11,136 | 不全 | 未证 |
| `!LeavesDown+1 ∧ Contains2+0 → !ExpansionDown+0` | 10,536 | 不全 | 未证 |
| `!ExtendsWith+3 ∧ ExpansionDown+0 → !ExtRunGe5+0` | 5,760 | 全有 | 未证 |
