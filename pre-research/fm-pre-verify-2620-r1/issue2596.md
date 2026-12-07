[task] FM-W3 校准批：首批状态机定理（笔的四种状态、三阶段节奏、底部的定义）与阶梯读数汇总
Part of #2293

## 目标

总计划第 5.1 节 W3 的退出条件有一句「首批状态机定理走完八步，得到 L0 至 L4 各级的通过率」。总计划第 1.1 节把首批状态机定理定为三组现成的有限状态结构，排在第三波作为批量证明流程的校准样本。本票承接这三组，并汇总 W3 各票的阶梯读数。

用户 2026-12-07 在 W3 主控线程对两个问题的选择：状态机批次选「三组现在都走完」；证明阶梯选「现行做法三级」（见「阶梯」一节）。

## 三组

引文行号指 `docs/chanlun/text/blog/` 下的博文正本；括号里是 `formal_math/sources/admit/pass-a/tier1.jsonl` 的准入条目号。

1. **笔的四种状态及转移**：`091:28`（1364）、`091:30`（1365）、`091:34`（1366）；`091:32` 在 `formal_math/sources/admit-supplement/` 的增补批次里（1675）。主干 `e9407b8b70974cb5e9b40e0d1be002ce0ba07cb4` 的 `formal_math/Chan/Defs/Base/Pen.lean` 已有受锁声明 `PenPhase`、`PenOnlineState`、`PenOnlineState.code`、`penOnlineState`。这一组做八步里的第 7、8 步。
2. **三阶段节奏**：`108:36`（1569）。主干 `formal_math/Chan/` 下的 Lean 源文件没有引用这一行。这一组从第 1 步做起。
3. **底部的定义**：`108:14`（1563）走势类型版；`108:18`（1564）分型版。主干 `formal_math/Chan/` 下的 Lean 源文件没有引用 `108:14`。`108:18` 已有引用：`formal_math/Chan/Defs/Base/Fractal.lean` 第 50 行（`LocalFractal.range`）与第 93 行（`fractalEdge`）的文档串，以及 `formal_math/Chan/Audit/Literal/PenAndSegment.lean` 的 B-36 一节。台账 `formal_math/formalization.yaml` 的 B-27 把「底部」列为一词多义（走势类型版 `108:14` 对分型版 `108:18`）。这一组的走势类型版从第 1 步做起；分型版在立项时核对主干现有声明够不够用。

## 待办

第一组（证明与审计）：

- `PenOnlineState.code` 是单射，取值恰为 `(1,0)`、`(1,1)`、`(-1,0)`、`(-1,1)` 四个。
- 四种状态各有可达见证。
- 转移：`091:34` 说 `(1,1)` 之后只能接 `(1,0)`，`(-1,1)` 之后只能接 `(-1,0)`，`(1,0)` 可接 `(1,1)` 或 `(-1,1)`，`(-1,0)` 可接 `(-1,1)` 或 `(1,1)`。对主干的 `penOnlineState` 在追加一根合并 K 线时的状态变化，逐条证出或给内核反例。`091:28` 的「任何的当下」字面读法已在 `formal_math/Chan/Audit/Math/MainlinePenRefutations.lean` 被否定，转移定理要带 `penOnlineState` 有值的前提。
- 主干已有的同题定理（`formal_math/Chan/Proofs/PenInvariantsState.lean`、`formal_math/Chan/Proofs/PenInvariantsDual.lean` 第 708 行的 `inv2_penOnlineState_dual`）直接引用，不另证。

第二、三组（八步全程，总计划第 3.3 至 3.6 节）：

1. 立项：主控写非形式陈述、出处、类别、依赖，出引文包（非形式陈述、逐字引文与课行号、相关裁定、接口约束页；不含 Lean 签名）。
2. 盲写双形式化：甲方主控（SafeCode），乙方 Mac 上的 `gemini-4-neon`，各自只看引文包。
3. 对撞：非作者（Mac 上的 `gpt-6.2-astra`）证等价或给分离路径。
4. 反例先行：非作者对拟证定理搜反例。
5. 独审封闸：`gpt-6.2-astra`，封闭的阻断清单。
6. 锁定：`decl` 角色的 PR 把新声明加进 `formal_math/Chan/Defs/` 并更新 `formal_math/statement-lock.json`。
7. 证明，8. 证明后审计：同其余各票。

## 与 #2296 的衔接

第二、三组会新增受锁声明，而 #2296 的收尾在 FM-10b 主控线程并行进行。新声明只增不改：不修改主干已有的受锁声明。底部的走势类型版要读一类、三类买卖点的判定；这些判定在 #2296 冻结输入汇总（https://github.com/Newchanlun/NewChanlun/issues/2296#issuecomment-7471485952 ）第一节里有待选口径，新声明把所用的判定作为显式参数或引用现行声明，不替 #2296 选口径。开 `decl` PR 之前在 #2296 留评论。

## 阶梯

用户选的三级，本票与 #2590 至 #2593 共用：第一级 Mac 上的 `gemini-4-neon`（`thought_level` 取 `high`）把一张票的冻结陈述跑一遍；第二级 Mac 上的 `gpt-6.2-astra`（`reasoningEffort` 取 `xhigh`）只重跑失败的；第三级主控在 SafeCode 本机串行重跑仍失败的；仍证不出的交不可证报告。每一级至多试两次。总计划第 3.8 节原文是五级（L0 至 L4），这里按用户的选择记成三级加报告。

## 验收

- 三组各有结论：入库定理（全限定名）、反例（内核见证），或未决（附不可证报告）。
- 第二、三组的对撞记录、独审记录与声明锁差分齐全；新声明的 `decl` PR 与证明的 `proof` PR 各自过七步闸门与非作者独立核验后合入。
- 本票贴出 W3 五张票的阶梯读数汇总：每一级的尝试数与通过数。

