# 票 #2484 结论草稿第二版闭合核对报告（R2）

VERDICT: BLOCK

核对对象：主控 Claude Fable 5.2 修订的结论草稿第二版全文；参照第一轮核对报告 `CHECK.md`（镜像 `wip/fm-pre-research-mirror` 提交 `282777d71cc4479895fc8ea8b0e0dd1424a2bbf5`）、草案 `pre-research/fm-pre-2484-b17/`（`90e9d0141026f332152de9c753445a178f5cb059`）、独审 `pre-research/fm-pre-2484-audit/`（`bb3f16fe276b3df5ab339583e5e6fed792ea9f76`）及 K4 试编产物与日志。

总体结论：第二版正文第一至五节及「证据」行全部核对为真，第一轮 10 处替换文字全部落实，三处记号中文化语义等价，新增第五节「落地试编」与 K4 实测完全一致。唯一阻断项位于标题行：将第一轮核对给出的替换文字数量误写为「11 处」（实际为「10 处」），属字面不属实的事实计数错误；将标题行「11 处」改为「10 处」后即可放行，无其他须改项。

## 逐项核对结果

### 1. 第一轮替换文字落地与三处记号中文化

核对结果：通过（10 处全部落地，语义不变）。

- 第一轮 `CHECK.md`「全部替换文字（改前与改后）」共 10 处（F3、F4、F6、F7、裁定 1、裁定 2、裁定 4、裁定 5、落地 1、更正 4），经逐字符比对：
  - F3、F7、裁定 1、裁定 2、裁定 5、落地 1、更正 4 共 7 处与 `CHECK.md` 改后原文逐字完全一致。
  - F4 两处微小排版调整：`ConsolDivEntry`/`DivOnline` 与 `TrendDiv`/`DivOnline` 中的斜杠改为顿号、`B0` 去除反引号，语义完全不变（顿号更明确为二者同真）。
  - F6 改动：将 `¬ B0` 改为「B0 为假」，将 `L`、`I`、`P`、`Lin` 改为「活性、惯性、一致正回复、线性回复」，将 `¬ B3` 改为「B3 为假」，并在 `B1_implies_B2` 前补出出处「草案」（核实该定理确位于草案 `BridgeEvidence.lean`）。
  - 裁定 4 改动：将两处 `Event`、`L`、`I`、`P`、`Lin` 改写为「事件、活性、惯性、一致正回复、线性回复」（第二处为「活性、惯性、一致正回复、线性回复」）。
- 对照 `Supplement.lean` 第 22 至 29 行核实：`Event` 为背驰判据与最近枢配准合取，`L` 为 `LivenessHyp`，`I` 为 `InertiaHyp`，`P` 为 `PullbackHyp`，`Lin` 为 `LinearPullbackHyp ... 1 0`。上述三处中文化与原记号逻辑等价，意思没有变化。
- 注记（不构成阻断）：`Lin` 在 `Supplement.lean` 中固定了参数 `κ = 1, slack = 0`；F4 已显式标出该参数，F6 与裁定 4 沿用「线性回复」简称，所指均为同一见证 `passed` 上的具体线性回复成立，不影响真假。

### 2. 上一轮判「为真」的 13 条核对

核对结果：内容全部为真（另注记逐字 diff 边界）。

- 核验边界说明：本地 `/Volumes/AgentStorage/fm/tmp/fm-pre-2484-check/` 及镜像 `282777d71c` 仅保存了 10 处须改条目的改前与改后原文及 23 条的核对要点表，未单独留存结论草稿第一版全文，因此本轮无法对未改动的 13 条（F1、F2、F5、F8、裁定 3、6、7、落地 2、3、更正 1、2、3、5）与第一版原稿执行字节级逐字 diff。
- 实质再核：已将第二版中这 13 条逐条对照 `CHECK.md` 第 167 至 191 行核对要点表及草案、独审源码逐一复查，每一条表述与所引定理、见证及事实均完全吻合且为真，未发现偏离或新增失真。

### 3. 新增第五节「落地试编」逐句核对

核对结果：全部通过（与 K4 实测与日志完全一致）。

- 第一条（编译与模块统计）：三个文件名（`Chan/Hypotheses/Dynamics.lean`、`Chan/Proofs/DynamicsCrossing.lean`、`ChanTest/DynamicsCrossingWitnesses.lean`）、零告警编过、`DynamicsCrossing.lean` 含 4 条越沿定理（`scalar_crossing`、`crossing_of_exhaustion_pullback_raw`、`crossing_of_exhaustion_pullback_budget`、`crossing_of_exhaustion_pullback`）加 1 条充分条件定理 `divReturnsToCenterHyp_of_exists_exhaustion_pullback`、`DynamicsCrossingWitnesses.lean` 含四个见证及 41 个非定理定义（36 `def` + 5 `abbrev`）与 11 条定理（4 公开 + 7 `private`）、两新模块均不导入 `ChanExplore` 或研究命名空间，逐项核实与 K4 及 `trial/` 源码完全一致。
- 第二条（语句锁差分）：对照 `logs/k4_lock_diff.json`，删 `Chan.Hypotheses.DivReturnsToCenterStmt`（`2d03d46f…`，全值 `2d03d46fa0a6412902f5eea0493d2fa32c2eadec2cff0d06f660ec2c13fe1964`）、增 `Chan.Hypotheses.DivReturnsToCenterHyp`（`be0f80cf…`，全值 `be0f80cfd2522f850737e0b8ac51ed546c3fd44597c756aed8642423cc15d64f`）、改 0 键、完整锁保持 3560 键（`Chan.Hypotheses.*` 保持 122 键），完全一致。
- 第三条（PR 文件清单与预检）：对照 `logs/k4_precheck.log` 与 `logs/k4_fm_audit_full.log`，`decl` PR 四个文件（`Dynamics.lean`、语句锁、两份台账）、`proof` PR 两个文件（`DynamicsCrossing.lean`、`DynamicsCrossingWitnesses.lean`），预检路径与形状规则均未拦下（`allowed=True`、`trusted_surface=False`、`shape_entry_issues=0`），完全一致。
- 第四条（环境限定）：准确保留「macOS 上的试编与审计程序实跑，不等于 Linux 七步门禁通过；七步由落地 PR 各自跑」的限定，完全一致。

### 4. 标题行与「证据」行核对

核对结果：标题行不属实（阻断）；「证据」行全部属实。

- 标题行：写作「已按第一轮核对的 11 处替换文字修订」，与事实不符。第一轮核对 `CHECK.md` 逐条核对表共 23 条，其中 13 条判「为真」、9 条判「须加限定」（F3、F4、F6、F7、裁定 1、裁定 2、裁定 4、落地 1、更正 4）、1 条判「不为真」（裁定 5），「全部替换文字（改前与改后）」共 **10 处**，不是 11 处。
- 「证据」行：逐项经 `git rev-parse` 与 `git ls-tree` 核实，全部属实：
  - 草案 `pre-research/fm-pre-2484-b17/`，镜像提交 `90e9d01410`（全 SHA `90e9d0141026f332152de9c753445a178f5cb059`），起草 `gemini-4-neon`；
  - 独审 `pre-research/fm-pre-2484-audit/`，镜像提交 `bb3f16fe27`（全 SHA `bb3f16fe276b3df5ab339583e5e6fed792ea9f76`），`gpt-6.2-astra`，含补证 `B17Audit`；
  - 第一轮核对 `pre-research/fm-pre-2484-check/`，镜像提交 `282777d71c`（全 SHA `282777d71cc4479895fc8ea8b0e0dd1424a2bbf5`），`gemini-4-neon`；
  - 基线主干 `6b25a7e9c4`（全 SHA `6b25a7e9c46ca791c81db1362922497113f2aaf3`）。

### 5. 通读全文复查

核对结果：除标题行「11 处」计数错误外，全文未发现其他不为真的句子、把充分条件写成必要条件的句子，或把本包约定写成原文要求的句子；正文中引用的全部草案、独审与试编 Lean 标识符均已在源码中核实存在且拼写一致。

## 须改之处（改前与改后原文）

**1. 标题行（计数不属实）**

改前：
## 结论草稿第二版（主控 Claude Fable 5.2 起草；已按第一轮核对的 11 处替换文字修订）

改后：
## 结论草稿第二版（主控 Claude Fable 5.2 起草；已按第一轮核对的 10 处替换文字修订）
