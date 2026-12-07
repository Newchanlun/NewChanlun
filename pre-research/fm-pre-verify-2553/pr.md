## 目的

给 #2323（FM-10f：Audit 清单 46 组与 `Chan/Audit/Literal/`）收口时，盘点与非作者独审查出台账和字面层文档串里有三类文字问题。本 PR 只改这些文字，不改任何声明。

Refs #2323

## 改动

共 51 条精确子串替换，涉及 `formal_math/formalization.yaml`、`formal_math/HISTORY.md` 与 `formal_math/Chan/Audit/Literal/` 的四个文件。

| 类别 | 条数 | 内容 |
|---|---:|---|
| 指定引文不是连续原话 | 3 | B-5 的 `017:40` 跳过了中间的「“一分为二”」；B-14 的 `054:60` 跳过了一个星号，台账与 `SignalsAndLevels.lean` 文档串各一处。改摘正本同一行内的连续原话。 |
| 叙述引号仅差空格或逗号 | 7 | 恢复为正本写法，例如 `低点不跌破 ZG` 改为 `低点不跌破ZG`。 |
| 叙述引号是缩写或改写 | 28 | 换成正本对应行的连续原话；找不到合适原话的去掉引号并标明是大意。 |
| 过时或时态不符的句子 | 13 | B-1、B-4、B-11、B-21、B-24、B-38 的命题正文或修订段小标题，改为与同条修订段和主干声明一致的说法。 |

带明示省略号的 6 处节引，省略号两侧各自是正本连续原话，保留不动。

四个 Lean 文件只动文档串与注释，不动任何声明的陈述或定义体。

## 出处

- 盘点报告（`gpt-6.2-astra`）：分支 `wip/fm-pre-research-mirror` 提交 `1c1be3c95033763bf050b0ba8e4c02034a118c99` 的 `pre-research/fm-close-2323/CLOSEOUT.md`。
- 独审与替换清单草稿（`gemini-4-neon`，非盘点作者）：同分支提交 `8d91ecefe6397e6ab8eefbd9b6045c70e2eeebd0` 的 `pre-research/fm-pre-close-2323-audit/`，其中 `REPLACEMENTS.md` 是 51 条草稿，`logs/replacements_validated.json` 是机读版。
- 主控对草稿的改动只有一处：`R-42`、`R-43`（B-1）草稿把「三套独立 BlockRule 实例」改成了「三套基础」，本 PR 保留「独立」，不引入新限定词。其余 49 条照草稿应用。

## 已做的检查

- 51 条原文子串在各自文件里各恰好出现一次，应用后 `git diff --stat` 为 6 个文件、46 行增、46 行删。
- 草稿带的 34 个引文片段，逐个核对是博文正本 `docs/chanlun/text/blog/` 对应课行的连续子串。
- `formalization.yaml` 解析为 46 条；`history_revision` 与 `HISTORY.md` 去掉反引号和加粗标记后 35 条逐条一致。
- SafeCode VPS 上对改后的包做了 `lake build --wfail` 预检：3702 个作业，退出码 0，零警告。这只是编译预检，七步闸门由 CI 与 Mac 侧核验负责。

## 未做

- 没有在本机跑七步闸门（VPS 上只能跑到第 5 步）。
- 没有刷新 `.github/devskim-reviewed-1488.json`：本 PR 不改语句锁；若 `DevSkim` 报新增结果，再按 `scripts/devskim_reviewed_false_positives.py` 的流程在 Mac 上刷新。
- 目标状态为「已否证」的 7 组、11 个字面命题的否定证明不在本 PR 范围；独审已在仓外逐个证出，入库另开票。

🤖 Generated with [Claude Code](https://claude.com/claude-code)
