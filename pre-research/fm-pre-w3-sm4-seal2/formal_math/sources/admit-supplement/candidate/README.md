# #2337 正文区准入表增补候选批次（R4）

本批次迁自证据分支 `evidence/2337-fm09d-candidate@55a432883de1fa5750c44a211b90c1ea26a0bd7b`，该版本经 GPT-6.2 Astra `xhigh` R4 独立实物审，结论为 `VERDICT: PASS`。原 790 条准入表所在的 [`formal_math/sources/admit/`](../../admit/) 逐字节零改动；Gate 11 的增补表钉选另走后续 `infra/` 受信步骤。

发现阶段冻结的主干版本为 `9e658f8ed2a578e534bd7bb80ae3526a41069411`，语料指纹为 `b6a35574ed6db3625da6d18f4e11c8976874ba66b0e888362e1769483f0c0a0d`。规格沿用 [原准入规格](../../admit/SPEC.md)。

## R4 变更说明（回应 Astra R3 解析器阻断）

- 统一 `find_missing_maintext.py` 的单行水平空白处理（`[^\S\r\n]`，覆盖全角空格 `U+3000`、制表符等且绝不跨行），并在 `FULL_CONTINUATION` 第二端显式允许正本博文路径前缀 `(?:(?:\./)?docs/chanlun/text/blog/)?`（仅配 `-第N课.md` 文件名，不放行非正本副本路径）；`--selftest` 扩至 17 组用例覆盖全角空格、正本路径前缀及对应跨课/跨行负例。重建后 `missing_lines.jsonl` 与 `supplement_candidate.jsonl` 仍与 R2/R3 逐字节完全一致。

## R3 变更说明（回应 Astra R2 两项阻断）

- 修复 `find_missing_maintext.py` 中 `FULL_CONTINUATION` 与短续行 `CONTINUATION` 的匹配优先级与负向前瞻（先识别完整课号端点，同课展开、异课立即中止；短续行排除后接 `课`），新增 `--selftest` 并在 `--check` 内强制执行 9 组回归用例，锁定 `第54课:54 至 54课:58` 展开为 `054:54–58`、`033:24/54课:56` 不产生 `033:54`。修复后冻结清单 `missing_lines.jsonl` 与合并候选 `supplement_candidate.jsonl` 与 R2 逐字节完全一致（79 条，247 处引用，sha256 `b72681566c3a980f276ac808ac3dbfda4b775ff5f5c8a56bc048feacbc23219d`）。
- 更正 `DISCOVERY.md` 中 `FM-MASTER-PLAN-v2.md` 指到的缺录课行数由 `1` 改为实测 `4`（含 `101:30`/`101:34`/`101:36`，与登记册主册重叠，两源并集仍为 `13`），并在 `pass-a/README.md` 与 `pass-b/README.md` 前段显式标明 R1 77 条与旧 id 为历史记录。

## R2 变更说明（回应 Astra R1 唯一阻断）

- 修复 `find_missing_maintext.py` 中同课两端全限定范围（如 `033:24 至 033:30`、`054:54 至 054:58`）仅取端点的问题，重建 `missing_lines.jsonl` 共 **79 条、247 处引用**（sha256 `b72681566c3a980f276ac808ac3dbfda4b775ff5f5c8a56bc048feacbc23219d`），补出 `033:28`（id `1632`）与 `054:56`（id `1655`）两行。
- 原 77 条甲、乙两路结论严格按 `(lesson, line, quote_bytes)` 绑定迁移至新序号，未按裸 id 搬运；新增 2 行经跨家族独立盲标（甲路 Codex `gpt-6.2-sol`、乙路 Gemini 4 Neon，互不可见，输入 sha256 `6350a5e7a2abb58690368558d954943f6db64b9e793db0c63269ac0034eb75f2`）两路完全一致：`033:28 -> reject/non_body`、`054:56 -> clean/none`。

## 两路独立盲标来源（互不可见）

- 甲路（`../pass-a/`）：Codex `gpt-6.2-sol`（原 77 条见 `8306551bad` + R2 增量 2 行独立盲标）。52 条 `clean`、4 条 `trimmed`、23 条 `reject`。
- 乙路（`../pass-b/`）：Antigravity `gemini-4-neon`（原 77 条见 `d0147e667c` + R2 增量 2 行独立盲标）。62 条 `clean`、4 条 `trimmed`、13 条 `reject`。

## 合并规则与结果

`merge.py` 对两路 `author_spans` 取字符交集（任一路剔除的字符均不准入），再扣减 `adjudications.json` 实物审追加剔除区间（R1 实物审确认为 `exclude=[]`）。

- 共 79 条（含 `018:26` / id `1611`、`018:36` / id `1612` 与 R2 新增 `054:56` / id `1655`，两路均判 `clean`；R2 新增 `033:28` / id `1632` 两路均判 `reject/non_body`）。
- 两路完全一致 68 条（52 `clean`、3 `trimmed`、13 `reject`）；分歧 11 条（1624 (029:28), 1625 (029:36), 1644 (043:28), 1645 (043:32), 1647 (044:22), 1651 (048:22), 1656 (056:38), 1662 (077:58), 1680 (101:26), 1681 (101:30), 1683 (101:36)）。
- 严格交集结果：**52 条 `clean`、4 条 `trimmed`、23 条 `reject`**（准入非空作者片段共 56 条）。

## 复跑核验

在仓库根运行；如缺冻结 Git 对象，先按 [发现清单的复跑说明](../DISCOVERY.md#复跑) 获取。最后一条只核验原准入表与语料身份。

```sh
python3 -I formal_math/sources/admit-supplement/find_missing_maintext.py --check
python3 -I formal_math/sources/admit-supplement/pass-a/check_pass.py
python3 -I formal_math/sources/admit-supplement/pass-b/check_pass.py
python3 -I formal_math/sources/admit-supplement/candidate/merge.py --check
(cd formal_math/sources/admit-supplement && shasum -a 256 -c SHA256SUMS)
python3 -I formal_math/verification/gate11/check_admit_identity.py --rev HEAD
```
