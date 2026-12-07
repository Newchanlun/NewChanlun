# #2337 正文区准入表增补候选批次（待非作者实物审）

基于 `origin/main`（`9e658f8ed2a578e534bd7bb80ae3526a41069411`）与冻结语料指纹 `b6a35574ed6db3625da6d18f4e11c8976874ba66b0e888362e1769483f0c0a0d`。规格沿用 `formal_math/sources/admit/SPEC.md`，现行 790 条准入表与两份钉选逐字节零改动。

## 两路独立盲标来源（互不可见）

- 甲路（`../pass-a/`）：Codex `gpt-6.2-sol`（`high`），分支 `evidence/2337-fm09d-pass-a` @ `8306551badc49762d7c53ff8608be03be919b1b5`（注：票面原列 Sonnet 5.5 medium，实际由独立 Codex 工位执行并如实登记）。51 条 `clean`、4 条 `trimmed`、22 条 `reject`。
- 乙路（`../pass-b/`）：Antigravity `gemini-4-neon`（`thought_level: high`），分支 `evidence/2337-fm09d-pass-b` @ `d0147e667c4508795d2673709b223c0ecb5466c6`，仅接收只读 `missing_lines.jsonl`（sha256 `f807f26e4f2a9aa9c88bea667327c6056849bc751f3bac0640534b1d37cfdfc5`），全程隔离 `pass-a/`。61 条 `clean`、4 条 `trimmed`、12 条 `reject`。

## 合并规则与结果

`merge.py` 按 `formal_math/sources/admit/candidate/merge.py` 同款规则对两路 `author_spans` 取字符交集（任一路剔除的字符均不准入，宁缺毋滥），再扣减 `adjudications.json` 实物审追加剔除区间（当前为空）。

- 共 77 条（含 #2316 点名的 `018:26` / id 1611 与 #2320 点名的 `018:36` / id 1612，两路均判 `clean`）。
- 两路完全一致 66 条（51 `clean`、3 `trimmed`、12 `reject`）；分歧 11 条（id `1624, 1625, 1643, 1644, 1646, 1650, 1654, 1660, 1678, 1679, 1681`，其中 8 条为甲路拒收的小标题/段首短题、1 条为 `048:22` 戏谑留白与编者删节判定差异、1 条为 `056:38` 正文归属存疑、1 条为 `077:58` 括号改边界存疑）。
- 严格交集结果：**51 条 `clean`、4 条 `trimmed`、22 条 `reject`**（准入非空作者片段共 55 条；全部 11 条分歧按交集取严处理并标 `passes_agree: false`）。

## 复跑核验命令

```sh
python3 -I fm09d-supplement/find_missing_maintext.py --check
python3 -I fm09d-supplement/pass-a/check_pass.py
python3 -I fm09d-supplement/pass-b/check_pass.py
python3 -I fm09d-supplement/candidate/merge.py --check
python3 -I formal_math/verification/gate11/check_admit_identity.py
```
