# PR #2728 非作者重绑定核验报告

重绑定核验：PASS

## 基本信息

- 仓库：`Newchanlun/NewChanlun`
- PR：https://github.com/Newchanlun/NewChanlun/pull/2728
- 评论链接：https://github.com/Newchanlun/NewChanlun/pull/2728#issuecomment-7570299794
- 原验收结论链接：https://github.com/Newchanlun/NewChanlun/pull/2728#issuecomment-7569964325
- verifier：`gemini-4-neon / medium，Mac 独立进程，非追平作者`
- `head_sha`：`0877a9f7b8965d6713f05a45a3d7eea3372c821f`
- `base_sha`：`be33c71054fd4473c18ef4f9968ebc760bcebbd5`
- `base_branch`：`main`
- `patch_id`：`6219a6a4a314edb2ae6ab04b12e052788eb26de3`（已验收值：`047abee067b34d8b77db23a7abb525302436662a`）
- `verified_head -> new_head`：`837fdc93731e5753fdb35ba05a2faac7aebd3a1c -> 0877a9f7b8965d6713f05a45a3d7eea3372c821f`
- `verified_base -> new_base`：`6fd8e944a2048893c5fcc6058b3117702352b7b1 -> be33c71054fd4473c18ef4f9968ebc760bcebbd5`

## 结论说明

PR 改动除台账上下文外与已验收版本逐字节相同，台账按条目名合并正确，研究库在新主线上通过，原 `PASS+NOTES`（https://github.com/Newchanlun/NewChanlun/pull/2728#issuecomment-7569964325）据此适用于 `0877a9f7b8965d6713f05a45a3d7eea3372c821f`。

## 阻断清单逐项结果

1. 谱系：通过；在 OrbStack Linux 无 blob 克隆中运行 `verify_rebind.py`，执行 `git --no-pager merge-base --is-ancestor` 对四对提交及 `(new_base, origin/main)` 校验，并执行 `git --no-pager ls-remote origin refs/heads/main`（读得 `be33c71054fd4473c18ef4f9968ebc760bcebbd5`），全部退出码 0。
2. PR 本身字节：通过；`git --no-pager diff --name-only` 两侧均为 13 个相同路径；`git --no-pager diff --raw --no-renames --no-abbrev -- . ':!formal_lab/ledger.jsonl'` 逐字节一致；`git --no-pager diff -U0 -- formal_lab/ledger.jsonl` 新增 150 行、删除 0 行，排序后与已验收版本新增 150 行逐字节一致；`patch_id` 为 `6219a6a4a314edb2ae6ab04b12e052788eb26de3`（已验收值 `047abee067b34d8b77db23a7abb525302436662a`）；全部退出码 0。
3. 追平引入的形式化改动：通过；`scripts`、`.github/workflows/formal-lab.yml`、`.github/workflows/formal-math.yml` 无改动；`formal_math/` 的 `--diff-filter=MDRT` 为空（仅新增 6 个文件）；`formal_lab` 的提交列表恰为 `091ae68fa907c77d3bdc802e00765bd58bfc0bfb`（#2720）、`a39ce54c533a148bcb4d9bf4053afd927cc5fbc3`（#2723）、`332aad854eddfc4e79bf2f9fc4427e20de81840d`（#2724）、`71b85f9ff3cfeaf26ff053a489f1ba4845c034c3`（#2727）四条；全部退出码 0。
4. 台账合并：通过；`git --no-pager show 0877a9f7b8965d6713f05a45a3d7eea3372c821f:formal_lab/ledger.jsonl` 共 841 行（`new_base` 691 行加 150 行），每行均为合法 JSON，按 `name` 字段严格升序且无重名，`new_base` 全部 691 行原样保序保留，其余 150 行恰为已验收新增行；退出码 0。
5. 新头检查：通过；`gh api --paginate "repos/Newchanlun/NewChanlun/commits/0877a9f7b8965d6713f05a45a3d7eea3372c821f/check-runs?per_page=100"` 经 `verify_checks.py` 校验，三项均为 App `15368` 的 `completed/success`：`ci-ok`（ID `148776884032`）、`DevSkim`（ID `148775108893`）、`formal-lab`（ID `148775108916`）；退出码 0。
6. 人工确认路径：通过；`git --no-pager diff --raw -z --no-renames --no-abbrev` 扫描 `<verified_base>..<new_base>`（110 路径）与 `<new_base>..<new_head>`（13 路径），按 `new_base:.agents/playbooks/shipping.md` 中的「实盘下单与资金」与「密钥与凭证」两类规则均命中 0 条；退出码 0。

## 观察

- 核验结束时远端 `origin/main` 仍为 `be33c71054fd4473c18ef4f9968ebc760bcebbd5`，与 `new_base` 相同，主干未继续前进。
- `verified_base..new_base` 期间 `formal_math/` 仅新增 6 个文件，无修改、删除或改名。
- `patch_id` 由 `047abee067b34d8b77db23a7abb525302436662a` 变为 `6219a6a4a314edb2ae6ab04b12e052788eb26de3`，原因仅为台账合并后上下文行变化，符合预期。

## 留档文件

- `REPORT.md`：本报告
- `pr_comment.md`：PR #2728 评论正文
- `verify_rebind.py`：第 1、2、3、4、6 项及 `patch_id` 核对脚本
- `verify_git.log` 与 `verify_git_results.json`：Git 侧核对输出日志与结构化结果
- `verify_checks.py`：第 5 项 check-runs 核对脚本
- `check-runs.json`、`verify_checks.log` 与 `verify_checks_results.json`：新头 check-runs 原始响应与核对结果
