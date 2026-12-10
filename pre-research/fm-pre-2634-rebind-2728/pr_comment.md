重绑定核验：PASS
verifier: gemini-4-neon / medium，Mac 独立进程，非追平作者
head_sha: 0877a9f7b8965d6713f05a45a3d7eea3372c821f
base_sha: be33c71054fd4473c18ef4f9968ebc760bcebbd5
base_branch: main
patch_id: 6219a6a4a314edb2ae6ab04b12e052788eb26de3（已验收值：047abee067b34d8b77db23a7abb525302436662a）
verified_head -> new_head: 837fdc93731e5753fdb35ba05a2faac7aebd3a1c -> 0877a9f7b8965d6713f05a45a3d7eea3372c821f
verified_base -> new_base: 6fd8e944a2048893c5fcc6058b3117702352b7b1 -> be33c71054fd4473c18ef4f9968ebc760bcebbd5

PR 改动除台账上下文外与已验收版本逐字节相同，台账按条目名合并正确，研究库在新主线上通过，原 `PASS+NOTES`（https://github.com/Newchanlun/NewChanlun/pull/2728#issuecomment-7569964325）据此适用于 `0877a9f7b8965d6713f05a45a3d7eea3372c821f`。

1. 谱系：通过；命令 `git --no-pager merge-base --is-ancestor` 对四对提交及 `(new_base, origin/main)` 校验与 `git --no-pager ls-remote origin refs/heads/main`（读得 `be33c71054fd4473c18ef4f9968ebc760bcebbd5`），全部退出码 0。
2. PR 本身字节：通过；命令 `git --no-pager diff --name-only`、`git --no-pager diff --raw --no-renames --no-abbrev -- . ':!formal_lab/ledger.jsonl'` 与 `git --no-pager diff -U0 -- formal_lab/ledger.jsonl` 比对（13 个文件一致，非台账差分逐字节一致，台账新增 150 行、删除 0 行且排序后逐字节一致），全部退出码 0。
3. 追平引入的形式化改动：通过；命令 `git --no-pager diff --name-only <verified_base> <new_base> -- scripts .github/workflows/formal-lab.yml .github/workflows/formal-math.yml`（空）、`git --no-pager diff --name-only --diff-filter=MDRT <verified_base> <new_base> -- formal_math`（空）与 `git --no-pager log --format=%H <verified_base>..<new_base> -- formal_lab`（恰为 `091ae68fa907c77d3bdc802e00765bd58bfc0bfb`、`a39ce54c533a148bcb4d9bf4053afd927cc5fbc3`、`332aad854eddfc4e79bf2f9fc4427e20de81840d`、`71b85f9ff3cfeaf26ff053a489f1ba4845c034c3` 四条），全部退出码 0。
4. 台账合并：通过；命令 `git --no-pager show <new_head>:formal_lab/ledger.jsonl` 经 `verify_rebind.py` 校验（841 行 = 691 + 150，全行合法 JSON，按 `name` 严格升序无重名，`new_base` 691 行原样保序出现，其余 150 行恰为已验收新增行），退出码 0。
5. 新头检查：通过；命令 `gh api --paginate "repos/Newchanlun/NewChanlun/commits/0877a9f7b8965d6713f05a45a3d7eea3372c821f/check-runs?per_page=100"` 经 `verify_checks.py` 校验，三项均为 App `15368` 的 `completed/success`：`ci-ok`（ID `148776884032`）、`DevSkim`（ID `148775108893`）、`formal-lab`（ID `148775108916`），退出码 0。
6. 人工确认路径：通过；命令 `git --no-pager diff --raw -z --no-renames --no-abbrev` 扫描 `<verified_base>..<new_base>`（110 路径）与 `<new_base>..<new_head>`（13 路径），按 `.agents/playbooks/shipping.md` 对照「实盘下单与资金」与「密钥与凭证」规则均命中 0 条，退出码 0。

### 观察

- 核验结束时远端 `origin/main` 仍为 `be33c71054fd4473c18ef4f9968ebc760bcebbd5`，与 `new_base` 一致，主干未继续前进。
- `verified_base..new_base` 期间 `formal_math/` 仅新增 6 个文件，无任何修改、删除或改名。
- `patch_id` 由 `047abee067b34d8b77db23a7abb525302436662a` 变为 `6219a6a4a314edb2ae6ab04b12e052788eb26de3`，仅因 `formal_lab/ledger.jsonl` 合并后的上下文行变化所致，符合预期。
