重绑定核验：PASS

verifier: gemini-4-neon / medium，Mac 独立进程，非追平作者
head_sha: bdd15c5a09e6917caeb240ff3057c1429e353285
base_sha: 2663371682bef0190d9b2f47372d38bd724701f3
base_branch: main
patch_id: 2cf92df2d26a69efb69c41a4a473aefd9c7fc593（已验收值：f1ac3b0db952372a50ed1104af010876f7e0d790）
verified_head -> new_head: ccc438ab1155907abacfb4180b8feb335d0d4c40 -> bdd15c5a09e6917caeb240ff3057c1429e353285
verified_base -> new_base: 6fd8e944a2048893c5fcc6058b3117702352b7b1 -> 2663371682bef0190d9b2f47372d38bd724701f3

PR 改动除台账上下文外与已验收版本逐字节相同，台账按条目名合并正确，研究库在新主线上通过，原 `PASS+NOTES`（https://github.com/Newchanlun/NewChanlun/pull/2724#issuecomment-7563657213）据此适用于 `new_head`。

1. 谱系：通过；`git merge-base --is-ancestor` 四对均退出 0，`git ls-remote origin refs/heads/main` 退出 0（返回 `2663371682bef0190d9b2f47372d38bd724701f3`，与 `new_base` 相同，祖先校验退出 0）。
2. PR 本身字节：通过；`git diff --name-only`（均退出 0，同为 13 个文件）、排除台账后的 `git diff --raw --no-renames --no-abbrev -- . ':!formal_lab/ledger.jsonl'`（均退出 0，逐字节相同）、台账 `git diff -U0 -- formal_lab/ledger.jsonl`（均退出 0，0 删除行，71 新增行排序后逐字节相同）。
3. 追平引入的形式化改动：通过；`git diff --name-only <verified_base> <new_base> -- scripts .github/workflows/formal-lab.yml .github/workflows/formal-math.yml` 退出 0 且为空，`git diff --name-only --diff-filter=MDRT <verified_base> <new_base> -- formal_math` 退出 0 且为空，`git log --format=%H <verified_base>..<new_base> -- formal_lab` 退出 0 且恰为 `a39ce54c533a148bcb4d9bf4053afd927cc5fbc3`（#2723）与 `091ae68fa907c77d3bdc802e00765bd58bfc0bfb`（#2720）。
4. 台账合并正确性：通过；`git show <new_head>:formal_lab/ledger.jsonl` 与 `git show <new_base>:formal_lab/ledger.jsonl` 均退出 0，行数 631（560 + 71），每行合法 JSON，按 `name` 严格升序无重名，`new_base` 全部 560 行原样保序出现，其余 71 行恰为已验收新增行。
5. 新头检查：通过；`gh api --paginate "repos/Newchanlun/NewChanlun/commits/bdd15c5a09e6917caeb240ff3057c1429e353285/check-runs?per_page=100"` 退出 0，`ci-ok`（ID `148614354378`）、`DevSkim`（ID `148612026049`）、`formal-lab`（ID `148612027194`）均由 App `15368` 报 `completed/success`。
6. 人工确认路径：通过；`git diff --raw -z --no-renames --no-abbrev` 枚举 `<verified_base>..<new_base>`（34 路径）与 `<new_base>..<new_head>`（13 路径）均退出 0，对照 `.agents/playbooks/shipping.md` 的「实盘下单与资金」与「密钥与凭证」两类规则，命中 0 条。

## 观察

- 核验期间 `origin/main` 仍停留在 `2663371682bef0190d9b2f47372d38bd724701f3`，与 `new_base` 一致，未继续前进。
- `<verified_base>..<new_base>` 在 `formal_math/` 下仅新增 4 个 Lean 文件（来自 #2726：`BaseInstanceBasics.lean`、`SignalBasics.lean`、`BaseInstanceWitnesses.lean`、`SignalWitnesses.lean`），无修改、删除或改名。
- `new_head` 上除三项目标检查均已 `completed/success` 外，非必需汇总检查 `rust-green` 在核验结束时仍处于运行中，不影响本轮六项阻断判定。
