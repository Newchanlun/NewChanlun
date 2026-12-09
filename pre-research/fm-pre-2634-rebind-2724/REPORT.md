# PR #2724 非作者重绑定核验报告

- 结论：重绑定核验：PASS
- verifier：gemini-4-neon / medium，Mac 独立进程，非追平作者
- PR：https://github.com/Newchanlun/NewChanlun/pull/2724
- 核验评论：https://github.com/Newchanlun/NewChanlun/pull/2724#issuecomment-7564097997
- 原独审记录：https://github.com/Newchanlun/NewChanlun/pull/2724#issuecomment-7563657213
- head_sha：`bdd15c5a09e6917caeb240ff3057c1429e353285`
- base_sha：`2663371682bef0190d9b2f47372d38bd724701f3`
- base_branch：`main`
- patch_id：`2cf92df2d26a69efb69c41a4a473aefd9c7fc593`（已验收值：`f1ac3b0db952372a50ed1104af010876f7e0d790`）
- verified_head -> new_head：`ccc438ab1155907abacfb4180b8feb335d0d4c40 -> bdd15c5a09e6917caeb240ff3057c1429e353285`
- verified_base -> new_base：`6fd8e944a2048893c5fcc6058b3117702352b7b1 -> 2663371682bef0190d9b2f47372d38bd724701f3`

## 六项阻断清单核验结果

1. 谱系：通过。在 OrbStack 无 blob 克隆中运行 `git merge-base --is-ancestor`，四对关系均退出 0；`git ls-remote origin refs/heads/main` 退出 0 并返回 `2663371682bef0190d9b2f47372d38bd724701f3`（等于 `new_base`，祖先校验退出 0）。
2. PR 本身字节：通过。`git diff --name-only` 两侧均退出 0 且同为 13 个文件；排除 `formal_lab/ledger.jsonl` 后 `git diff --raw --no-renames --no-abbrev` 逐字节相同；台账 `git diff -U0` 无删除行，71 条新增行排序后与已验收版本逐字节相同。
3. 追平引入的形式化改动：通过。`scripts`、`.github/workflows/formal-lab.yml`、`.github/workflows/formal-math.yml` 差异为空；`formal_math` 的 `--diff-filter=MDRT` 差异为空（仅来自 #2726 的 4 个新增 Lean 文件）；`git log --format=%H <verified_base>..<new_base> -- formal_lab` 恰为 `a39ce54c533a148bcb4d9bf4053afd927cc5fbc3`（#2723）与 `091ae68fa907c77d3bdc802e00765bd58bfc0bfb`（#2720）。
4. 台账合并正确性：通过。`new_head:formal_lab/ledger.jsonl` 共 631 行（`new_base` 560 行 + 71 行），每行合法 JSON，按 `name` 字段严格升序且无重名，`new_base` 全部 560 行原样保序出现，其余 71 行恰为本 PR 已验收新增行。
5. 新头检查：通过。`gh api --paginate "repos/Newchanlun/NewChanlun/commits/bdd15c5a09e6917caeb240ff3057c1429e353285/check-runs?per_page=100"` 退出 0，`ci-ok`（ID `148614354378`）、`DevSkim`（ID `148612026049`）、`formal-lab`（ID `148612027194`）均由 App `15368` 报 `completed/success`。
6. 人工确认路径：通过。枚举 `<verified_base>..<new_base>`（34 路径）与 `<new_base>..<new_head>`（13 路径），对照 `.agents/playbooks/shipping.md` 中的「实盘下单与资金」与「密钥与凭证」两类路径规则，命中 0 条。

## 观察

- 核验结束时 `origin/main` 仍为 `2663371682bef0190d9b2f47372d38bd724701f3`，与 `new_base` 一致。
- `<verified_base>..<new_base>` 共 7 个提交，其中 `formal_math/` 仅新增 4 个文件（#2726），`formal_lab/` 仅含 #2720 与 #2723 两个已验收 squash 提交。
- `new_head` 上非必需汇总检查 `rust-green` 在核验结束时仍在运行，不影响阻断清单第 5 项通过。

## 留存文件

- `verify_rebind.py`：第 1、2、3、4、6 项核对脚本
- `verify_git.json`：上述脚本结构化输出日志
- `check-runs.json`：`new_head` 检查运行原始返回
- `pr_comment.md`：发送至 PR #2724 的评论正文
- `REPORT.md`：本报告
