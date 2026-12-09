# PR #2720 追平主干后的非作者重绑定核验报告

重绑定核验：PASS

- 核验者：`gemini-4-neon / medium，Mac 独立进程，非追平作者`
- PR 链接：https://github.com/Newchanlun/NewChanlun/pull/2720
- 评论链接：https://github.com/Newchanlun/NewChanlun/pull/2720#issuecomment-7561710485
- 原已验收结论：https://github.com/Newchanlun/NewChanlun/pull/2720#issuecomment-7561356314
- `head_sha`：`6cedb9b0658b34e56d12c846653fa2ccbec2ac0a`
- `base_sha`：`756a98e5e25f353bee28e1c98a4d694d57d88a51`
- `base_branch`：`main`
- `patch_id`：`fafc12951f56a699fa177f125c85ad0ae37acc5d`
- `verified_head -> new_head`：`a1f3b033051d835c4ccebb15cc7a3ab2154a6eb4 -> 6cedb9b0658b34e56d12c846653fa2ccbec2ac0a`
- `verified_base -> new_base`：`6fd8e944a2048893c5fcc6058b3117702352b7b1 -> 756a98e5e25f353bee28e1c98a4d694d57d88a51`

## 结论说明

PR 改动与已验收版本逐字节相同，研究库与主线形式化两棵树与已验收版本相同，原 `PASS+NOTES`（https://github.com/Newchanlun/NewChanlun/pull/2720#issuecomment-7561356314 ）据此适用于 `new_head`。

## 阻断清单核验结果（六项全通过）

1. **谱系（通过）**
   - `git merge-base --is-ancestor 6fd8e944a2048893c5fcc6058b3117702352b7b1 a1f3b033051d835c4ccebb15cc7a3ab2154a6eb4`：退出码 `0`
   - `git merge-base --is-ancestor a1f3b033051d835c4ccebb15cc7a3ab2154a6eb4 6cedb9b0658b34e56d12c846653fa2ccbec2ac0a`：退出码 `0`
   - `git merge-base --is-ancestor 756a98e5e25f353bee28e1c98a4d694d57d88a51 6cedb9b0658b34e56d12c846653fa2ccbec2ac0a`：退出码 `0`
   - `git merge-base --is-ancestor 6fd8e944a2048893c5fcc6058b3117702352b7b1 756a98e5e25f353bee28e1c98a4d694d57d88a51`：退出码 `0`
   - `git ls-remote origin refs/heads/main`：退出码 `0`，返回 `756a98e5e25f353bee28e1c98a4d694d57d88a51`
   - `git merge-base --is-ancestor 756a98e5e25f353bee28e1c98a4d694d57d88a51 756a98e5e25f353bee28e1c98a4d694d57d88a51`：退出码 `0`

2. **改动面与 patch-id（通过）**
   - `git diff --name-only <new_base> <new_head>` 与 `git diff --name-only <verified_base> <verified_head>` `cmp -s` 退出码 `0`（均含 11 个文件：10 个 `formal_lab/` 下 Lean 文件与 `formal_lab/ledger.jsonl`）。
   - `git diff --raw --no-renames --no-abbrev <new_base> <new_head>` 与 `git diff --raw --no-renames --no-abbrev <verified_base> <verified_head>` `cmp -s` 退出码 `0`。
   - `git diff <new_base> <new_head> | git patch-id --stable` 退出码 `0`，输出 `fafc12951f56a699fa177f125c85ad0ae37acc5d`，与已验收值一致。

3. **研究库、主线形式化与工作流（通过）**
   - `git diff --name-only <verified_base> <new_base> -- formal_lab formal_math scripts .github/workflows/formal-lab.yml .github/workflows/formal-math.yml` 退出码 `0`，输出为空（0 行）。
   - `git rev-parse --verify <new_head>:formal_lab` 与 `<verified_head>:formal_lab` 退出码均为 `0`，树 ID 均为 `6c335b8b25ded02eee9c93d8236c547684bcfd5e`。
   - `git rev-parse --verify <new_head>:formal_math` 与 `<verified_head>:formal_math` 退出码均为 `0`，树 ID 均为 `1b16837747033fa8a0829fee40eb63dd5c1c08ec`。

4. **新头检查（通过）**
   - 查询命令：`gh api --paginate "repos/Newchanlun/NewChanlun/commits/6cedb9b0658b34e56d12c846653fa2ccbec2ac0a/check-runs?per_page=100"`（退出码 `0`）。
   - `ci-ok`：check-run ID `148552100288`，App `15368`，`completed/success`（2026-12-09T18:25:19Z）。
   - `DevSkim`：check-run ID `148549640331`，App `15368`，`completed/success`（2026-12-09T18:22:34Z）。
   - `formal-lab`：check-run ID `148549640272`，App `15368`，`completed/success`（2026-12-09T18:32:35Z）。

5. **台账（通过）**
   - `git show <new_head>:formal_lab/ledger.jsonl`（退出码 `0`）行数：`527`。
   - 与 `git show <verified_head>:formal_lab/ledger.jsonl`（退出码 `0`）做 `cmp -s` 退出码 `0`（逐字节相同）。

6. **人工确认路径（通过）**
   - `<verified_base>..<new_base>` 改动 14 条路径，`<new_base>..<new_head>` 改动 11 条路径。
   - 按 `new_head:.agents/playbooks/shipping.md` 所列「实盘下单与资金」与「密钥与凭证」路径正则核对，两类命中数均为 `0`。

## 观察

- 核验结束时远端 `refs/heads/main` 仍为 `756a98e5e25f353bee28e1c98a4d694d57d88a51`，未在 `new_base` 之后继续前进。
- 追平合入的主干提交（#2717、#2719、#2721、#2722）改动位于 `.github/scripts/`、`.github/workflows/ci.yml`、`rust/src/bin/s_session_v3/writer_cli.rs` 与 `s_session/`，与本 PR 改动的 `formal_lab/` 无交集。

## 留痕文件

- 核对脚本：`verify_git_checks.sh`
- Git 核对日志：`git_checks.log`
- Check-runs 日志：`check_runs.json`
- PR 评论正文：`pr_comment.md`
