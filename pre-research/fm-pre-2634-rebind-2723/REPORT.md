# PR #2723 追平主干并合并台账后的非作者重绑定核验报告

重绑定核验：PASS

## 基本信息

- 仓库：`Newchanlun/NewChanlun`
- PR：`https://github.com/Newchanlun/NewChanlun/pull/2723`
- PR 评论：`https://github.com/Newchanlun/NewChanlun/pull/2723#issuecomment-7562476922`
- verifier：`gemini-4-neon / medium，Mac 独立进程，非追平作者`
- `head_sha`：`424c8be18cb40e472d97c055ff43427ba0881c70`
- `base_sha`：`091ae68fa907c77d3bdc802e00765bd58bfc0bfb`
- `base_branch`：`main`
- `patch_id`：`ff9b544c1deeb35d96ec7b351754ece95730ea10`（已验收值：`b9a205bd63ebbf0db37648e1338872c1d0cdaab3`）
- `verified_head -> new_head`：`f7bc66285fad46a1ba6d31d5fb56449ed2c084f4 -> 424c8be18cb40e472d97c055ff43427ba0881c70`
- `verified_base -> new_base`：`6fd8e944a2048893c5fcc6058b3117702352b7b1 -> 091ae68fa907c77d3bdc802e00765bd58bfc0bfb`
- 原 `PASS+NOTES` 链接：`https://github.com/Newchanlun/NewChanlun/pull/2723#issuecomment-7562116140`

## 结论说明

PR 改动除台账上下文外与已验收版本逐字节相同，台账按条目名合并正确，研究库在新主线上通过，原 `PASS+NOTES` 据此适用于 `424c8be18cb40e472d97c055ff43427ba0881c70`。

## 六项阻断清单核验记录

1. 谱系：通过。`git merge-base --is-ancestor` 四对均退出 0；`git ls-remote origin refs/heads/main` 退出 0，返回 `091ae68fa907c77d3bdc802e00765bd58bfc0bfb`（与 `new_base` 相同），祖先检查退出 0。
2. PR 本身字节一致性：通过。`git diff --name-only` 两段均为相同 6 个文件（退出 0/0）；排除 `formal_lab/ledger.jsonl` 后 `git diff --raw --no-renames --no-abbrev` 逐字节相同（退出 0/0）；台账差分无删除行，33 条新增行排序后与已验收版本逐字节一致（退出 0/0）；`git patch-id --stable` 复算结果与预期一致。
3. 追平形式化隔离：通过。`git diff --name-only <verified_base> <new_base> -- formal_math scripts .github/workflows/formal-lab.yml .github/workflows/formal-math.yml` 为空（退出 0）；`git log --format=%H <verified_base>..<new_base> -- formal_lab` 仅列出 `091ae68fa907c77d3bdc802e00765bd58bfc0bfb`（退出 0）；`git rev-parse <new_head>:formal_math` 与 `<verified_head>:formal_math` 均为 `1b16837747033fa8a0829fee40eb63dd5c1c08ec`（退出 0/0）。
4. 台账合并正确性：通过。`new_base` 台账 527 行，`new_head` 台账 560 行（527 + 33，退出 0/0）；全部 560 行为合法 JSON，按 `name` 严格升序且无重名；`new_base` 的 527 行原样保序出现，其余 33 行恰为本 PR 已验收新增行。
5. 新头检查：通过。`gh api --paginate "repos/Newchanlun/NewChanlun/commits/424c8be18cb40e472d97c055ff43427ba0881c70/check-runs?per_page=100"` 退出 0；`ci-ok`（ID `148572263607`）、`DevSkim`（ID `148569874491`）、`formal-lab`（ID `148569875282`）均由 App `15368` 报 `completed/success`。
6. 人工确认路径：通过。`git diff --raw -z --no-renames --no-abbrev` 枚举 `verified_base..new_base`（25 路径，退出 0）与 `new_base..new_head`（6 路径，退出 0），对照 `.agents/playbooks/shipping.md` 中的「实盘下单与资金」与「密钥与凭证」两类路径均零命中。

## 观察

- 核验期间远端 `origin/main` 保持在 `091ae68fa907c77d3bdc802e00765bd58bfc0bfb`，与 `new_base` 一致。
- `verified_base..new_base` 包含 `rust/src/bin/s_session_v3/writer_cli.rs`、`s_session/`、`.github/workflows/ci.yml` 及 `.github/scripts/` 下分片脚本，均未命中人工确认两类路径。

## 归档文件

- `verify_rebind.py`：Git 谱系、字节一致性、形式化隔离、台账合并与人工确认路径核对脚本
- `verify_git.json`：上述脚本的完整结构化输出
- `check_ci.py`：新头 check-run 查询与校验脚本
- `check-runs.json`：新头完整 check-runs 原始响应
- `check_ci_final.json`：新头三项必需检查最终校验输出
- `pr_comment.md`：已发 PR 评论原文
