---
extends: shipping
when: 使用 pstack Babysit 和 Shipping 核验并合入目标为 Newchanlun/NewChanlun 的 main 的 PR。
---

# 合入 NewChanlun

- **Before** "Resolve the forge, then verify each PR independently before it lands."
  由主控或获授权的代理执行合入。工蜂和执行器只开 PR，不合入。普通 PR 的合入授权已包含在 [AGENTS.md](../../AGENTS.md) 的项目合同里，无须逐单请批。用 Babysit 跟踪检查和阻断项，用 Shipping 逐张合入。
- **In** "One verifier per PR, each a subagent in its own worktree"
  派非作者在独立进程和独立 worktree 中验收。同模型可用，优先选不同模型家族。在 PR 上记录验证者、`PASS` 或 `PASS+NOTES`，以及该结论对应的 `head_sha`、`base_sha`、`base_branch` 和 base 到 head 差异的 `git patch-id --stable`。CI 结果和作者自审都不能代替这一结论。
- **Before** "Land bottom-up, one PR at a time."
  确认目标为 `main`，分支已追平 `main`（`strict: true`），有效独审绑定当前版本，且同一 head 上的必需检查 `ci-ok` 和 `DevSkim` 均通过。`DevSkim` 认 GitHub Actions App `15368` 的结果。不得降低分支保护、关闭 strict 或用 `--admin` 绕过。

  **非交集子系统追平 `main` 的机械重绑定豁免**（#2545，用户 2026-12-06 裁定）：PR 在 `verified_head` 上已取得有效非作者 `PASS` 或 `PASS+NOTES`（已记录 `verified_head`、`verified_base` 与 `patch_id`），随后仅因追平远端 `main`（`new_base`）生成合并提交 `new_head` 时，若**同时满足以下六项**，可由主控直接完成机械重绑定后合入，豁免再派一轮独立重绑定子代理（任一项不满足或存在手工冲突消解时，仍须非作者独立进程重验）：

  1. **子系统完全非交集**：追平引入的改动（`verified_base..new_base`）与本 PR 改动（`verified_base..verified_head`）不仅文件路径零交集，且**顶层目录/包零交集**、两边均不触碰根目录清单或跨子系统配置文件；对改动 `formal_math/` 的 PR，`verified_base..new_base` 不得触碰 `formal_math/`、`.github/workflows/formal-math*`、`scripts/fm_env.sh` 或 `.github/devskim-reviewed-1488.json`。
  2. **合并纯洁与补丁恒等**：`git rev-list --no-merges new_base..new_head` 与 `git rev-list --no-merges verified_base..verified_head` 完全相同（无新增非合并提交），`new_base..new_head` 的改动文件集合、文件模式（`git diff --raw`）与 `git patch-id --stable` 与原验证记录逐字节一致；若原 PR 涉 `formal_math/`，额外核验 `git rev-parse new_head:formal_math == verified_head:formal_math`。
  3. **零高风险路径**：原 PR 改动路径与追平引入路径均未命中下方人工确认高风险路径。
  4. **追平远端主干**：`new_base` 等于当前远端 `origin/main`，且 `new_base` 为 `new_head` 祖先。
  5. **新头必需检查全绿**：`new_head` 上必需检查 `ci-ok` 与 GitHub Actions App `15368` 的 `DevSkim` 均已 `completed/success`。
  6. **留痕完整**：在 PR 评论中实录上述机械核验命令结果、`verified_head -> new_head`、`new_base`、`patch_id` 及新头检查 ID。

  用 PR 的完整改动路径判定人工确认范围。重命名核对新旧路径，删除核对原路径。只有以下两类需要人工确认：

  - **实盘下单与资金**：
    - `^rust/src/bin/(x_|e_|b_|production_)[^/]*session[^/]*\.rs$`
    - `^rust/src/(economic_session|trading|funding_record)/`
    - `^rust/src/funding_record\.rs$`
    - `^trading_system/(live|execution)/`
    - `^trading_system/config/broker_config\.py$`
    - `^src/newchan/trading/`
    - `^tws_margin_check\.py$`
    - `^analysis/buy_28316_warrant\.py$`
  - **密钥与凭证**（忽略大小写）：
    - `\.(pem|key|p12|pfx|p8)$`
    - `(^|/)\.env(\.[^/]*)?$`
    - `(^|/)\.(envrc|netrc|npmrc|pypirc)$`
    - `(^|/)id_(rsa|ed25519|ecdsa|dsa)$`
    - `(^|/)(secrets?|credentials?)\.(json|ya?ml|toml|ini)$`

  命中任一类时，在 merge-ready 状态停下，列出命中的路径，等人明确确认该 PR 的当前 head。改动路径无法读全时，先补齐清单再判定。未命中时直接合入，不等人工确认。
- **In** "On GitHub, use `gh pr merge <pr> --repo <owner/repo> --squash --match-head-commit <verified-head>`"
  执行 `gh pr merge <pr> --repo Newchanlun/NewChanlun --squash --match-head-commit <verified-head>`。不挂自动合入。读回 PR 的 `state`、`mergedAt`、`baseRefName` 和 `mergeCommit`，确认已合入 `main`。再 fetch `origin/main`，确认 squash 提交已进入该分支历史。
