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
  确认目标为 `main`，分支已追平 `main`（`strict: true`），有效独审绑定当前版本（或满足下方机械重绑定豁免并继承原独审结论），且同一 head 上的必需检查 `ci-ok` 和 `DevSkim` 均通过。`ci-ok` 与 `DevSkim` 均认 GitHub Actions App `15368` 的结果。不得降低分支保护、关闭 strict 或用 `--admin` 绕过。

  **非交集子系统追平 `main` 的机械重绑定豁免**（#2545，用户 2026-12-06 裁定；2026-12-07 修订收窄 `.github/` 排除面并支持纯追平二父合并链）：PR 在 `verified_head` 上已取得有效非作者 `PASS` 或 `PASS+NOTES`（已记录 `verified_head`、`verified_base`、`base_branch` 与 `patch_id`），随后仅因追平远端 `main`（`new_base`）生成单次或连续纯追平二父合并提交 `new_head` 时，若**同时满足以下六项**，可由主控直接完成机械重绑定后合入，豁免再派一轮独立重绑定子代理（任一项不满足或存在手工冲突消解时，仍须非作者独立进程重验；连续追平始终以原非作者独审记录的 `verified_head` 与 `verified_base` 为唯一锚点，不得以前一次机械重绑定评论作为新锚点）：

  1. **封闭子系统白名单与双向非交集**（两侧均用 `git diff --raw -z --no-renames --no-abbrev` 枚举全部路径，天然覆盖删除与改名两端）：
     - 本 PR 改动（`verified_base` 到 `verified_head`）须全部落入已声明验证依赖边界的非受信隔离白名单；第一版仅开放**非受信 `formal_math/` 内容改动**：须至少含一条规范小写前缀 `^formal_math/` 路径，且全部路径仅允许匹配 `^formal_math/` 或 `^\.github/devskim-reviewed-1488\.json$`（精确大小写），**同时均不得命中任何受信路径**（按 ASCII 忽略大小写匹配：`^formal_math/verification(/|$)`、`^formal_math/(lakefile\.toml|lakefile\.lean|lake-manifest\.json|lean-toolchain|\.gitignore)$`、`^formal_math/ChanTest/Probe\.lean$`）。凡触及受信文件、需 `formal-math-trusted-change` 环境放行，或涉及其他子系统与归属不明路径的 PR，一律走常规独立重验，不入本豁免。
     - 累计追平引入改动（`verified_base` 到 `new_base`）与本 PR 改动路径零交集，且均不得命中以下任一排除路径：
       - 按 **ASCII 忽略大小写**匹配：`^formal_math(/|$)`、`^scripts(/|$)`（覆盖 `scripts/fm_env.sh`、`scripts/devskim_*` 及 `precheck.py` 的 `MANAGED_CASE` 大小写变体）、`^\.agents/playbooks/shipping\.md$`、`^AGENTS\.md$`，以及任何不含 `/` 的根目录文件（如根清单与锁文件）；
       - `.github/` 下按 **ASCII 忽略大小写**匹配 `formal_math` 闸门与 DevSkim 安全门相关路径：`^\.github/workflows/formal-math[^/]*\.ya?ml$`、`^\.github/workflows/devskim\.ya?ml$`、`^\.github/devskim(/|$)`、`^\.github/devskim[^/]*\.json$`；以及防 `precheck.py` `MANAGED_CASE` 大小写碰撞与目录替换：任何按 ASCII 忽略大小写匹配 `^\.github(/|$)` 但并非以精确小写 `.github/` 开头，或匹配 `^\.github/workflows(/|$)` 但并非以精确小写 `.github/workflows/` 开头的路径（上述之外的精确小写 `.github/` 路径，如 Rust CI 编排与分片权重 `.github/workflows/ci.yml`、`.github/scripts/`、`.github/actions/`，允许走机械重绑定，并由第 5 条在 `new_head` 实跑 `ci-ok` 与 `DevSkim` 兜底）。
  2. **纯追平二父合并链与逐字节完整差分恒等**：
     - `"$verified_base" != "$new_base"` 且 `git merge-base --is-ancestor "$verified_base" "$new_base"` 退出 `0`；
     - `git rev-list --first-parent --topo-order --parents "${verified_head}..${new_head}"` 退出 `0` 且至少输出 1 行，同时满足：每行均为恰好 3 个完整提交 ID 的二父合并（`c p1 p2`，无普通提交或三父及以上合并）；相邻行沿第一父连续衔接（前一行 `p1` 等于下一行 `c`）；首行 `c` 等于 `"$new_head"` 且其第二父 `p2` 等于 `"$new_base"`；末行第一父 `p1` 严格等于 `"$verified_head"`（排除变基与反向合并）；且每行第二父 `p2` 均满足 `git merge-base --is-ancestor "$verified_base" "$p2"` 与 `git merge-base --is-ancestor "$p2" "$new_base"` 均退出 `0`（仅放行基于 `verified_head` 与前进中 `main` 祖先的单次或连续纯追平二父合并）；
     - `git diff --raw -z --no-renames --no-abbrev "$new_base" "$new_head"` 与 `git diff --raw -z --no-renames --no-abbrev "$verified_base" "$verified_head"` 逐字节相等（含路径、模式与两端完整对象 ID，排除空白改动与手工改树）；
     - `git diff "$new_base" "$new_head" | git patch-id --stable` 的结果与原验证记录 `patch_id` 一致；
     - 分别执行 `git rev-parse --verify "$new_head:formal_math"` 与 `git rev-parse --verify "$verified_head:formal_math"`，两者均退出 `0` 且输出的树对象 ID 相等。
  3. **零高风险路径**：上述两侧 `--no-renames -z` 枚举出的全部路径（含累计 `verified_base..new_base`）均未命中下方两类人工确认高风险路径。
  4. **追平远端主干**：`new_base` 等于当前远端 `origin/main`。
  5. **新头双必需检查均由 App `15368` 通过**：在 `new_head` 上核验 `ci-ok` 与 `DevSkim` 两项检查均存在、`app.id == 15368` 且状态为 `completed/success`；缺任一项即停止。
  6. **继承留痕与合入绑定**：不改写原非作者 `PASS` / `PASS+NOTES` 记录；在 PR 评论中链接原独审结论，明示 `new_head` 依本豁免继承该结论，并实录上述各项核验命令（含 `rev-list --first-parent --topo-order --parents` 与累计 `verified_base..new_base` 路径检查）的退出码与输出、`verified_head -> new_head`、`verified_base -> new_base`、`base_branch`、`patch_id` 及 `new_head` 上 `ci-ok` 与 `DevSkim` 的 check-run ID。合入时 `--match-head-commit` 传入 `new_head`。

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
  执行 `gh pr merge <pr> --repo Newchanlun/NewChanlun --squash --match-head-commit <verified-head>`（命中上方机械重绑定豁免时传入重绑定后的 `new_head`）。不挂自动合入。读回 PR 的 `state`、`mergedAt`、`baseRefName` 和 `mergeCommit`，确认已合入 `main`。再 fetch `origin/main`，确认 squash 提交已进入该分支历史。
