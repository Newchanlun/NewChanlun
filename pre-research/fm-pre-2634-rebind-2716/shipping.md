remote: Enumerating objects: 1, done.        
remote: Counting objects: 100% (1/1)        remote: Counting objects: 100% (1/1), done.        
remote: Total 1 (delta 0), reused 0 (delta 0), pack-reused 0 (from 0)        
Receiving objects: 100% (1/1)Receiving objects: 100% (1/1), 5.04 KiB | 5.04 MiB/s, done.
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
  确认目标为 `main`，分支已追平 `main`（`strict: true`），有效独审绑定当前版本（或满足下方机械重绑定豁免并继承原独审结论），且同一 head 上的必需检查 `ci-ok` 和 `DevSkim` 均通过。`ci-ok` 与 `DevSkim` 均认 GitHub Actions App `15368` 的结果。改动 `formal_lab/` 的 PR 另须同一 head 上 `formal-lab` 检查（独立工作流 `.github/workflows/formal-lab.yml`，App `15368`）为 `completed/success`；它不是分支保护必需检查，由合入者核对，缺失或未通过即不合入。不得降低分支保护、关闭 strict 或用 `--admin` 绕过。

  **多线合入礼让**：合入触及 `.github/` 的 PR 前，先执行 `gh pr list --state open` 核对在途 PR；若已有 `formal_math/` 或 W1 线 PR 已全绿且具备合入条件，先让其落主干再合入本 PR，减少跨线追平。

  **非交集子系统追平 `main` 的机械重绑定豁免**（#2545 首版，用户 2026-12-06 / 2026-12-07 裁定；方向 C 由 #2661 增补，用户 2026-12-08 同意）：PR 在 `verified_head` 上已取得有效非作者 `PASS` 或 `PASS+NOTES`（已记录 `verified_head`、`verified_base`、`base_branch` 与 `patch_id`），随后仅因追平远端 `main`（`new_base`）生成新头提交 `new_head`（允许基于同一 `verified_head` 连续追平多次；本仓统一以 `--squash` 合入，本豁免核验的是最终 squash 树差分与已审树差分的逐字节恒等，不对中间追平历史形态作过程性承诺）时，若**同时满足以下六项**，可由主控直接完成机械重绑定后合入，豁免再派一轮独立重绑定子代理（任一项不满足或最终树出现任何冲突改写与额外变更时，仍须非作者独立进程重验）：

  1. **封闭子系统白名单与双向非交集**（本 PR 改动 `verified_base..verified_head` 与累计追平引入改动 `verified_base..new_base` 均用 `git diff --raw -z --no-renames --no-abbrev` 枚举全部路径与模式，天然覆盖删除与改名两端；两侧路径须**零交集**，且须完整命中以下**方向 A**、**方向 B** 或**方向 C** 之一）：
     - **方向 A（非受信 `formal_math/` PR 追平非 `formal_math/` 主干改动）**：
       - 本 PR 改动（`verified_base` 到 `verified_head`）须至少含一条规范小写前缀 `^formal_math/` 路径，且全部路径仅允许匹配 `^formal_math/` 或 `^\.github/devskim-reviewed-1488\.json$`（精确大小写），**同时均不得命中任何受信路径**（按 ASCII 忽略大小写匹配：`^formal_math/verification(/|$)`、`^formal_math/(lakefile\.toml|lakefile\.lean|lake-manifest\.json|lean-toolchain|\.gitignore)$`、`^formal_math/ChanTest/Probe\.lean$`）。凡触及受信文件或需 `formal-math-trusted-change` 环境放行的 PR，一律走常规独立重验，不入本豁免。
       - 累计追平引入改动（`verified_base` 到 `new_base`）须先拦截受管祖先的大小写变体：凡按 ASCII 忽略大小写匹配 `^\.github(/|$)` 的路径必须以精确小写 `.github/` 开头，凡匹配 `^\.github/workflows(/|$)` 的路径必须以精确小写 `.github/workflows/` 开头（对齐 `formal_math/verification/precheck/precheck.py` 的 `MANAGED_CASE`）；且按 **ASCII 忽略大小写**匹配均不得命中以下任一排除路径：`^formal_math(/|$)`、`^\.github/workflows/formal-math\.yml$`、`^\.github/workflows/devskim\.yml$`、`^\.github/devskim(/|$)`、`^\.github/devskim-.*\.json$`、`^scripts(/|$)`（覆盖 `scripts/fm_env.sh`、`scripts/devskim_*` 及 `precheck.py` 的 `MANAGED_CASE` 大小写变体）、`^tests(/|$)`、`^s_session/tests(/|$)`、`^\.agents/playbooks/shipping\.md$`、`^AGENTS\.md$`，以及任何不含 `/` 的根目录文件（如根清单与锁文件）。若累计追平触及 `.github/workflows/ci.yml`，须额外核验该文件在 `verified_base` 与 `new_base` 均为 `100644` 普通文件，且 YAML 解析后的全部非 `jobs` 顶层字段及 `jobs.changes`、`jobs.test`、`jobs.ci-ok` 三个作业定义完全一致（未改动触发条件、`formal_math_only` 路由、全仓守卫快路径与 `ci-ok` 汇总契约）；仅改动其他 Rust/非形式化作业或 `.github/scripts/`、`.github/actions/` 不触发排除。
     - **方向 B（非 `formal_math/` PR 追平非受信 `formal_math/` 主干改动）**：
       - 本 PR 改动（`verified_base` 到 `verified_head`）非空，不存在上述 `.github` / `.github/workflows` 受管祖先大小写变体，且按 **ASCII 忽略大小写**匹配均不得命中以下任一排除路径：`^formal_math(/|$)`、`^\.github/workflows/formal-math\.yml$`、`^\.github/workflows/devskim\.yml$`、`^\.github/devskim(/|$)`、`^\.github/devskim-.*\.json$`、`^scripts/(devskim_|fm_)`、`^\.agents/playbooks/shipping\.md$`、`^AGENTS\.md$`。
       - 累计追平引入改动（`verified_base` 到 `new_base`）须至少含一条规范小写前缀 `^formal_math/` 路径，全部路径仅允许匹配 `^formal_math/` 或 `^\.github/devskim-reviewed-1488\.json$`（精确大小写）且存在端均为普通文件（仅允许 `100644` / `100755`，增删缺省端为 `000000`，不得含 `120000` 软链或 `160000` gitlink），**同时均不得命中方向 A 列出的任何 `formal_math/` 受信路径**（按 ASCII 忽略大小写匹配）。若累计追平包含 `.github/devskim-reviewed-1488.json`，须额外核验该文件在 `verified_base` 与 `new_base` 均为 `100644` 普通文件并做 JSON 语义差分：除 `files` 外的全部顶层字段保持不变，且 `files` 中全部新增、删除或修改条目的 `path` 均匹配规范小写 `^formal_math/` 且不命中任何 `formal_math/` 受信路径，所有非 `formal_math/` 条目完全不变。
     - **方向 C（只改研究库 `formal_lab/` 的 PR 追平不触及研究库与主线形式化的主干改动）**：研究库单向依赖 `formal_math/`，主线不导入它，`ci-ok` 不构建它（研究库由独立工作流 `formal-lab.yml` 的 `formal-lab` 检查构建与入库检查，该检查不是分支保护必需检查，见第 5 项）；它的构建与入库检查只读 `formal_lab/` 与 `formal_math/` 两棵树（依赖包由 `formal_math/lake-manifest.json` 决定），另外入库检查要求台账的 `base_commit` 是当前头的祖先，所以本方向只认合并式追平（第 2 项另加 `verified_head` 是 `new_head` 祖先的核验）。因此本方向继承原结论的依据只有两棵树与已审版本逐字节相同，不依赖 `ci-ok` 对研究库的覆盖。
       - 本 PR 改动（`verified_base` 到 `verified_head`）须至少含一条规范小写前缀 `^formal_lab/` 路径，全部路径仅允许匹配 `^formal_lab/` 或 `^\.github/devskim-reviewed-1488\.json$`（精确大小写），存在端均为普通文件（仅允许 `100644` / `100755`，增删缺省端为 `000000`，不得含 `120000` 软链或 `160000` gitlink），**同时均不得命中研究库构建配置**（按 ASCII 忽略大小写匹配：`^formal_lab/(lakefile\.toml|lakefile\.lean|lake-manifest\.json|lean-toolchain|\.gitignore)$`）。触及构建配置的 PR 一律走常规独立重验。若本 PR 改动包含 `.github/devskim-reviewed-1488.json`，须额外核验该文件在 `verified_base` 与 `verified_head` 均为 `100644` 普通文件并做 JSON 语义差分：除 `files` 外的全部顶层字段保持不变，且 `files` 中全部新增、删除或修改条目的 `path` 均匹配规范小写 `^formal_lab/`，所有其他条目完全不变。
       - 累计追平引入改动（`verified_base` 到 `new_base`）须照方向 A 先拦截受管祖先的大小写变体，且按 **ASCII 忽略大小写**匹配均不得命中 `^formal_lab(/|$)`，不得命中 `^\.github/workflows/formal-lab\.yml$`，也不得命中方向 A 对累计追平列出的任一排除路径（含 `^formal_math(/|$)`、`^scripts(/|$)`、`^tests(/|$)`、`^s_session/tests(/|$)`、DevSkim 与形式化工作流、`shipping.md`、`AGENTS.md` 与任何根目录文件）。若累计追平触及 `.github/workflows/ci.yml`，照方向 A 做三作业契约比对。
  2. **谱系单调与最终 squash 树逐字节恒等**：
     - `git merge-base --is-ancestor "$verified_base" "$verified_head"`、`git merge-base --is-ancestor "$verified_base" "$new_base"` 与 `git merge-base --is-ancestor "$new_base" "$new_head"` 均退出 `0`；
     - `git diff --raw -z --no-renames --no-abbrev "$new_base" "$new_head"` 与 `git diff --raw -z --no-renames --no-abbrev "$verified_base" "$verified_head"` 逐字节相等（含路径、模式与两端完整对象 ID，固定最终 squash 树中全部变更路径与未变路径，排除空白改动、净冲突改写与额外树变更）；
     - `git diff "$new_base" "$new_head" | git patch-id --stable` 的结果与原验证记录 `patch_id` 一致；
     - 方向 A 另须分别执行 `git rev-parse --verify "$new_head:formal_math"` 与 `git rev-parse --verify "$verified_head:formal_math"`，两者均退出 `0` 且输出的树对象 ID 相等。
     - 方向 C 另须 `git merge-base --is-ancestor "$verified_head" "$new_head"` 退出 `0`，并对 `formal_lab` 与 `formal_math` 两个目录分别执行 `git rev-parse --verify "$new_head:<目录>"` 与 `git rev-parse --verify "$verified_head:<目录>"`，四条命令均退出 `0`，且同一目录的两个树对象 ID 相等。
  3. **零高风险路径**：上述两侧 `--no-renames -z` 枚举出的全部路径均未命中下方两类高风险路径。
  4. **追平远端主干**：`new_base` 等于当前远端 `origin/main`。
  5. **新头必需检查（及方向 A 形式化门）均由 App `15368` 通过**：在 `new_head` 上核验 `ci-ok` 与 `DevSkim` 两项检查均存在、`app.id == 15368` 且状态为 `completed/success`；**方向 A 另须核验 `new_head` 上 `formal-math-pr` 检查存在、`app.id == 15368` 且状态为 `completed/success`**；**方向 C 另须核验 `new_head` 上 `formal-lab` 检查存在、`app.id == 15368` 且状态为 `completed/success`**；方向 B、C 不要求 `formal-math-pr`；缺任一项即停止。
  6. **继承留痕与合入绑定**：不改写原非作者 `PASS` / `PASS+NOTES` 记录；在 PR 评论中链接原独审结论，明示命中方向（方向 A、B 或 C）及 `new_head` 依本豁免基于最终 squash 树恒等继承该结论，并实录上述各项核验命令的退出码与输出（含方向 A、C 触及 `ci.yml` 时的三作业契约比对，方向 B 累计追平或方向 C 本 PR 改动含 `.github/devskim-reviewed-1488.json` 时的 JSON 语义差分，方向 C 的两组树对象 ID）、`verified_head -> new_head`、`verified_base -> new_base`、`base_branch`、`patch_id` 及 `new_head` 上 `ci-ok`、`DevSkim`（方向 A 另含 `formal-math-pr`，方向 C 另含 `formal-lab`）的 check-run ID。合入时 `--match-head-commit` 传入 `new_head`。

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
