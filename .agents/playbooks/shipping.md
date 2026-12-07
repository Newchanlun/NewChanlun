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

  **非交集子系统追平 `main` 的机械重绑定豁免**（#2545，用户 2026-12-06 裁定；2026-12-07 修订为 `.github/` 正向封闭白名单与逐步校验的纯追平二父合并链）：PR 在 `verified_head` 上已取得有效非作者 `PASS` 或 `PASS+NOTES`（已记录 `verified_head`、`verified_base`、`base_branch` 与 `patch_id`），随后仅因追平远端 `main`（`new_base`）生成单次或连续纯追平二父合并提交 `new_head` 时，若**同时满足以下六项**，可由主控直接完成机械重绑定后合入，豁免再派一轮独立重绑定子代理（任一项不满足或存在手工冲突消解时，仍须非作者独立进程重验；连续追平始终以原非作者独审记录的 `verified_head` 与 `verified_base` 为唯一锚点，不得以前一次机械重绑定评论作为新锚点）：

  1. **封闭子系统白名单与双向非交集**（两侧均用 `git diff --raw -z --no-renames --no-abbrev` 枚举全部路径，天然覆盖删除与改名两端）：
     - 本 PR 改动（`verified_base` 到 `verified_head`）须全部落入已声明验证依赖边界的非受信隔离白名单；第一版仅开放**非受信 `formal_math/` 内容改动**：须至少含一条规范小写前缀 `^formal_math/` 路径，且全部路径仅允许匹配 `^formal_math/` 或 `^\.github/devskim-reviewed-1488\.json$`（精确大小写），**同时均不得命中任何受信路径**（按 ASCII 忽略大小写匹配：`^formal_math/verification(/|$)`、`^formal_math/(lakefile\.toml|lakefile\.lean|lake-manifest\.json|lean-toolchain|\.gitignore)$`、`^formal_math/ChanTest/Probe\.lean$`）。凡触及受信文件、需 `formal-math-trusted-change` 环境放行，或涉及其他子系统与归属不明路径的 PR，一律走常规独立重验，不入本豁免。
     - 追平引入改动（须同时对第 2 条每一步 `verified_base` 到 `b_i` 及终点 `verified_base` 到 `new_base` 核验）与本 PR 改动路径零交集，且按 **ASCII 忽略大小写**匹配默认排除以下全部路径：`^formal_math(/|$)`、`^\.github(/|$)`、`^scripts(/|$)`（覆盖 `scripts/fm_env.sh`、`scripts/devskim_*` 及 `precheck.py` 的 `MANAGED_CASE` 大小写变体）、`^\.agents/playbooks/shipping\.md$`、`^AGENTS\.md$`，以及任何不含 `/` 的根目录文件（如根清单与锁文件）。
     - **`.github/` 正向封闭白名单（默认拒绝，仅以下精确小写路径例外放行）**：
       - **Rust CI 权重与非门禁脚本/动作（19 条精确路径）**：仅精确匹配 `.github/actions/rust-job-setup/action.yml` 或 `.github/scripts/` 下以下 18 个文件名（`s-economic-test-weights.tsv`、`s-native-delta-weights.tsv`、`s-session-test-weights.tsv`、`cargo-eacces-retry.sh`、`cargo-test-part.sh`、`check-compile-negatives-1394.sh`、`default-nonlib-targets.py`、`native-prebuilt-bin.py`、`run-1488-delta-ci.py`、`run-cargo-with-telemetry.sh`、`test-cargo-eacces-retry.sh`、`test-feature-delta.sh`、`test-run-cargo-with-telemetry.sh`、`test-shard.py`、`test_default_nonlib_targets.py`、`test_native_prebuilt_bin.py`、`test_run_1488_delta_ci.py`、`test_test_shard.py`），且存在端模式仅为普通文件（`100644` 或 `100755`，禁止符号链接 `120000` 与 gitlink `160000`）；
       - **`.github/workflows/ci.yml` 受限结构不可变放行**：仅精确路径 `.github/workflows/ci.yml` 且两端模式均为 `100644`，使用拒绝重复键的严格 `yaml.safe_load` 分别解析 `verified_base` 与 `b_i` 两端内容后，同时满足：① 除 `jobs` 外全部顶层键（含 `name`、`on`、`permissions`、`env`、`defaults`、`concurrency` 等）键集与值完全相等；② `jobs` 键集合完全相等（不得新增或删除作业），且 `jobs.changes`、`jobs.test`、`jobs["ci-ok"]` 与 `jobs["rust-green"]` 均存在且展开后结构完全相等（防止锚点或直接改动影响分类器、`test` 守卫、`ci-ok` 聚合或 Rust 复用/去重凭据）；③ 其余发生修改的作业名均须属于 `verified_base` 中 `jobs["ci-ok"]` 已声明的 `rust_jobs` 或 `formal_skip_non_rust` 集合，且每个被修改作业均保持 `permissions`、`uses`、`secrets` 键与 `verified_base` 逐项相等、`needs` 须包含 `changes` 且其余依赖全在 `rust_jobs ∪ formal_skip_non_rust` 内，同时 `if` 严格匹配对应快路径跳过条件（`rust_jobs` 仅允许 `needs.changes.outputs.rust == 'true'`、`always() && !cancelled() && needs.changes.result == 'success' && needs.changes.outputs.rust == 'true'` 或 `${{ !cancelled() && needs.changes.outputs.rust == 'true' }}`；`formal_skip_non_rust` 仅允许 `needs.changes.outputs.formal_math_only != 'true'` 或 `always() && !cancelled() && needs.changes.result == 'success' && needs.changes.outputs.formal_math_only != 'true'`）；
       - **受管树全量直接条目核验（防空树与大小写别名）**：除上述白名单外，所有按 ASCII 忽略大小写匹配 `^\.github(/|$)` 的路径一律排除；同时对每步 `b_i`（含终点 `new_base`）用 `git ls-tree -z` 逐层比对原始树条目（不依赖仅列文件的 raw diff）：① 根树 `git ls-tree -z "$b_i"` 中 `formal_math` 与 `scripts` 均与 `verified_base` 逐字节相等（`040000 tree` 同 OID），`.github` 为 `040000 tree`，且不存在任何其他按 ASCII 忽略大小写等于 `formal_math`、`scripts`、`.github`、`.agents` 或 `AGENTS.md` 的条目；② 若 `.github` 树 OID 相对 `verified_base` 有变，`git ls-tree -z "$b_i:.github"` 相对 `verified_base:.github` 仅允许精确小写 `workflows`、`scripts`、`actions`（均保持 `040000 tree`）的 OID 变化，其余全部直接条目（含 `devskim`、`devskim-baseline.json`、`devskim-reviewed-1488.json` 且零新增条目/空树）逐字节相等；③ 若其下 `workflows` 树有变，`git ls-tree -z "$b_i:.github/workflows"` 相对 `verified_base:.github/workflows` 仅允许精确小写 `ci.yml`（两端 `100644 blob`）的 OID 变化，其余全部直接条目（含 `formal-math.yml`、`devskim.yml` 且零新增空树/大小写变体）逐字节相等；④ 若 `scripts` 树有变，`git ls-tree -z "$b_i:.github/scripts"` 相对 `verified_base:.github/scripts` 仅允许上述 18 个白名单普通文件（`100644`/`100755 blob`）增删改；若 `actions` 树有变，`git ls-tree -z "$b_i:.github/actions"` 仅允许 `rust-job-setup`（`040000 tree`）OID 变化且 `git ls-tree -z "$b_i:.github/actions/rust-job-setup"` 仅允许 `action.yml`（`100644`/`100755 blob`）增删改；上述各层均禁止任何未列入条目、非普通文件或空树变化。
  2. **逐步校验的纯追平二父合并链与逐字节完整差分恒等**：
     - 设 `git rev-list --first-parent --topo-order --reverse --parents "${verified_head}..${new_head}"` 退出 `0` 且按从旧到新输出 `k >= 1` 行（记第 `i = 1..k` 行为 `c_i p1_i p2_i`，令 `c_0 = verified_head`、`b_0 = verified_base`、`b_i = p2_i`），须同时满足：
       - **链结构与第二父严格前进**：每行均恰好 3 个完整提交 ID（严格二父合并，无单父提交或三父及以上合并）；每步均满足 `p1_i == c_{i-1}`（即 `p1_1 == verified_head`、`c_k == new_head`、`b_k == new_base`）；每步均满足 `b_{i-1} != b_i`、`git merge-base --is-ancestor "$b_{i-1}" "$b_i"` 退出 `0`（第二父严格单调前进，排除重复与倒退序列），且 `git merge-base --is-ancestor "$b_i" "$p1_i"` 退出 `1`（确认 `b_i` 尚未在该步第一父历史中且排除命令错误）；
       - **逐步纯洁性与受保护树恒等**：对每一步 `i = 1..k`（含终点 `k`），须同时满足：① `git merge-tree --write-tree --no-messages "$p1_i" "$b_i"` 退出 `0`（严格零冲突自动三方合并）且其输出的完整树对象 ID 与 `git rev-parse --verify "${c_i}^{tree}"` 严格相等（排除中间或终点空树注入、手工冲突消解与任何非 PR 树条目改动）；② `git diff --raw -z --no-renames --no-abbrev "$b_i" "$c_i"` 与 `git diff --raw -z --no-renames --no-abbrev "$verified_base" "$verified_head"` 逐字节相等（含路径、模式与两端完整对象 ID）；③ `git rev-parse --verify "${c_i}:formal_math"` 退出 `0` 并等于 `verified_head:formal_math` 的树对象 ID；④ `verified_base..b_i` 通过第 1 条非交集/白名单/受管树全量直接条目核验与第 3 条零高风险路径核验；
     - **终点补丁标识一致**：`git diff "$new_base" "$new_head" | git patch-id --stable` 的结果与原验证记录 `patch_id` 一致。
  3. **零高风险路径**：上述本 PR 改动（`verified_base..verified_head`）与每步追平改动（`verified_base..b_i`，含终点 `verified_base..new_base`）经 `--no-renames -z` 枚举出的全部路径均未命中下方两类人工确认高风险路径。
  4. **追平远端主干**：`new_base` 等于当前远端 `origin/main`。
  5. **新头双必需检查均由 App `15368` 通过**：在 `new_head` 上核验 `ci-ok` 与 `DevSkim` 两项检查均存在、`app.id == 15368` 且状态为 `completed/success`；缺任一项即停止。
  6. **继承留痕与合入绑定**：不改写原非作者 `PASS` / `PASS+NOTES` 记录；在 PR 评论中链接原独审结论，明示 `new_head` 依本豁免继承该结论，并实录上述各项逐步与终点核验命令（含 `rev-list --first-parent --topo-order --reverse --parents`、各步 `is-ancestor` / `merge-tree --write-tree --no-messages` 结果树对拍 / raw diff / `formal_math` 树对象、`verified_base..b_i` 路径与 `ls-tree -z` 受管树条目检查、以及触及 `ci.yml` 时的严格 YAML 结构比对）的退出码与输出、`verified_head -> new_head`、`verified_base -> new_base`、`base_branch`、`patch_id` 及 `new_head` 上 `ci-ok` 与 `DevSkim` 的 check-run ID。合入时 `--match-head-commit` 传入 `new_head`。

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
