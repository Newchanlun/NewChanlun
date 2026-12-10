---
extends: shipping
when: 使用 pstack Babysit 和 Shipping 核验并合入目标为 Newchanlun/NewChanlun 的 main 的 PR。
---

# 合入 NewChanlun

- **Before** "Resolve the forge, then verify each PR independently before it lands."
  由主控或获授权的代理执行合入。工蜂和执行器只开 PR，不合入。普通 PR 的合入授权已包含在 [AGENTS.md](../../AGENTS.md) 的项目合同里，无须逐单请批。用 Babysit 跟踪检查和阻断项，用 Shipping 逐张合入。
- **In** "One verifier per PR, each a subagent in its own worktree"
  派非作者在独立进程和独立 worktree 中验收。同模型可用，优先选不同模型家族。在 PR 上记录验证者、`PASS` 或 `PASS+NOTES`，以及该结论对应的 `head_sha`、`base_sha`（`git merge-base origin/main <head_sha>`）、`base_branch` 和 base 到 head 差异的 `git patch-id --stable`。同一评论里另起一行写机器可读的结论行 `verdict: <PASS|PASS+NOTES|BLOCK> head_sha=<40 位> base_sha=<40 位> base_branch=main patch_id=<40 位>`，`patch_id` 在默认 git 配置下（不改 `core.quotePath` 与 `diff.*`）用 `git diff --full-index <base_sha> <head_sha> | git patch-id --stable` 计算。`--full-index` 让二进制补丁的结果与对象库大小无关；纯文本补丁加不加它结果相同，此前的文本类记录不受影响，含二进制文件的旧记录须用本命令重算，不符时重验。合并组守卫只认在本仓有 write 或 admin 权限的账号（按仓库权限接口核实，组织成员身份不算）发布的这一行，并按同一配置重算 `patch_id` 核对。本条自 #1926 合入起适用；此前取得的独审，入队前由主控转录这一行并链接原评论。CI 结果和作者自审都不能代替这一结论。
- **After** "A matching patch-id keeps a review only after you check that it applies to the new destination and dependencies"
  合并队列生效时，条目对新目的地的适用性由合并组守卫与合并组提交上的必需检查在落地版本上核对（见「合并队列」一段），不另派核验；守卫判红时按该段办理。
- **Before** "Land bottom-up, one PR at a time."
  确认目标为 `main`，分支已追平 `main`（`strict: true`；合并队列生效时改按「合并队列」一段入队，不必追平），有效独审绑定当前版本（或满足下方机械重绑定豁免并继承原独审结论），且同一 head 上的必需检查 `ci-ok` 和 `DevSkim` 均通过。`ci-ok` 与 `DevSkim` 均认 GitHub Actions App `15368` 的结果。改动 `formal_lab/` 的 PR 另须同一 head 上 `formal-lab` 检查（独立工作流 `.github/workflows/formal-lab.yml`，App `15368`）为 `completed/success`；它不是分支保护必需检查，由合入者核对，缺失或未通过即不合入。不得降低分支保护、关闭 strict 或用 `--admin` 绕过。

  **合并队列**（#1926，用户 2026-12-10 同意开启）：启用前提是独立落地门就绪。独立落地门是一项绑定另一 GitHub App ID（不是 `15368`）的必需检查：由受信端读取事件与 git 对象，在确切的合并组 SHA 上按合并组守卫的规则判定（严格路径比树，研究库绑定 `formal-lab` 实际检出的树），不执行候选提交的工作流、脚本或动作，凭证不向候选提供，并覆盖 PR 入场与合并组两个阶段。它就绪前不启用队列，所有 PR 照常按上一段 strict 合入；发现队列已启用而缺这道门时，停止入队并报告配置不符，不走旁路。凭证属人工确认范围，独立落地门另立票裁定。

  `gh api repos/Newchanlun/NewChanlun/rules/branches/main` 读回有 `merge_queue` 规则时，`main` 经合并队列入队合入。队列为 SQUASH、ALLGREEN、每次合入 1 条，`strict: true` 与经典保护保留，bypass 名单为空。除第 4 条的严格路径外，入队前不必追平 `main`。除上一段的检查外，入队前再确认：

  1. 在本仓有 write 或 admin 权限的账号（不论其组织关系）在 PR 上发布了绑定当前 head 的结论行（格式见上文核验一步），这些账号发布的最后一条为 `PASS` 或 `PASS+NOTES`，`base_sha` 为 `git merge-base origin/main <head_sha>`。按下方豁免继承结论时，主控在继承留痕评论里为 `new_head` 写同格式的一行。
  2. PR 来自本仓分支，不是 fork；`ship-pr inspect` 显示它没有挂起的自动合入，也不在队列中。
  3. 改动触及 `formal_math/`、`scripts/fm_env.sh` 或 `.github/workflows/formal-math.yml` 的 PR：未触及受信面（`formal_math/verification/precheck/precheck.py` 的 `TRUSTED_FILES` 与 `formal_math/verification/`）时，同一 head 上 `formal-math-pr` 为 `completed/success`，且这项检查来自 `.github/workflows/formal-math.yml` 的 `pull_request_target` 运行，该运行绑定本 PR 号与源分支（经 check suite 反查运行，不只看检查名；precheck 按源分支名定角色，同一 SHA 换个分支判定可能不同），这是 #1926 新增的要求；触及受信面时，`formal-math-pr` 按设计判红，须有受保护环境 `formal-math-trusted-change` 里绑定本 PR 号与当前 head 的 `formal-math-trusted-release` 成功作业，没有就停在 merge-ready。改动 `formal_lab/` 的 PR，`formal-lab` 同样核来源（`.github/workflows/formal-lab.yml` 的 `pull_request` 运行，绑定本 PR 与源分支），且台账新引入的 `base_commit` 须指向 `main` 上的提交：同时改主线形式化与研究库台账的 PR，`base_commit` 会指向 PR 侧提交，squash 落地后不再是祖先，应拆成两张。
  4. 改动命中下方人工确认路径，或 `.github/workflows/`、`.github/actions/`、`.github/scripts/` 下路径的 PR（严格路径），入队时 head 须已追平 `origin/main`，且队列里没有其他条目；这只为不让条目注定被判红。真正的门是「合并组的树等于 PR head 的树」，由独立落地门在候选工作流之外执行，两人同时读到空队列先后入队这类竞态也由它挡住；`ci-ok` 里的合并组守卫（规则 3）是第二层。

  队列把 PR 叠在 `main` 最新提交与前序条目之上生成合并组提交，在上面重跑 `ci-ok` 与 `DevSkim`。`ci-ok` 里的合并组守卫（`.github/scripts/ci-merge-group-guard.py`，取合并组父提交里的版本运行）机械核对：队列为 SQUASH、ALLGREEN、每次合入 1 条，PR 不是 fork；在本仓有 write 或 admin 权限者发布的、绑定 PR 当前 head 的最后一条结论行为 `PASS` 或 `PASS+NOTES`，`base_sha` 等于 merge-base，`patch_id` 与 `--full-index` 重算值相同；合并组提交相对父提交的 `git diff --raw -z --no-renames --no-abbrev` 与 `<base_sha>..<head_sha>` 的逐字节相同（即下方豁免第 2 项的谓词）；触及形式化输入时，这些输入在合并组提交上与 PR head 的模式和对象相同，第 3 条的检查（绑定本 PR）与放行作业（Validate 步骤成功，按运行尝试与步骤编号取出的该步日志里 env 绑定本 PR 号与 head）成立，研究库台账新引入的 `base_commit` 是合并组提交的祖先，台账读取失败即判红；命中第 4 条路径时，合并组的树等于 PR head 的树。守卫与独立落地门都通过时，PR head 上的独审结论继承到合并组条目，不另派重绑定核验。守卫由候选提交里的 `ci.yml` 调用，改工作流的 PR 能改写这次调用，所以它只是第二层；独立落地门复用它的判定规则。守卫证明的是「有写权限的账号发布了绑定这一版本的结论」；代理共用账号，非作者身份仍由本节的流程担保。

  相对 strict 时代的放宽（#1926）：`main` 与前序条目改了本 PR 没碰过的路径时，不再由非作者重看本 PR 与这些改动的组合，组合只由合并组提交上的 `ci-ok`、`DevSkim` 兜底。前序条目改的是严格路径或人工确认路径时也一样：那些条目自己按第 4 条落地，但后续 PR 与它们的组合只由 CI 兜底。CI 不覆盖的跨文件契约因此可能失配，例如定义文件里指向代码的行号、文档对代码的引用、#2750 列出的研究库语义漂移。不在放宽之列的是：本 PR 改过的文件（守卫的 raw diff 核对）、本 PR 触及的形式化输入、本 PR 自身的严格路径。研究库有一处已知边界：`formal-lab` 在 PR 上测的是合并提交，若检查运行时 `main` 有它依赖的改动、入队前又被原样撤回，守卫比较 PR head 与合并组的输入会相等，而成功检查测的是第三份输入；独立落地门须绑定检查实际检出的树来排除它。

  入队后不再向该 PR 推送；同仓分支入队期间，服务端本来也会拒绝推送。要改先执行 `ship-pr cancel-pending`，读回为 `cancelled` 后再推送。守卫只在合并组运行时判一次。守卫通过后、条目落地前若出现有效的 `BLOCK`，发布者或主控立即执行 `ship-pr cancel-pending` 把它移出队列；这只在条目尚未落地时有效，来不及时它会落地，按事故处理并 revert，不算已拦住。条目被移出队列时，读 PR 时间线上的原因与合并组运行里 `changes` 作业的步骤摘要，按原因处理：查询失败、超时等临时故障，或冲突只来自已出队的前序条目，原 head 原样重新入队；结论行缺失、`patch_id` 不符或 `BLOCK`，补正结论行或返修后重审；改动或形式化输入与落地版本不符、严格路径的树不同、与 `main` 冲突，追平后在新 head 上按下方豁免的六项判断能否免重验，不满足即重审。不得加 bypass 名单，不得把队列改为 `HEADGREEN`、非 `SQUASH` 或每次多于 1 条，不得从 `ci-ok` 撤掉合并组守卫。

  **多线合入礼让**：合入或入队触及 `.github/` 的 PR 前（合并队列生效时只限 `.github/workflows/formal-math.yml`、`.github/workflows/formal-lab.yml`，以及 `scripts/fm_env.sh` 与形式化受信面），先执行 `gh pr list --state open` 核对在途 PR；若已有 `formal_math/`、`formal_lab/` 或 W1 线 PR 已全绿且具备合入条件，先让其落主干，再合入或入队本 PR，减少跨线追平。

  **非交集子系统追平 `main` 的机械重绑定豁免**（#2545 首版，用户 2026-12-06 / 2026-12-07 裁定；方向 C 由 #2661 增补，用户 2026-12-08 同意）：合并队列生效时，除严格路径外入队不需要追平；PR 仍因其他原因追平时，新 head 按以下六项判断能否免重验，不满足即由非作者重验。PR 在 `verified_head` 上已取得有效非作者 `PASS` 或 `PASS+NOTES`（已记录 `verified_head`、`verified_base`、`base_branch` 与 `patch_id`），随后仅因追平远端 `main`（`new_base`）生成新头提交 `new_head`（允许基于同一 `verified_head` 连续追平多次；本仓统一以 `--squash` 合入，本豁免核验的是最终 squash 树差分与已审树差分的逐字节恒等，不对中间追平历史形态作过程性承诺）时，若**同时满足以下六项**，可由主控直接完成机械重绑定后合入，豁免再派一轮独立重绑定子代理（任一项不满足或最终树出现任何冲突改写与额外变更时，仍须非作者独立进程重验）：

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
     - `git diff --full-index "$new_base" "$new_head" | git patch-id --stable` 的结果与原验证记录 `patch_id` 一致（原记录未用 `--full-index` 且含二进制文件时，先对 `verified_base..verified_head` 用同一命令重算）；
     - 方向 A 另须分别执行 `git rev-parse --verify "$new_head:formal_math"` 与 `git rev-parse --verify "$verified_head:formal_math"`，两者均退出 `0` 且输出的树对象 ID 相等。
     - 方向 C 另须 `git merge-base --is-ancestor "$verified_head" "$new_head"` 退出 `0`，并对 `formal_lab` 与 `formal_math` 两个目录分别执行 `git rev-parse --verify "$new_head:<目录>"` 与 `git rev-parse --verify "$verified_head:<目录>"`，四条命令均退出 `0`，且同一目录的两个树对象 ID 相等。
  3. **零高风险路径**：上述两侧 `--no-renames -z` 枚举出的全部路径均未命中下方两类高风险路径。
  4. **追平远端主干**：`new_base` 等于当前远端 `origin/main`。
  5. **新头必需检查（及方向 A 形式化门）均由 App `15368` 通过**：在 `new_head` 上核验 `ci-ok` 与 `DevSkim` 两项检查均存在、`app.id == 15368` 且状态为 `completed/success`；**方向 A 另须核验 `new_head` 上 `formal-math-pr` 检查存在、`app.id == 15368` 且状态为 `completed/success`**；**方向 C 另须核验 `new_head` 上 `formal-lab` 检查存在、`app.id == 15368` 且状态为 `completed/success`**；方向 B、C 不要求 `formal-math-pr`；缺任一项即停止。
  6. **继承留痕与合入绑定**：不改写原非作者 `PASS` / `PASS+NOTES` 记录；在 PR 评论中链接原独审结论，明示命中方向（方向 A、B 或 C）及 `new_head` 依本豁免基于最终 squash 树恒等继承该结论，并实录上述各项核验命令的退出码与输出（含方向 A、C 触及 `ci.yml` 时的三作业契约比对，方向 B 累计追平或方向 C 本 PR 改动含 `.github/devskim-reviewed-1488.json` 时的 JSON 语义差分，方向 C 的两组树对象 ID）、`verified_head -> new_head`、`verified_base -> new_base`、`base_branch`、`patch_id` 及 `new_head` 上 `ci-ok`、`DevSkim`（方向 A 另含 `formal-math-pr`，方向 C 另含 `formal-lab`）的 check-run ID。合入时 `--match-head-commit` 传入 `new_head`；合并队列生效时改为入队的 `expectedHeadOid` 传入 `new_head`，并按「合并队列」第 1 条为 `new_head` 写结论行。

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

  命中任一类时，在 merge-ready 状态（合入或入队之前）停下，列出命中的路径，等人明确确认该 PR 的当前 head。改动路径无法读全时，先补齐清单再判定。未命中时直接合入或入队，不等人工确认。
- **After** "A queue-required branch can turn a plain merge into queue admission, so it takes the same rules."
  `main` 的合并队列只在独立落地门就绪后启用，那时它满足这一句：独立落地门在即将落地的合并组提交上，于候选工作流之外核对在本仓有 write 或 admin 权限者发布的、绑定落地 head 的结论行与重算的 `patch_id`，落地改动与已审改动逐字节相同，形式化检查、放行作业与研究库实际测过的树，以及严格路径的落地树等于已审 head 的树；`ci-ok` 里的合并组守卫按同一规则再判一次（见「合并队列」一段）。独立落地门就绪前，按本句不启用队列、不入队。仍不挂自动合入：不用 `gh pr merge`、`--auto` 或网页上的 Merge when ready。
- **In** "On GitHub, use `gh pr merge <pr> --repo <owner/repo> --squash --match-head-commit <verified-head>`"
  合并队列未生效时，执行 `gh pr merge <pr> --repo Newchanlun/NewChanlun --squash --match-head-commit <verified-head>`（命中上方机械重绑定豁免时传入重绑定后的 `new_head`）。不挂自动合入。

  合并队列生效时，用 GraphQL `enqueuePullRequest` 入队，`expectedHeadOid` 传已审 head（或重绑定后的 `new_head`），不传 `jump`：

  ```bash
  pr_id=$(gh pr view <pr> --repo Newchanlun/NewChanlun --json id --jq .id)
  gh api graphql -f id="$pr_id" -f oid=<verified-head> -f query='
    mutation($id: ID!, $oid: GitObjectID!) {
      enqueuePullRequest(input: {pullRequestId: $id, expectedHeadOid: $oid}) {
        mergeQueueEntry { position state }
      }
    }'
  ```

  它只在 PR 能立即入队时成功。不用 `gh pr merge`：队列下它调用 `enablePullRequestAutoMerge`，必需检查没过时会挂自动合入，而 GitHub 只在无写权限者推送或改目标分支时撤销自动合入。

  两种方式都读回 PR 的 `state`、`mergedAt`、`baseRefName`、`headRefOid` 和 `mergeCommit`，确认已合入 `main`，且 `headRefOid` 等于已审 head。队列下另核：`mergeCommit` 等于某次 `merge_group` 事件的 `ci.yml` 成功运行的 `head_sha`，且该运行 `changes` 作业的步骤摘要里守卫给出 `guard=pass`；命中严格路径的 PR，`mergeCommit` 的树等于已审 head 的树；以 `mergedAt` 为时点，按守卫同一规则（在本仓有 write 或 admin 权限者发布、绑定已审 head 的最后一条结论行）判断，结论仍为 `PASS` 或 `PASS+NOTES`。再 fetch `origin/main`，确认 squash 提交已进入该分支历史。任一不符即停止合入与入队，报告实际状态。队列下合入后在 PR 评论留痕：独审评论链接、`verified_head`、`base_sha`、`patch_id`、合并组运行链接与落地 SHA。
- **In** "compare the landing revision, including the base OID, with the approved record"
  合并队列下，base OID 随前序条目变化是预期的，不构成撤销理由：每个合并组提交都由守卫与必需检查重判。head 与已审 head 不同时，执行 `ship-pr cancel-pending`。
