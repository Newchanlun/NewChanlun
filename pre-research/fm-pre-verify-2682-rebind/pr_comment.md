## PR #2682 非作者独立核验记录（第三轮，追平窄核验）

- 核验者：Gemini 4 Neon (High)；非作者独立进程，只读核验，未合入，未改动 PR 状态、标题或正文，未推送业务分支，未改动任何 issue。
- 结论：**PASS+NOTES**（阻断清单三项全部通过，无阻断项，附非阻断观察）。
- 绑定：`head_sha` `5f8e1891da18d3527b65c6fac240eb00c74a39dd`（分支 `proof/fm-w4-batch3`），`base_sha` `4feb7777268e30022817a5d7d4ed25eb58a380d8`，`base_branch` `main`。
- 重算 `git diff 4feb7777268e30022817a5d7d4ed25eb58a380d8 5f8e1891da18d3527b65c6fac240eb00c74a39dd | git patch-id --stable`：`a1bf3d8fc27e467b917dff6ce1281643e0c4a753`（与期望值及第二轮 `85116cdac6..ca93083bff` 重算值 `a1bf3d8fc27e467b917dff6ce1281643e0c4a753` 一致）。
- 触发原因：本次主干追平区间 `85116cdac6f24c2e9e1516e1834097f9758e5dbf` 到 `4feb7777268e30022817a5d7d4ed25eb58a380d8` 包含 `.agents/playbooks/shipping.md`，命中该文件机械重绑定豁免条款方向 A 的排除清单（`^\.agents/playbooks/shipping\.md$`），故由非作者独立进程重验本次追平。

### 继承范围

本轮只核对合并提交 `5f8e1891da18d3527b65c6fac240eb00c74a39dd` 将 PR 追平到主干 `4feb7777268e30022817a5d7d4ed25eb58a380d8` 的纯度、检查状态及主干区间改动影响，不重审 PR 的证明与见证内容。PR 内容结论完整继承第二轮核验评论 https://github.com/Newchanlun/NewChanlun/pull/2682#issuecomment-7532126759 （结论 `PASS+NOTES`，绑定头 `ca93083bff4c2db9a551d4f55cb2f7623787e69c`，基线 `85116cdac6f24c2e9e1516e1834097f9758e5dbf`，`base_branch` `main`，`patch-id` `a1bf3d8fc27e467b917dff6ce1281643e0c4a753`）及其所继承的第一轮核验结论。

### 第 1 项：新头上三项检查与七步闸门，通过

- 核对做法：调用 `gh api repos/Newchanlun/NewChanlun/commits/5f8e1891da18d3527b65c6fac240eb00c74a39dd/check-runs --paginate` 核验全部 check-runs；调用 `gh api repos/Newchanlun/NewChanlun/actions/runs/48168155265` 核验 `formal-math` 工作流事件与结论；调用 `gh run view 48168155265 --repo Newchanlun/NewChanlun --job 147838555643 --log` 提取七步闸门结果行；在 OrbStack Linux 独立无 blob 克隆中运行 `git rev-parse 4feb7777268e30022817a5d7d4ed25eb58a380d8:formal_math/verification/runner/run.py` 比对对象号。未在 Mac 上启动闸门或 lake。
- 核对结果：
  - `formal-math-pr`：check-run id `147838555643`，`app.id` `15368`，`status` `completed`，`conclusion` `success`，`head_sha` `5f8e1891da18d3527b65c6fac240eb00c74a39dd`（运行号 `48168155265`，工作流 `.github/workflows/formal-math.yml`，事件为 `pull_request_target`）。
  - `DevSkim`：check-run id `147838577782`，`app.id` `15368`，`status` `completed`，`conclusion` `success`，`head_sha` `5f8e1891da18d3527b65c6fac240eb00c74a39dd`（运行号 `48168161956`）。
  - `ci-ok`：check-run id `147839262328`，`app.id` `15368`，`status` `completed`，`conclusion` `success`，`head_sha` `5f8e1891da18d3527b65c6fac240eb00c74a39dd`（运行号 `48168162182`）。
  - 该头其余 check-runs 均为 `success` 或 `skipped`，无失败或进行中项。
  - 从作业 `147838555643` 日志中自行提取的各步结果行如下：
    - `FM_CI PREFLIGHT_OK mode=pr base=4feb7777268e30022817a5d7d4ed25eb58a380d8 head=5f8e1891da18d3527b65c6fac240eb00c74a39dd`
    - `FM MODE baseline trusted=4feb7777268e30022817a5d7d4ed25eb58a380d8 base=4feb7777268e30022817a5d7d4ed25eb58a380d8 head=5f8e1891da18d3527b65c6fac240eb00c74a39dd 受信代码取自基线`
    - `FM RUNNER blob=ced3df896f9f8d1eb2ba15fb7e6f5d3de9aab1c0 from=4feb7777268e30022817a5d7d4ed25eb58a380d8:formal_math/verification/runner/run.py`
    - `FM STEP 1 precheck GREEN 0.4s role=proof`
    - `FM STEP 2 fetch GREEN 1.8s 受信 840 个文件，内容 218 个模块，配置取自基线，9 个依赖缓存 HEAD 匹配清单且工作树干净，核验 1519 棵 Git 树`
    - `FM STEP 3 auditor GREEN 7.0s binary=/home/runner/work/_temp/fm-gate-3fHCs8/run_workdir/trusted/verification/auditor/.lake/build/bin/fm_audit sha256=31cabd2b4d027225877da915ed56dcadc2028ef4f9e4b5c75245220589a026d8`
    - `FM STEP 4 headers GREEN 0.2s 218 个文件头`
    - `FM STEP 5 shape GREEN 323.7s 218 个文件分 48 组库导入，8713 条命令，134 个派生目标类节点；传递闭包 3428 个模块（含工具链）；1764 个外部模块通过 Lake 只读缓存核验`
    - `FM STEP 6 build GREEN 315.7s 218 个模块都有产物，.lake 全部目录项合乎形状表`
    - `FM STEP 7 env GREEN 10.0s 218 个模块，3664 条锁行`
    - `FM RESULT GREEN 七步全绿`
    - `FM_CI GREEN mode=pr base=4feb7777268e30022817a5d7d4ed25eb58a380d8 head=5f8e1891da18d3527b65c6fac240eb00c74a39dd`
  - 逐项核对：`base`、`head`、`trusted` 与本轮绑定相同；七步各自 `GREEN`；第 1 步 `role=proof`；第 7 步为 218 个模块与 3664 条锁行；`git rev-parse 4feb7777268e30022817a5d7d4ed25eb58a380d8:formal_math/verification/runner/run.py` 输出 `ced3df896f9f8d1eb2ba15fb7e6f5d3de9aab1c0`，与日志 `FM RUNNER blob=` 一致。

### 第 2 项：追平纯度，通过

- 核对做法：在 OrbStack Linux 的独立无 blob 克隆（`/var/tmp/fm-pre-verify-2682-rebind/repo`）中核查父提交、四条祖先关系、`git diff --raw -z --no-renames --no-abbrev` 逐字节比对、`git patch-id --stable` 重算、`formal_math` 树对象 ID 比对以及双侧路径交集。
- 核对结果：
  - 父提交：`git show -s --format='%P' 5f8e1891da18d3527b65c6fac240eb00c74a39dd` 输出依次为 `ca93083bff4c2db9a551d4f55cb2f7623787e69c` 与 `4feb7777268e30022817a5d7d4ed25eb58a380d8`。
  - 原始树差分逐字节恒等：`git diff --raw -z --no-renames --no-abbrev 85116cdac6f24c2e9e1516e1834097f9758e5dbf ca93083bff4c2db9a551d4f55cb2f7623787e69c` 与 `git diff --raw -z --no-renames --no-abbrev 4feb7777268e30022817a5d7d4ed25eb58a380d8 5f8e1891da18d3527b65c6fac240eb00c74a39dd` 均为 1306 字节，SHA-256 均为 `2b54480dd34e937b61f9b790a79c07d31027a6db4e4b44916ae0025af377aff1`，`cmp -s` 退出码 `0`，逐字节相同。
  - `formal_math` 树对象 ID：`git rev-parse --verify ca93083bff4c2db9a551d4f55cb2f7623787e69c:formal_math` 与 `git rev-parse --verify 5f8e1891da18d3527b65c6fac240eb00c74a39dd:formal_math` 均退出 `0`，输出均为 `0d411acab31aaf5b7b295cd38cab5e46c8ee1041`。
  - 祖先关系：`git merge-base --is-ancestor` 检验 `85116cdac6` 是 `ca93083bff` 祖先、`85116cdac6` 是 `4feb777726` 祖先、`4feb777726` 是 `5f8e1891da` 祖先均退出 `0`（另 `ca93083bff` 是 `5f8e1891da` 祖先亦退出 `0`）。
  - 路径零交集：本 PR 9 个新增路径（`formal_math/Chan/Proofs/{CarryNineBasics,LivenessBasics,PenBasics,SameLevelNoCapBasics}.lean` 与 `formal_math/ChanTest/{CarryNineBoundaryWitnesses,CarryNineWitnesses,LivenessWitnesses,PenBasicsWitnesses,SameLevelNoCapWitnesses}.lean`）与主干追平区间 8 个修改路径的交集为空（精确匹配与忽略大小写匹配均为空）。

### 第 3 项：主干追平区间改动影响核查，通过

- 核对做法：枚举 `85116cdac6f24c2e9e1516e1834097f9758e5dbf` 到 `4feb7777268e30022817a5d7d4ed25eb58a380d8` 的全部提交（共 2 个：`63598a94` #2685 与 `4feb7777` #2684）与全部路径，逐项比对排除规则、高风险路径、`.github/workflows/ci.yml` 的 YAML 结构契约，以及 `.agents/playbooks/shipping.md` 在两基线上的全文与差分。
- 全部 8 个改动路径（无新增、无删除、无重命名）：
  1. `.agents/playbooks/shipping.md`（`M`，`100644`）
  2. `.github/scripts/s-session-test-weights.tsv`（`M`，`100644`）
  3. `.github/scripts/test-feature-delta.sh`（`M`，`100755`）
  4. `.github/scripts/test-shard.py`（`M`，`100644`）
  5. `.github/scripts/test_native_prebuilt_bin.py`（`M`，`100644`）
  6. `.github/scripts/test_test_shard.py`（`M`，`100644`）
  7. `.github/workflows/ci.yml`（`M`，`100644`）
  8. `rust/src/bin/s_session_v3/state.rs`（`M`，`100644`）
- 闸门与受信路径核查：上述 8 个路径中无任何 `formal_math/` 下路径，无 `.github/workflows/formal-math.yml`、`.github/workflows/devskim.yml` 或 `.github/devskim` 相关路径，无 `.github` 与 `.github/workflows` 大小写变体，且两侧路径均未命中 `shipping.md` 两类高风险路径。
- `.github/workflows/ci.yml` 契约比对：该文件在 `85116cdac6` 与 `4feb777726` 上均为 `100644` 普通文件；PyYAML `safe_load` 解析后，全部非 `jobs` 顶层字段（`name`、`on`、`concurrency`）完全一致，`jobs.changes`、`jobs.test`、`jobs.ci-ok` 三个作业定义完全一致；全文件唯一发生语义变化的作业仅为 `rust-test-s-session`（注释更新及 `--light-weight-scale 3.5` 改为 `1.0`），未改动触发条件、`formal_math_only` 路由、全仓守卫快路径与 `ci-ok` 汇总契约。
- `.agents/playbooks/shipping.md` 差分核查：已通读 `85116cdac6` 与 `4feb777726` 两个版本的全文及完整差分（由 #2684 / #2661 引入）。本次改动仅在机械重绑定豁免条款中增补「方向 C（只改研究库 `formal_lab/` 的 PR）」，包括条款头注记、第 1 项并列方向增补与方向 C 细则、第 2 项方向 C 附加核验、第 5 项注明方向 B 与 C 不要求 `formal-math-pr`、第 6 项增补方向 C 留痕字段。方向 A 的完整规则文本逐字节未变，既未放宽也未收紧方向 A 的任何条件；高风险路径清单与 `--squash --match-head-commit` 合入流程均未改动，对本 PR 的合入方式无任何实质影响。

### 观察（不影响结论）

- O1（远端 `main` 继续前进）：开工核验时 PR #2682 当前头仍为 `5f8e1891da18d3527b65c6fac240eb00c74a39dd`、基线为 `4feb7777268e30022817a5d7d4ed25eb58a380d8`，但远端 `main` 已前进 1 个提交至 `325822d1db1b5ade6a91a78a498bcf6a606b3195`（`#2686`），GitHub 当前报告 `mergeable_state` 为 `behind`。照实记录，不影响本次对 `4feb777726` 到 `5f8e1891da` 追平的核验结论；合入前需由主控按规程另行处理对新 `main` 的追平。
- O2（沿用第二轮观察）：本轮窄核验继承第二轮核验评论 https://github.com/Newchanlun/NewChanlun/pull/2682#issuecomment-7532126759 中所记的既有非阻断观察。

### 核验产物

任务目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-verify-2682-rebind/`（将同步至镜像分支）：`check-runs.json`、`job-147838555643.log`、`fm_ci_lines.log`、`round2-comment.json`、`shipping_85116cdac6.md`、`shipping_4feb777726.md`、`shipping.diff`、`ci_yml.diff`、`verify_all.py`、`verify_all.log`、`pr_comment.md`。
