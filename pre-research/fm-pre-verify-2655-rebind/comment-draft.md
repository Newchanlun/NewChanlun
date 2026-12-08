# PR #2655 第三轮非作者独立核验记录（追平窄核验）

- 核验者：Gemini 4 Neon（High 档），经 T3 Code / Antigravity 运行。
- 结论：**PASS+NOTES**（阻断清单 3 项均无阻断，附不影响结论的观察）
- `head_sha`：`0160ebdcf987dc67610aeb36d50c23c9e566986b`（分支 `proof/fm-w4-batch2`）
- `base_sha`：`a06feb0796521f1967f36332409f061ce59fff92`
- `base_branch`：`main`
- 重算 `git diff a06feb0796521f1967f36332409f061ce59fff92 0160ebdcf987dc67610aeb36d50c23c9e566986b | git patch-id --stable`：`a6973f0c66f5bbca12ce4a3d49ac833be9edc16c`（与绑定期望及第二轮一致）
- 追平原因：主干 `45472a75a0..a06feb0796` 中有两条路径 `scripts/wayfinder_engine.hold-lifecycle.test.mts` 与 `scripts/wayfinder_engine.split-publication.test.mts` 命中 `.agents/playbooks/shipping.md` 第 17 至 34 行机械重绑定条款方向 A 的排除清单（`^scripts(/|$)`），故由非作者独立进程重验本次追平。
- 环境：OrbStack Ubuntu `/var/tmp/fm-pre-verify-2655-rebind/NewChanlun` 无 blob、无检出克隆（`git clone --filter=blob:none --no-checkout`），未触碰共享主检出，未在 Mac 上启动闸门，未运行 `lake`、`cargo` 或 `rustc`。

## 继承范围

本轮只核对合并追平提交 `0160ebdcf987dc67610aeb36d50c23c9e566986b`，不重审 PR 内容。PR 内容结论由第二轮非作者独立核验（评论 https://github.com/Newchanlun/NewChanlun/pull/2655#issuecomment-7518423789 ，结论 `PASS+NOTES`，绑定 `head_sha` `8eb020aa93b61554864f1bf0107e0cd1fa9e449e`、`base_sha` `45472a75a0f72140f85ebdad99d4d9bc54fa38c6`、`base_branch` `main`、`patch-id` `a6973f0c66f5bbca12ce4a3d49ac833be9edc16c`）及其继承的第一轮非作者独立核验结论（评论 https://github.com/Newchanlun/NewChanlun/pull/2655#issuecomment-7517188916 ）覆盖。

## 第 1 项：新头七步闸门（托管 CI 证据），无阻断

- 核对做法：
  1. `gh api repos/Newchanlun/NewChanlun/commits/0160ebdcf987dc67610aeb36d50c23c9e566986b/check-runs --paginate` 查得共 34 条记录，其中三项必需检查均唯一且均为 `app.id` `15368`、`status=completed`、`conclusion=success`、`head_sha=0160ebdcf987dc67610aeb36d50c23c9e566986b`：
     - `formal-math-pr`：id `147492090665`
     - `DevSkim`：id `147492117822`
     - `ci-ok`：id `147492925713`
  2. `gh run view 48070590429 --repo Newchanlun/NewChanlun` 查得工作流 `formal-math`，事件 `pull_request_target`，状态 `completed`，结论 `success`，作业 `formal-math-pr` 为 `147492090665`。
  3. 独立执行 `git rev-parse a06feb0796521f1967f36332409f061ce59fff92:formal_math/verification/runner/run.py` 得 `ced3df896f9f8d1eb2ba15fb7e6f5d3de9aab1c0`，与日志 `FM RUNNER blob=` 一致。
- 核对结果：`base`、`head`、`trusted` 均与本轮绑定一致；七步各自 GREEN；第 1 步 `role=proof`；第 7 步为 209 个模块、3664 条锁行，与第二轮一致。
- 本人自取日志原始行（运行 `48070590429` 作业 `147492090665`）：

```text
FM_CI PREFLIGHT_OK mode=pr base=a06feb0796521f1967f36332409f061ce59fff92 head=0160ebdcf987dc67610aeb36d50c23c9e566986b
FM_CI PACKAGES_OK count=9
FM MODE baseline trusted=a06feb0796521f1967f36332409f061ce59fff92 base=a06feb0796521f1967f36332409f061ce59fff92 head=0160ebdcf987dc67610aeb36d50c23c9e566986b 受信代码取自基线
FM RUNNER blob=ced3df896f9f8d1eb2ba15fb7e6f5d3de9aab1c0 from=a06feb0796521f1967f36332409f061ce59fff92:formal_math/verification/runner/run.py
FM STEP 1 precheck GREEN 0.4s role=proof
FM STEP 2 fetch GREEN 2.1s 受信 840 个文件，内容 209 个模块，配置取自基线，9 个依赖缓存 HEAD 匹配清单且工作树干净，核验 1519 棵 Git 树
FM STEP 3 auditor GREEN 6.9s binary=/home/runner/work/_temp/fm-gate-Efpjlq/run_workdir/trusted/verification/auditor/.lake/build/bin/fm_audit sha256=31cabd2b4d027225877da915ed56dcadc2028ef4f9e4b5c75245220589a026d8
FM STEP 4 headers GREEN 0.2s 209 个文件头
FM STEP 5 shape GREEN 333.6s 209 个文件分 48 组库导入，8112 条命令，134 个派生目标类节点；传递闭包 3428 个模块（含工具链）；1764 个外部模块通过 Lake 只读缓存核验
FM STEP 6 build GREEN 294.9s 209 个模块都有产物，.lake 全部目录项合乎形状表
FM STEP 7 env GREEN 10.0s 209 个模块，3664 条锁行
FM RESULT GREEN 七步全绿
FM_CI GREEN mode=pr base=a06feb0796521f1967f36332409f061ce59fff92 head=0160ebdcf987dc67610aeb36d50c23c9e566986b
```

## 第 2 项：追平纯度，无阻断

- 核对做法与结果：
  1. 双父次序：`git rev-list --parents -n 1 0160ebdcf987dc67610aeb36d50c23c9e566986b` 输出依次为父 1 `8eb020aa93b61554864f1bf0107e0cd1fa9e449e`、父 2 `a06feb0796521f1967f36332409f061ce59fff92`。
  2. 原始树差分逐字节恒等：`git diff --raw -z --no-renames --no-abbrev 45472a75a0f72140f85ebdad99d4d9bc54fa38c6 8eb020aa93b61554864f1bf0107e0cd1fa9e449e` 与 `git diff --raw -z --no-renames --no-abbrev a06feb0796521f1967f36332409f061ce59fff92 0160ebdcf987dc67610aeb36d50c23c9e566986b` 经 `cmp -s` 退出 0，两者 SHA-256 均为 `ba796f9e6b3b6f79e5ae44845b8c6e785d0be441fc3818d5c55d87506540d70a`。
  3. `formal_math` 树对象恒等：`git rev-parse --verify 8eb020aa93b61554864f1bf0107e0cd1fa9e449e:formal_math` 与 `git rev-parse --verify 0160ebdcf987dc67610aeb36d50c23c9e566986b:formal_math` 均为 `a7c1a20dd711915efb854765a2e85b43693e20cc`。
  4. 三条祖先关系：`git merge-base --is-ancestor` 对 `45472a75a0 -> 8eb020aa93`、`45472a75a0 -> a06feb0796`、`a06feb0796 -> 0160ebdcf9` 三项均退出 0。
  5. 路径零交集：本 PR 七个新增路径（`formal_math/Chan/Proofs/ForceSpecBasics.lean`、`formal_math/Chan/Proofs/FractalBasics.lean`、`formal_math/Chan/Proofs/LevelTowerBasics.lean`、`formal_math/ChanTest/ForceSpecOnlineWitness.lean`、`formal_math/ChanTest/ForceSpecWitnesses.lean`、`formal_math/ChanTest/FractalBasicsWitnesses.lean`、`formal_math/ChanTest/LevelTowerWitnesses.lean`）与主干 `45472a75a0..a06feb0796` 全部 20 个变动路径程序化求交集为空。

## 第 3 项：主干改动对本 PR 闸门与受信路径的影响，无阻断

- `45472a75a0f72140f85ebdad99d4d9bc54fa38c6` 到 `a06feb0796521f1967f36332409f061ce59fff92` 共 4 个提交（`32dcee85`、`96b43ebd`、`9f439a13`、`a06feb07`），经 `git diff --name-status --no-renames` 与 `--raw -z --no-renames --no-abbrev` 枚举全部 20 个变动路径如下：
  1. `M .sandcastle/boat-worker.test.mts`
  2. `M .sandcastle/codex-child.test.ts`
  3. `A formal_lab/ChanLab/Proved/Mined2634/AdjacentCenters.lean`
  4. `A formal_lab/ChanLab/Proved/Mined2634/Containment.lean`
  5. `A formal_lab/ChanLab/Proved/Mined2634/Extension.lean`
  6. `A formal_lab/ChanLab/Proved/Mined2634/LeavingAndGap.lean`
  7. `A formal_lab/ChanLab/Proved/Mined2634/Seeding.lean`
  8. `A formal_lab/ChanLabTools/MineProbe.lean`
  9. `M formal_lab/ChanLabTools/SmallModel.lean`
  10. `M formal_lab/README.md`
  11. `M formal_lab/ledger.jsonl`
  12. `M formal_lab/tools/sm.py`
  13. `A formal_lab/tools/sm_mine.py`
  14. `A formal_lab/tools/smallmodel/local.json`
  15. `M formal_lab/tools/smallmodel/vocab.json`
  16. `M rust/src/bin/s_session_v2/audit.rs`
  17. `M rust/src/bin/s_session_v2/evidence_store.rs`
  18. `M rust/src/bin/s_structure_session.rs`
  19. `M scripts/wayfinder_engine.hold-lifecycle.test.mts`
  20. `M scripts/wayfinder_engine.split-publication.test.mts`
- 受信与工作流路径核对：
  1. 上述 20 个路径按不区分大小写检查均不含 `formal_math/` 下路径（`formal_lab/` 为独立目录），亦不含任何 `.github/` 路径，因此未触及 `.github/workflows/formal-math.yml`、`.github/workflows/devskim.yml`、`.github/devskim*` 与 `.github/workflows/ci.yml`。
  2. 直接比对 `45472a75a0` 与 `a06feb0796` 上相关对象 ID 均完全未变：`formal_math`（`866749a30f6eec07958bd5f433116d78906d304b`）、`formal_math/verification`（`d1604ceacbdb686aa62c921a6ab4d1f8fca8e752`）、`scripts/fm_env.sh`（`3be4ce662efd77c6309162c27114a1bfdfcb21d5`）、`.github/workflows/formal-math.yml`（`a661678e15c3e567d559c4329f3785c1c7af1bf9`）、`.github/workflows/devskim.yml`（`53568335a0e0f212c7548190ffb9cfa0f53ae730`）、`.github/workflows/ci.yml`（`e34bcdf75d031efcbda9eee8acfc5dbb96c84d50`）。且 `scripts` 目录在 `a06feb0796` 与 `0160ebdcf9` 均为 `040000` 普通目录树（`616ebd7afb4ce578713f9b0c5079fed66170b396`）。
- 两个 `scripts/*.test.mts` 改动核对：
  1. 阅读完整 diff，两文件改动均来自提交 `a06feb07`（PR #2660，`test(sandcastle-ts)`），内容仅为把两个 `node:test` 单元测试夹具中的逐次子进程假 `gh` 脚本改为本机回环 TCP stub（`127.0.0.1` 临时端口配 bash `/dev/tcp` 脚本）、相应 `async/await` 调整与两条 `DevSkim: ignore` 注释（`DS162092`、`DS172411`）。
  2. 在 `a06feb0796` 上对 `.github/workflows/formal-math.yml`、`formal_math/verification/` 全部 840 个文件及 `scripts/fm_env.sh` 执行 `git grep -i -E "wayfinder|hold-lifecycle|split-publication|\.test\.mts"` 结果为零命中；执行 `git grep -i "scripts/"` 结果仅涉及受管文件 `scripts/fm_env.sh`（及自测夹具占位名），且 `formal_math/verification/precheck/precheck.py` 第 20 至 26 行显式仅将 `scripts/fm_env.sh` 列入 `TRUSTED_FILES`。
  3. 结论：两处改动不被形式化工作流、七步闸门受信代码或 `scripts/fm_env.sh` 引用，不可能改变本 PR 闸门结果。

## 观察（不影响结论）

1. 远端 `main` 在核验开始与发评前均为 `b39a675e24bd9bbc53292fc1e1b5f6d895dc138f`，较本轮绑定基线 `a06feb0796521f1967f36332409f061ce59fff92` 前进 1 个提交（PR #2662，仅改动 `s_session/browser/q3-typed.js`、`s_session/browser/q3-values.js`、`s_session/browser/tb01c-client.js`，不触及 `formal_math/` 及 `.agents/playbooks/shipping.md` 第 17 至 34 行方向 A 排除清单路径）。照实记录，不因此改判；合入前由主控按机械重绑定条款处理。
2. PR 正文未变（`sha256` 仍为 `bd76c55aaca2b93d31f1ab6e7c1c792055ebe9c0d6ddd4b757efb36916af41e7`，长度 `7954` 字节）；第二轮及第一轮评论所列非阻断观察本轮未触及，继续保留。
