# #2596 声明入锁工位（decl）执行报告

## 分支与提交

- 仓库：`Newchanlun/NewChanlun`
- 分支：`decl/fm-w3-rhythm-timeline`
- 基线提交：`dd7932dbf7db4ed7eda2ef49ecd91b632c0df1c7`（已由 `git merge-base --is-ancestor` 核实包含 `dd7932dbf7db4ed7eda2ef49ecd91b632c0df1c7`）
- 分支头提交：`4e848488cffcc345963be9565e85a2dec3378778`
- 独立完整克隆路径：OrbStack 原生文件系统 `/var/tmp/w3-timeline-decl/repo`（受信基线检出位于 `/var/tmp/w3-timeline-decl/trusted-base`；独占依赖副本 `/var/tmp/w3-timeline-decl/packages` 用完已删除；内存盘 `--workdir` `/tmp/w3-timeline-decl-draft` 与 `/tmp/w3-timeline-decl-final` 均已清空）
- 定义原件：`pack/w3-stmts` 提交 `39632e5bae5ee962d951d7dff5b8f42ff52f5b77` 的 `pack/w3-stmts/RhythmTimelineFrozen.lean`
- `formal_math/Chan/Defs/Signal/RhythmTimeline.lean`：81 行，8635 字节，SHA-256 `90782c8fba040786d199a1fd5535a2885d735deadd301d1a008d7acedbbd2cf9`，Git blob `7e12a9ef4516a9c26f74222850615d75f8813722`（与封闸原件逐字节一致）

## 五个文件的增删行数

`git diff --numstat dd7932dbf7db4ed7eda2ef49ecd91b632c0df1c7 4e848488cffcc345963be9565e85a2dec3378778`：

- `.github/devskim-reviewed-1488.json`：+1 / -1
- `formal_math/Chan/Defs/Signal/RhythmTimeline.lean`：+81 / -0
- `formal_math/HISTORY.md`：+2 / -2
- `formal_math/formalization.yaml`：+3 / -2
- `formal_math/statement-lock.json`：+36 / -0

## 声明锁核对

- 核对命令：`python3 /Volumes/AgentStorage/fm/tmp/fm-pre-w3-timeline-decl/verify_lock_diff.py /Users/silencehan/OrbStack/ubuntu/var/tmp/w3-timeline-decl/repo dd7932dbf7db4ed7eda2ef49ecd91b632c0df1c7`
- 结果：`base_keys=3628`、`head_keys=3664`、`removed=0`、`changed=0`、`added=36`、`format_ok=True`、`VERIFY_OK`
- 详见 `verify_lock_diff.log`

## 声明名 `#check` 结果

- B-27 一段 7 个声明名与 B-7 一段 18 个声明名（合计 25 个；任务书括号列举 1+3+1+1+1+4+1+4+2 共 18 个）全部通过 Lean 4.36.0 `#check @<全名>` 检查，退出码 0。
- 详见 `check_decls.log`

## 预检结果

- 命令：`orb run bash -lc 'python3 -I /var/tmp/w3-timeline-decl/trusted-base/formal_math/verification/precheck/precheck.py /var/tmp/w3-timeline-decl/repo dd7932dbf7db4ed7eda2ef49ecd91b632c0df1c7 4e848488cffcc345963be9565e85a2dec3378778 decl/fm-w3-rhythm-timeline'`
- 输出：`PRECHECK GREEN OK 4e848488cffcc345963be9565e85a2dec3378778 role=decl`

## 七步闸门结果

- 首次尝试草稿轮将 `--workdir` 放在 `/dev/shm/w3-timeline-decl-draft` 时，触发 `FM FAULT prepare WORKDIR /dev/shm/w3-timeline-decl-draft 工作目录与受保护路径重叠：/dev`；改用 OrbStack 的 tmpfs 内存盘 `/tmp` 后执行正常。
- 草稿轮（临时提交 `dca9803cb14e017309fd6bb5db3f20d3a657a06b`，仅用于提取审计器所算 36 条新锁摘要与编译 `.olean`）：第 1 至 6 步全绿，第 7 步仅报 `RhythmTimeline.lean` 的 36 条 `LOCK_UNLISTED`（无 `LOCK_CHANGED`、无 `LOCK_REMOVED`）。
- 终轮（分支头提交 `4e848488cffcc345963be9565e85a2dec3378778`，一次通过，无失败重跑）：
  - `FM STEP 1 precheck GREEN 0.5s role=decl`
  - `FM STEP 2 fetch GREEN 1.5s 受信 840 个文件，内容 151 个模块，配置取自基线，9 个依赖缓存 HEAD 匹配清单且工作树干净，核验 1519 棵 Git 树`
  - `FM STEP 3 auditor GREEN 4.9s binary=/tmp/w3-timeline-decl-final/trusted/verification/auditor/.lake/build/bin/fm_audit sha256=f77bbec2275b612ee38f98d91f4c0e1a9cfc9f928c9cad94a716202badb11369`
  - `FM STEP 4 headers GREEN 0.1s 151 个文件头`
  - `FM STEP 5 shape GREEN 148.9s 151 个文件分 38 组库导入，6320 条命令，134 个派生目标类节点；传递闭包 3428 个模块（含工具链）；1764 个外部模块通过 Lake 只读缓存核验`
  - `FM STEP 6 build GREEN 94.5s 151 个模块都有产物，.lake 全部目录项合乎形状表`
  - `FM STEP 7 env GREEN 6.4s 151 个模块，3664 条锁行`
  - `FM RESULT GREEN 七步全绿`

## DevSkim 复跑结果

- 扫描镜像：`devskim-scanner:1.0.90`（`devskim` `1.0.90+fb2d676ce4`）
- 审定清单改动核对：`files_total=50`，`changed_paths=['formal_math/statement-lock.json']`，`old_lock_sha256=7e6ca09dcfe3bf4fa0dac83926b66b4f4cddcd28e782237681a22ea22461f9ca`，`new_lock_sha256=87d6f9ed2069d5edc3bf4872542e80a036e5709cf425cf65c74c4067059703b4`，`old_results=3628`，`new_results=3664`，`DEVSKIM_ALLOWLIST_DIFF_OK`
- 复跑门禁结果：SARIF findings `3664`，Reviewed false-positive results `3664`，相对基线新增 `0`，退出码 `0`（PASS）。

## 引文登记判定

- `precheck.py` 与 `runner/run.py` 均不校验 `formalization.yaml` 的 `citations` 与 `HISTORY.md` 或 `history_revision` 中课行号的覆盖关系；`gate11/report_citations.py` 仅报告不阻断（实测退出码 0，硬证据引文 0 条，未能解析标记 0 条）。因此未向 B-7、B-27 的 `citations` 追加条目。
