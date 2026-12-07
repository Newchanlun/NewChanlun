# #2596 声明入锁工位（decl）执行报告

## 分支与提交

- 仓库：`Newchanlun/NewChanlun`
- 分支：`decl/fm-w3-rhythm`
- 基线提交：`5a6ab76810cb223acaecc37c12d44b7bb241a74c`
- 分支头提交：`077bc075046cd6fdb54267dd9ef9cded3b31e7ea`
- 定义原件：`pack/w3-stmts` 提交 `ba17b8449a677874ef511bc28338af17a7b13f02` 的 `pack/w3-stmts/draft/RhythmFused2.lean`
- `formal_math/Chan/Defs/Signal/Rhythm.lean` SHA-256：`375af84a0ecdcc0e62294e8e2f91cb08e6a7e39438ac1c1f01535bdd679d3c5c`（与封闸原件逐字节一致）

## 五个文件的增删行数

`git diff --numstat 5a6ab76810cb223acaecc37c12d44b7bb241a74c 077bc075046cd6fdb54267dd9ef9cded3b31e7ea`：

- `.github/devskim-reviewed-1488.json`：+1 / -1
- `formal_math/Chan/Defs/Signal/Rhythm.lean`：+86 / -0
- `formal_math/HISTORY.md`：+1 / -1
- `formal_math/formalization.yaml`：+2 / -1
- `formal_math/statement-lock.json`：+64 / -0

## 声明锁核对

- 核对命令：`python3 /Volumes/AgentStorage/fm/tmp/fm-pre-w3-rhythm-decl/verify_lock_diff.py /Volumes/AgentStorage/fm/work/w3-rhythm-decl 5a6ab76810cb223acaecc37c12d44b7bb241a74c`
- 结果：`base_keys=3564`、`head_keys=3628`、`removed=0`、`changed=0`、`added=64`、`format_ok=True`、`VERIFY_OK`
- 详见 `verify_lock_diff.log`

## 七个声明名 `#check` 结果

详见 `check_7_decls.log`，七个声明均通过 Lean 4.36.0 内核检查。

## 预检结果

- 命令：`orb python3 -I /Volumes/AgentStorage/fm/work/w3-rhythm-decl/formal_math/verification/precheck/precheck.py /Volumes/AgentStorage/fm/work/w3-rhythm-decl 5a6ab76810cb223acaecc37c12d44b7bb241a74c 077bc075046cd6fdb54267dd9ef9cded3b31e7ea decl/fm-w3-rhythm`
- 输出：`PRECHECK GREEN OK 077bc075046cd6fdb54267dd9ef9cded3b31e7ea role=decl`

## 七步闸门结果

- 初轮（草稿提交 `78e99bc35bbeccb37c0ab2d3553acfe7d4706e4d`，仅用于提取审计器所算 64 条新锁摘要与编译 `.olean`）：第 1 至 6 步全绿，第 7 步仅报 `Rhythm.lean` 的 64 条 `LOCK_UNLISTED`（无 `LOCK_CHANGED`、无 `LOCK_REMOVED`）。
- 终轮（分支头提交 `077bc075046cd6fdb54267dd9ef9cded3b31e7ea`，一次通过，无失败重跑）：
  - `FM STEP 1 precheck GREEN 0.5s role=decl`
  - `FM STEP 2 fetch GREEN 10.6s 受信 840 个文件，内容 128 个模块，配置取自基线，9 个依赖缓存 HEAD 匹配清单且工作树干净，核验 1519 棵 Git 树`
  - `FM STEP 3 auditor GREEN 4.8s binary=/tmp/w3-rhythm-decl-final/trusted/verification/auditor/.lake/build/bin/fm_audit sha256=f77bbec2275b612ee38f98d91f4c0e1a9cfc9f928c9cad94a716202badb11369`
  - `FM STEP 4 headers GREEN 0.1s 128 个文件头`
  - `FM STEP 5 shape GREEN 169.9s 128 个文件分 33 组库导入，5206 条命令，124 个派生目标类节点；传递闭包 3426 个模块（含工具链）；1762 个外部模块通过 Lake 只读缓存核验`
  - `FM STEP 6 build GREEN 94.5s 128 个模块都有产物，.lake 全部目录项合乎形状表`
  - `FM STEP 7 env GREEN 7.0s 128 个模块，3628 条锁行`
  - `FM RESULT GREEN 七步全绿`

## DevSkim 复跑结果

- 扫描镜像：`devskim-scanner:1.0.90`（`devskim` `1.0.90+fb2d676ce4`）
- 审定清单改动核对：`files_total=49`，`changed_paths=['formal_math/statement-lock.json']`，`old_lock_sha256=20b6a9b35e37a6682d9355c8f33116b5f5c092883f99bd533ebb784541ecff9b`，`new_lock_sha256=7e6ca09dcfe3bf4fa0dac83926b66b4f4cddcd28e782237681a22ea22461f9ca`，`old_results=3564`，`new_results=3628`，`DEVSKIM_ALLOWLIST_DIFF_OK`
- 复跑门禁结果：SARIF findings `3628`，Reviewed false-positive results `3628`，相对基线新增 `0`，退出码 `0`（PASS）。
