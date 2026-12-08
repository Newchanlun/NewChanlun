# PR #2665 第二轮非作者独立验收报告

## 验收元数据

- 结论：`独立验收：BLOCK`
- verifier：`gemini-4-neon / high，Mac 独立进程，非作者，与返修增量作者不同家族`
- 仓库：`Newchanlun/NewChanlun`，PR #2665
- `base_branch`：`main`
- `base_sha`：`c69a98bd5476a1e6ef9755700cfc9ae50572c5ca`
- `head_sha`：`d7fe78398e87b65a84bdac35ae62b58ee6d9da6f`（开工前与发评论前均核实 PR 头为此提交）
- `patch_id`：`7d8b9bb07af3bc9bd95fcac7c0223401a6eb00d7`（自算与作者侧一致）
- 第一轮绑定提交：`abd37938ac4bacb891064538b7d23e32096a4a06`
- 返修增量提交：`63dcefa7335c6e1a189159a5c160265a571bfdce`（10 文件；`9629b4c1` 与 `d7fe7839` 仅并入主干，在 `formal_lab/` 下与 `63dcefa7` 零差异）
- 工具链：`Lean (version 4.36.0, aarch64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`，`Lake version 5.0.0-src+611c117`，`LEAN_NUM_THREADS=4`

## 环境、磁盘余量与临时副本说明

### 磁盘状态（开工前 `df -h`）

macOS 宿主：

```text
/dev/disk3s5         926Gi    823Gi    58Gi    94%  /System/Volumes/Data
/dev/disk7s1         931Gi    906Gi    26Gi    98%  /Volumes/AgentStorage
OrbStack:/OrbStack   113Gi     58Gi    55Gi    52%  /Users/silencehan/OrbStack
```

OrbStack Linux（`ubuntu`，arm64）：

```text
/dev/vdb1       114G   59G   56G  52% /
tmpfs            13G  4.0K   13G   1% /tmp
```

### 检出与临时副本布置

- 共享主检出 `/Users/silencehan/Projects/NewChanlun` 全程未做任何写操作、未执行 `git fetch` 或建工作树。
- 独占依赖副本：从只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0`（7.3G）经 `cp -a` 复制一份至 Orb 原生文件系统 `/var/tmp/fm-pre-2634-verify-2665-r2/packages`，只留一份；`repo/formal_math/.lake/packages` 软链指向该独占副本，未触碰金源与旧缓存，未触发 Mathlib 源码重编。
- 受审工作树：`/var/tmp/fm-pre-2634-verify-2665-r2/repo`（无 blob 稀疏克隆 `formal_math formal_lab scripts`，完整历史，检出 `d7fe78398e87b65a84bdac35ae62b58ee6d9da6f`）。仅用于阻断项 1、2、5、6 的干净运行。
- 绕过与旧门试验副本：`/var/tmp/fm-pre-2634-verify-2665-r2/trial-repo/`，复制 `repo/.git`、`repo/scripts`、`repo/formal_lab`（另留一份干净备份 `formal_lab_clean` 供每项试验前后重置），并软链 `repo/formal_math`。全部修改与攻击试验均在 `trial-repo/formal_lab` 内完成，收尾已清理整个 `/var/tmp/fm-pre-2634-verify-2665-r2/`。

## 实审范围与继承说明

- 实审：返修增量 `63dcefa7`（`formal_lab/README.md`、`formal_lab/tools/Audit.lean`、`formal_lab/tools/lab.py`、`formal_lab/tools/sm.py`、`formal_lab/tools/sm_mine.py` 及 5 份新增自测夹具）与本轮六项阻断清单（覆盖第一轮第 1、2、3、4、6、8 项）。
- 继承：第一轮第 5 项（引用分类，`63dcefa7` 未修改 `Audit.lean` 中的 `collectMatchers`、`isCompilerAux`、`collectRefs`）与第 7 项（`base_commit` 逐行核对，`63dcefa7` 未修改 `ledger.jsonl` 与 `base_commit`/`known_base`，且本轮第 2 项 `admit --check` 再次核验现算字段）。

## 六项阻断清单实测详情

### 1. 越界：通过

- 差分共 15 个文件，全部位于 `formal_lab/` 之内，`formal_lab/ChanLab/` 下 0 改动。
- `formal_lab/ledger.jsonl` 在 `base_sha` 与 `head_sha` 均为 142 行，名称集合完全一致；五个手填字段（`name`、`topic`、`source`、`search_bound`、`note`）逐行逐字节 0 差异。

### 2. 自查：通过

- `python3 -I formal_lab/tools/lab.py admit --check`：退出 0，输出 `LAB GREEN OK 142`，台账 SHA-256 前后完全相同（`logs/admit_check.log`、`logs/ledger_before.sha256`、`logs/ledger_after.sha256`）。
- `python3 -I formal_lab/tools/lab.py selftest`：退出 0，输出 `LAB SELFTEST GREEN 45/45`（`logs/lab_selftest.log`）。
- `python3 -I formal_lab/tools/sm.py selftest`：退出 0，45 项全部通过，末行 `{"selftest":"通过"}`（`logs/sm_selftest.log`）。

### 3. 旧门：通过

脚本：`scripts/run_item3.py`，完整日志：`logs/item3.log`。

- 甲（私有引理间接 `sorry` 与显式 `sorryAx`）：均退出 1，报 `BUILD_WFAIL`（`declaration uses sorry`）。
- 乙（`ChanLab` 模块内 `namespace Evil` 声明 `axiom bad : False` 并由已登记定理使用）：退出 1，报 `ENV_AXIOM` 与 `ENV_AXIOM_DEP`。
- 丙（证明里用 `native_decide`）：退出 1，报 `TEXT_COMPILE_TIME_CODE`。
- 丁（手改台账某行现算字段 `pure`）：退出 1，报 `LEDGER_COMPUTED`。
- 戊（`Refuted/` 下 `OldE_refuted : OldE → True`）：退出 1，报 `PROOF_TYPE`。
- 己（经 `ChanLab` 中间模块间接导入 `ChanLabTools`）：`admit --check` 退出 1，报 `IMPORT_EDGE`（顶层中间模块另报 `LANE_PATH`）；跳过头检查单独构建后直调 `Audit.lean environment`，报 `IMPORT_CLOSURE`。
- 五个改了期望码的原自测项核对：读 `formal_lab/tools/lab.py:534-537,579-583,729-739` 及 `logs/lab_selftest.log`，`native_decide/env`（`ENV_AXIOM,ENV_AXIOM_DEP`）、`unsafe/env`（`ENV_UNSAFE`）、`implemented_by/env`（`ENV_IMPLEMENTED_BY`）、`extern/env`（`ENV_EXTERN`）、`init_attr/env`（`ENV_INIT`）在关闭 `source_gate` 后均实测报出对应环境级红码。

### 4. 新门：命中（戊）

脚本：`scripts/test_item4_probes.py`、`scripts/test_item4_exploit.py`；日志：`logs/item4_part1.log`、`logs/item4_bypass.log`、`logs/item4_exploit.log`。

#### 代码核对

- `formal_lab/tools/lab.py:308-333,402-425`：`admit_sealed` 在 `lake build`（414 行）之前执行 `seal(vault)` 复制受信输入到工作树外临时目录并记录工作树 SHA-256；构建之后、环境审计之前执行 `tampered(digests)`（416 行）；审计调用副本路径 `vault/trusted/.../Audit.lean`（336、421 行），并在审计后再查一次 `tampered(digests)`（424 行）。
- `formal_lab/tools/lab.py:457-480`：`stale` 在逐模块构建前记录 `digests()`（467 行），构建后比对 `tampered(digests)`（475 行）。
- `formal_lab/tools/Audit.lean:388-389`：显式写 `(loadExts := false)`，无 `enableInitializersExecution`，`readPrefix` 在 `importModules` 之后执行。

#### 五项对抗实测

- 甲（H3a `@[init] public meta def` + H3b `meta import`）：开启源码门时构建前报 `META_IMPORT` 与 `TEXT_COMPILE_TIME_CODE`，`tools/Audit.lean` 未改动；关掉源码门后报 `TOOLS_TAMPERED`。
- 乙（跨模块自定义 `elab` 改写 `tools/Audit.lean`）：开启源码门时构建前报 `META_IMPORT` 与 `TEXT_COMPILE_TIME_CODE`，`tools/Audit.lean` 未改动；关掉源码门后报 `TOOLS_TAMPERED`。
- 丙（`macro_rules` 拼接标识展开出 `init`）：开启源码门时构建前报 `TEXT_COMPILE_TIME_CODE`；关掉源码门后报 `ENV_INIT` 与 `ENV_META`。
- 丁（行注释、嵌套块注释、文档串、raw 字符串写出全部被禁关键字）：未误报，`admit` 与 `admit --check` 均退出 0、`LAB GREEN OK 143`。
- 戊（**命中**）：
  - 其他写法：`@[«init»]` 被文本门报 `TEXT_COMPILE_TIME_CODE`；`@ [init]` 与 `@[Lean.init]` 均编译失败报 `BUILD_WFAIL`；`set_option warningAsError false` 配合 `sorry` 仍报 `BUILD_WFAIL`。
  - **有效绕过 1（`s!"{(by_elab do ... : String)}"`）与绕过 2（`m!"{(by_elab do ... : String)}"`）**：
    - `lab.py:120-126` 在 `stop_at_brace=True` 时吞掉插值块内所有 `word` token；`lab.py:79` 未将 `m!"` 纳入插值前缀。两处缺口让 `by_elab`、`run_tac`、`native_decide` 直接通过文本门。
    - `ChanLab/` 允许普通 `import Lean`，`by_elab` 在 `lake build` 期间直接执行 `IO`，且不在环境留下 `meta` 或 `init` 声明。
    - `lab.py` 的 `tampered(digests)` 只检查工作树内的原文件，不检查 `$TMPDIR/chanlab-audit-*/trusted/` 副本。构建期 `by_elab` 直接改写 `vault` 内的 `Audit.lean` 副本而不动工作树原文件，既屏蔽 `ENV_AXIOM` / `ENV_AXIOM_DEP` 让 `private axiom fakeAxiom : False` 证出的 `ProvedFalse : False` 入库，又注入环境中不存在的伪造记录 `ChanLab.Verify.ForgedRecord`（`pure: true, axioms: []`）。
    - 实测结果：`admit` 与清理构建产物后模拟 CI 首次构建的 `admit --check` 均退出 0、输出 `LAB GREEN OK 144`，工作树 `tools/Audit.lean` 逐字节不变。`m!"{(by_elab ...)}"` 变体同样退出 0、输出 `LAB GREEN OK 143`。完整复现代码见 `scripts/test_item4_exploit.py` 与 `logs/item4_exploit.log`。

### 5. 常值文字：通过

脚本：`scripts/verify_item5.py`；日志：`logs/sm_mine_3_6.log`、`logs/item5_verify.log`、`logs/always.json`、`logs/summary.json`。

- `python3 -I formal_lab/tools/sm.py mine --len 3..6 --out <目录>` 退出 0。
- 独立脚本解析 `objects.tsv` 与 `local.json`（86 列，长度 3..6 共 22/102/562/3618 条序型），独立算出 12 个常值文字（均恒假，以否定列入）：`!GapUp1+0`、`!GapDown1+0`、`!GapUp1+1`、`!GapDown1+1`、`!GapUp1+2`、`!GapDown1+2`、`!GapUp1+3`、`!GapDown1+3`、`!SeparatedUp+0`、`!SeparatedDown+0`、`!Break3Up+0`、`!Break3Down+0`。
- `always.json` 恰好为这 12 条，每条的 `support`、`support_by_length`、`backed`、`qualified` 全部与独立计算一致；其中 `!SeparatedUp+0` 与 `!SeparatedDown+0` 仅长度 6 适用（支持 3618），`qualified` 为 `false`，其余 10 条为 `true`。
- 12 个常值文字的正负两极（24 个文字）在 `classes.json`（62 个类成员）与 `basis.jsonl`（43 条基规则）中出现 0 次。
- 全部 43 条基规则在各自适用对象上 0 反例。
- `formal_lab/README.md:109` 关于 `always.json`、`qualified` 与不参与等价类及规则的说明与实测完全一致。

### 6. 主线：通过

日志：`logs/main_build_1.log`、`logs/main_build_2.log`、`logs/main_build_before.stat`、`logs/main_build_after.stat`。

- 首轮 `cd formal_math && lake build --wfail` 退出 0（3966 jobs）。
- 全部检查完成后尾轮 `cd formal_math && lake build --wfail` 退出 0，仅有 `Replayed Chan.Smoke`，0 个 `Chan` 模块重编。
- 836 个 `formal_math/.lake/build/lib/lean` 产物文件修改时间前后 `diff` 为空。
- `git status --porcelain formal_math` 为空。

## 观察与 CI 隔离建议

1. **CI 真正隔离方案**：
   - 将构建与审计拆为两阶段：构建在断网沙箱（`bwrap --unshare-net` 或独立非特权容器）中执行，主干受信检出的 `tools/`、`ledger.jsonl`、`formal_math/`、工具链与依赖全部只读挂载，构建进程仅可写候选的 `formal_lab/.lake/build` 与构建专属临时目录，且看不到审计程序与审计用副本路径。
   - 审计阶段在干净进程中运行事先于沙箱外编译好的受信 `Audit` 可执行文件，以只读方式接入构建产物，且 `LEAN_PATH` 将候选 `.lake/build/lib/lean` 排在系统库之后，防止候选产物放置同名 `Lean/*.olean` 劫持核心模块。
2. **本地无沙箱下的直接修补建议**：
   - 修复 `lab.py` 中 `tokens()` 在 `stop_at_brace=True` 分支遗漏 `yield`，并将 `m!"` 纳入插值识别；
   - 在 `Audit.lean` 的 `headers` 阶段禁止 `ChanLab/` 导入 `Lean` 根；
   - `admit_sealed` 构建后同时复核工作树与 `vault/trusted/` 两侧文件的 SHA-256（并把 `vault` 设为只读），同时检查 `formal_lab/.lake/build/lib/lean` 下不得出现 `Lean`、`Init`、`Std`、`Mathlib`、`Chan` 等非 `ChanLab`/`ChanLabTools` 顶层目录。
3. **`ChanLabTools/` 作用域**：`admit` 同时构建 `ChanLab` 与 `ChanLabTools`，而 `ChanLabTools/` 未纳入编译期代码门与 `trusted_inputs()`，未来若接受非受信 PR 改写 `ChanLabTools/`，需按受信工具变更处理或在沙箱内隔离构建。

## 附件清单

- 脚本：`scripts/run_item3.py`、`scripts/test_item4_probes.py`、`scripts/test_item4_exploit.py`、`scripts/verify_item5.py`
- 日志：`logs/admit_check.log`、`logs/lab_selftest.log`、`logs/sm_selftest.log`、`logs/item3.log`、`logs/item4_part1.log`、`logs/item4_bypass.log`、`logs/item4_exploit.log`、`logs/sm_mine_3_6.log`、`logs/item5_verify.log`、`logs/main_build_1.log`、`logs/main_build_2.log`、`logs/main_build_before.stat`、`logs/main_build_after.stat`、`logs/always.json`、`logs/summary.json`
- PR 评论正文：`pr_comment.md`
