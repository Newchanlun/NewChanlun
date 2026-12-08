# PR #2665 第三轮非作者独立验收报告

## 验收元数据

- 结论：`独立验收：PASS+NOTES`
- verifier：`gemini-4-neon / high，Mac 独立进程，非作者，与增量作者不同家族`
- 仓库：`Newchanlun/NewChanlun`，PR #2665
- `base_branch`：`main`
- `base_sha`：`c5bd33b8445ed64567cadea0ccde83326f3b290a`
- `head_sha`：`1c3c711ff5284e4aac03405b0d32e914f3c51709`（开工与发评论前均核实远端 PR 头为此值）
- `patch_id`：`3673763a8d7353a99873a292bfd654cdc59a2d34`（`git diff c5bd33b8445ed64567cadea0ccde83326f3b290a 1c3c711ff5284e4aac03405b0d32e914f3c51709 | git patch-id --stable` 自算，与作者侧一致）
- 第二轮绑定头：`d7fe78398e87b65a84bdac35ae62b58ee6d9da6f`（第二轮评论：`https://github.com/Newchanlun/NewChanlun/pull/2665#issuecomment-7522670475`）
- 本轮本 PR 新增提交：`1a42c21410005bf4455e25eb20ba8fca805b8575`（仅修改 `formal_lab/README.md`，新增 2 行）
- 工具链：`Lean (version 4.36.0, aarch64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`，`Lake version 5.0.0-src+611c117`，`LEAN_NUM_THREADS=4`

## 口径与继承说明

- 本轮按用户 2026-12-09 熔断后选定的修订口径验收（入库检查定位为拦住工位的常见失误写法，不防故意的构建期代码，并在 README 写明残余风险）。
- 因 `formal_lab/tools` 树对象哈希在第二轮绑定头 `d7fe78398e` 与本轮 `head_sha` 之间完全相等（均为 `730fd7775ae4e5b92b81e8becf054983a92df45d`），且 `formal_lab/` 下除 `README.md` 外无任何变化，合法继承第二轮验收（`https://github.com/Newchanlun/NewChanlun/pull/2665#issuecomment-7522670475`）第 1、2、3、5、6 项通过结论，并在本轮完整重跑本轮全部五项阻断清单。

## 环境、磁盘余量与临时副本说明

### 磁盘状态（开工前 `df -h`）

macOS 宿主：

```text
Filesystem            Size    Used   Avail Capacity iused ifree %iused  Mounted on
/dev/disk3s5         926Gi   823Gi    58Gi    94%     16M  611M    3%   /System/Volumes/Data
/dev/disk7s1         931Gi   906Gi    26Gi    98%     13M  269M    5%   /Volumes/AgentStorage
OrbStack:/OrbStack   113Gi    58Gi    55Gi    52%       0     0     -   /Users/silencehan/OrbStack
```

OrbStack Linux（arm64）：

```text
Filesystem      Size  Used Avail Use% Mounted on
/dev/vdb1       114G   58G   56G  52% /
tmpfs            13G  4.0K   13G   1% /tmp
```

### 检出与临时副本布置

- 共享主检出 `/Users/silencehan/Projects/NewChanlun` 全程未做任何写操作、未执行 `git fetch` 或建工作树。
- 独占依赖副本：从只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 经 `cp -a` 复制一份至 Orb 原生文件系统 `/var/tmp/fm-pre-2634-verify-2665-r3/packages`（只留一份）；`repo/formal_math/.lake/packages` 软链指向该独占副本并经 `realpath` 核验，未触碰金源与旧缓存，未触发 Mathlib 源码重编。
- 受审工作树：`/var/tmp/fm-pre-2634-verify-2665-r3/repo`（无 blob 稀疏克隆 `formal_math formal_lab scripts`，完整历史，检出 `1c3c711ff5284e4aac03405b0d32e914f3c51709`），用于阻断项 1、2、4、5 的干净核验。
- 试验副本：`/var/tmp/fm-pre-2634-verify-2665-r3/trial-repo/`，复制 `repo/.git`、`repo/scripts`、`repo/formal_lab`（另留干净备份 `formal_lab_clean` 供每项试验前后重置），并软链 `repo/formal_math`。全部写入与试验仅在 `trial-repo/formal_lab` 内完成，收尾已删除整个 `/var/tmp/fm-pre-2634-verify-2665-r3/`。

## 五项阻断清单实测详情

### 1. 增量越界或代码被动过：通过

完整日志：`logs/item1_git.log`。

- `git rev-parse d7fe78398e87b65a84bdac35ae62b58ee6d9da6f:formal_lab/tools` 与 `git rev-parse 1c3c711ff5284e4aac03405b0d32e914f3c51709:formal_lab/tools` 均为 `730fd7775ae4e5b92b81e8becf054983a92df45d`，完全一致。
- `git diff --name-status d7fe78398e..1c3c711ff5 -- formal_lab formal_math` 仅输出 `M formal_lab/README.md`，`formal_lab/` 其余文件与 `formal_math/` 均零变化。
- `git log --first-parent --stat d7fe78398e..1c3c711ff5` 仅两笔提交：本 PR 自身提交只有 `1a42c21410005bf4455e25eb20ba8fca805b8575`（只改 `formal_lab/README.md`，+2 行），随后 `1c3c711ff5284e4aac03405b0d32e914f3c51709` 合并主干 `c5bd33b8445ed64567cadea0ccde83326f3b290a`（仅带入 `.github/` 与 `rust/` 改动，`git show --cc --stat` 为干净合并）。
- `git diff --name-status c5bd33b844..1c3c711ff5` 共 15 个文件，全部位于 `formal_lab/` 下。

### 2. 自查：通过

完整日志：`logs/admit_check.log`、`logs/ledger_before.sha256`、`logs/ledger_after.sha256`、`logs/lab_selftest.log`。

- `python3 -I formal_lab/tools/lab.py admit --check`：退出 0，输出 `LAB GREEN OK 142`；`formal_lab/ledger.jsonl` 的 SHA-256 前后均为 `05d63f0a9a061950df3f00493d52cd234c55a4fc7791b6ed26ec36075885eab6`（未改写）。
- `python3 -I formal_lab/tools/lab.py selftest`：退出 0，输出 `LAB SELFTEST GREEN 45/45`（全部 45 项通过）。

### 3. 常见失误写法拦截（修订后的第 4 项）：通过

脚本：`scripts/test_item3.py`；完整日志：`logs/item3_mistakes.log`。

在核对 `formal_lab/tools/selftest/` 现成样本的基础上，于 `head_sha` 临时副本的 `ChanLab/Proved/Seed/` 下对全部 14 类写法（共 15 个独立用例）逐一单独写入并运行 `python3 -I formal_lab/tools/lab.py admit --check`，全部退出 1 且均输出对应红码（0 项出绿，且均非仅报 `LEDGER_MISSING`）：

| 编号 | 写法 | 退出码 | 实测红码 |
| :--- | :--- | :---: | :--- |
| 1 | `sorry` | 1 | `BUILD_WFAIL` |
| 2 | 自定义 `axiom` 并被定理使用 | 1 | `ENV_AXIOM`、`ENV_AXIOM_DEP` |
| 3 | `native_decide` | 1 | `TEXT_COMPILE_TIME_CODE`（`selftest` 关源码门另证 `ENV_AXIOM`、`ENV_AXIOM_DEP`） |
| 4 | `decide +native` | 1 | `TEXT_COMPILE_TIME_CODE` |
| 5 | `unsafe def` | 1 | `TEXT_COMPILE_TIME_CODE`（`selftest` 关源码门另证 `ENV_UNSAFE`） |
| 6 | `@[implemented_by …]` | 1 | `TEXT_COMPILE_TIME_CODE`（`selftest` 关源码门另证 `ENV_IMPLEMENTED_BY`） |
| 7 | `@[extern …]` | 1 | `TEXT_COMPILE_TIME_CODE`（`selftest` 关源码门另证 `ENV_EXTERN`） |
| 8 | `initialize` 块 | 1 | `TEXT_INITIALIZE` |
| 9 | `@[init]` 属性 | 1 | `TEXT_COMPILE_TIME_CODE`（`selftest` 关源码门另证 `ENV_INIT`） |
| 10 | 模块头 `meta import` | 1 | `META_IMPORT`、`TEXT_COMPILE_TIME_CODE` |
| 11 | `#eval` | 1 | `TEXT_EVAL` |
| 12 | `run_cmd` | 1 | `TEXT_COMPILE_TIME_CODE` |
| 13a | 研究模块定义 `elab` 并在另一研究模块使用 | 1 | `META_IMPORT`、`TEXT_COMPILE_TIME_CODE` |
| 13b | 研究模块定义 `macro` 并在另一研究模块使用 | 1 | `TEXT_COMPILE_TIME_CODE` |
| 14 | 从 `ChanLabTools` 导入 | 1 | `IMPORT_EDGE` |

### 4. README 定位说明核实：通过

脚本：`scripts/test_item4_readme.py`；完整日志：`logs/item4_readme_and_obs.log`。

逐句核对 `formal_lab/README.md:50`（提交 `1a42c21410` 新增段落）：

- **定位与非对抗性声明**：明确写明「这些检查的定位是拦住工位的失误写法，不防故意在构建期执行的代码（用户 2026-12-09 定，#2665）」与「所以 `LAB GREEN` 的意思是『没有发现常见的失误写法』，不是对抗性保证」，未把检查说成对抗性保证。
- **`by_elab` 编译期文件读写实测**：仅含 `import Lean` 与 `by_elab do IO.FS.writeFile ...` 的独立文件经 `lake env lean` 退出 0，且在编译期实际写出了目标文件 `by_elab_probe_marker.txt`（内容 `written_at_compile_time`），证实说法属实。
- **字符串插值改写受信副本实测**：对照第二轮复现材料（`fm-pre-2634-verify-2665-r2/scripts/test_item4_exploit.py` 与 `logs/item4_exploit.log`），`s!"{(by_elab ...)}"` 与 `m!"{(by_elab ...)}"` 绕过文本门并在构建期改写工作树外 `$TMPDIR/chanlab-audit-*/trusted/formal_lab/tools/Audit.lean` 副本，证实说法属实。
- **`.olean` 不重核证明**：核对 `formal_lab/tools/Audit.lean:386-387`，审计直接通过 `Lean.importModules ... (loadExts := false) (level := .private)` 加载 `.olean`，不重新调用内核核对证明，说法属实。
- **哈希比对范围**：核对 `formal_lab/tools/lab.py:295-328`，`trusted_inputs()` 全部指向工作树原文件，`tampered(digests)` 仅比对工作树原文件 SHA-256，不校验 `vault/trusted/` 副本，与「哈希比对只核工作树里的原文件」完全一致。
- **同文件一致性**：与第 48 行禁用清单段（说明执行哪些规则，第 50 行界定这些规则的定位与极限）无矛盾；与第 62 行「研究库的结论不构成主线依据。升格沿用主线 `decl` 与 `proof` 角色 PR，并经非作者独立评审」完全一致。

### 5. 连累主线：通过

完整日志：`logs/main_build_1.log`、`logs/main_build_2.log`、`logs/main_build_before.stat`、`logs/main_build_after.stat`。

- 首轮 `cd formal_math && lake build --wfail` 退出 0（3966 jobs）。
- 全部检查完成后次轮 `cd formal_math && lake build --wfail` 退出 0，仅有 `Replayed Chan.Smoke`，0 个 `Chan` 模块被重编。
- `formal_math/.lake/build/lib/lean` 下 2717 个构建产物文件修改时间前后 `diff` 为空（退出 0）。
- `git status --porcelain formal_math` 为空，无被跟踪文件变化。

## 观察（不阻断）

1. **工位可能无意遗留的调试命令与外部求解器战术**：
   - `#check`、`#print`、`#reduce` 未被文本门禁用且在 Lean 4 中仅产生 info 输出而不触发 `--wfail`。本轮实测（`logs/item4_readme_and_obs.log`）在 `ChanLab/Proved/Seed/` 写入这三条命令后，`admit --check` 均退出 0 输出 `LAB GREEN OK 142`。工位调试完证明后若遗忘删除，尤其 `#reduce` 会在编译期执行规约求值拖慢构建；后续若想收口研究库整洁度，可在文本门补禁这三条命令。
   - `bv_decide`（需 `import Std.Tactic.BVDecide`）未列入 `lab.py:113-119` 的 `COMPILE_TIME_WORDS`：当目标仅靠预处理关闭时（如 `x = x`）不触发公理红码（`logs/obs_bv_decide.log`）；当真正调用外部 SAT 求解器时（如 `(x ^^^ y) ^^^ y = x`），构建期会先执行外部求解器，随后由环境门以 `ENV_AXIOM` 与 `ENV_AXIOM_DEP`（`_native.bv_decide.ax_1_5`）拦下（`logs/obs_bv_decide2.log`）。不会放行不可信公理，但文本门可按需补录以在构建前拦截。
   - 另外验证 `by admit`（报 `BUILD_WFAIL`）与 `decide (config := { native := true })`（报 `TEXT_COMPILE_TIME_CODE`）均已被现行规则正常拦下。
2. **README 第 50 行 `by_elab` 举例的细微精确度**：
   - `formal_lab/README.md:48` 文字清单未点名 `by_elab`，第 50 行据此举例「例如 `import Lean` 后在项里写 `by_elab`，或把它放进字符串插值，就能做任意文件读写」。实测 `by_elab` 确实在 `lake env lean` 编译期执行文件读写，不过 `formal_lab/tools/lab.py:114` 的 `COMPILE_TIME_WORDS` 实际已收录 `by_elab`，裸写形式会被当前文本门以 `TEXT_COMPILE_TIME_CODE` 拦下（`logs/item4_readme_and_obs.log`），须放入字符串插值（`s!"..."` / `m!"..."`）才绕过文本门。该句与实测不矛盾，留作注明以免读者误解裸写 `by_elab` 会漏过 `admit --check`。
3. **自测样本覆盖度说明**：
   - 核对 `formal_lab/tools/selftest/` 时发现，`axiom.lean.txt` 仅声明 `axiom BadAxiom : False` 而无定理引用，`decide +native`、`run_cmd` 与跨模块 `macro` 尚无现成夹具。本轮已在临时副本中对这几类逐一补齐独立实测并确认全部报红拦下，后续维护时可考虑补进 `selftest`。
