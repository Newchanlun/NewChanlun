独立验收：PASS+NOTES

- verifier：gemini-4-neon / high，Mac 独立进程，非作者，与增量作者不同家族
- head_sha：`1c3c711ff5284e4aac03405b0d32e914f3c51709`（开工与发评论前 PR 头均为此值）
- base_sha：`c5bd33b8445ed64567cadea0ccde83326f3b290a`
- base_branch：`main`
- patch_id：`3673763a8d7353a99873a292bfd654cdc59a2d34`（`git diff c5bd33b8445ed64567cadea0ccde83326f3b290a 1c3c711ff5284e4aac03405b0d32e914f3c51709 | git patch-id --stable` 自算，与作者侧一致）

本轮按用户 2026-12-09 选定的修订口径验收（检查定位为拦住工位常见失误写法、不防故意构建期代码，并在 README 写明残余风险）；因 `formal_lab/tools` 与第二轮完全一致且除 `formal_lab/README.md` 外无改动，继承第二轮验收（https://github.com/Newchanlun/NewChanlun/pull/2665#issuecomment-7522670475 ）第 1、2、3、5、6 项通过结论，并完成本轮全部五项实测。

1. 增量越界或代码被动过：通过。`git rev-parse d7fe78398e:formal_lab/tools` 与 `git rev-parse 1c3c711ff5:formal_lab/tools` 均为 `730fd7775ae4e5b92b81e8becf054983a92df45d`（退出 0）；`git diff --name-status d7fe78398e 1c3c711ff5 -- formal_lab formal_math` 仅输出 `M formal_lab/README.md`；`git log --first-parent d7fe78398e..1c3c711ff5` 确认本 PR 自身提交只有 `1a42c21410`（只改 `formal_lab/README.md`，+2 行），随后 `1c3c711ff5` 干净合并主干 `c5bd33b844`。
2. 自查：通过。`python3 -I formal_lab/tools/lab.py admit --check` 退出 0 输出 `LAB GREEN OK 142`，`formal_lab/ledger.jsonl` 的 SHA-256 前后均为 `05d63f0a9a061950df3f00493d52cd234c55a4fc7791b6ed26ec36075885eab6`；`python3 -I formal_lab/tools/lab.py selftest` 退出 0 输出 `LAB SELFTEST GREEN 45/45`（45 项全通过）。
3. 常见失误写法拦截：通过。在 `head_sha` 临时副本中向 `ChanLab/Proved/Seed/` 逐一写入全部 14 类写法（15 个独立用例）运行 `python3 -I formal_lab/tools/lab.py admit --check` 均退出 1 且全部报对应红码：`sorry`（`BUILD_WFAIL`）；自定义 `axiom` 并被定理使用（`ENV_AXIOM`、`ENV_AXIOM_DEP`）；`native_decide`（`TEXT_COMPILE_TIME_CODE`）；`decide +native`（`TEXT_COMPILE_TIME_CODE`）；`unsafe def`（`TEXT_COMPILE_TIME_CODE`）；`@[implemented_by …]`（`TEXT_COMPILE_TIME_CODE`）；`@[extern …]`（`TEXT_COMPILE_TIME_CODE`）；`initialize`（`TEXT_INITIALIZE`）；`@[init]`（`TEXT_COMPILE_TIME_CODE`）；模块头 `meta import`（`META_IMPORT`、`TEXT_COMPILE_TIME_CODE`）；`#eval`（`TEXT_EVAL`）；`run_cmd`（`TEXT_COMPILE_TIME_CODE`）；跨模块 `elab`（`META_IMPORT`、`TEXT_COMPILE_TIME_CODE`）与跨模块 `macro`（`TEXT_COMPILE_TIME_CODE`）；导入 `ChanLabTools`（`IMPORT_EDGE`）。
4. README 定位说明核实：通过。核对 `formal_lab/README.md:50`：明确将 `LAB GREEN` 定位为拦住常见失误而非对抗性保证；实测仅 `import Lean` 加 `by_elab do IO.FS.writeFile` 经 `lake env lean` 退出 0 并在编译期写出文件，与第二轮 `fm-pre-2634-verify-2665-r2` 字符串插值改写工作树外 `Audit.lean` 副本复现一致；核对 `formal_lab/tools/Audit.lean:386-387` 确为直接 `importModules` 不重核证明、`formal_lab/tools/lab.py:295-328` 确只比对工作树原文件 SHA-256；与同文件第 48 行禁用清单段及第 62 行「研究库的结论不构成主线依据」无矛盾。
5. 连累主线：通过。首尾两次 `cd formal_math && lake build --wfail` 均退出 0（3966 jobs），第二次仅 `Replayed Chan.Smoke`，0 个 `Chan` 模块重编，`formal_math/.lake/build/lib/lean` 2717 个产物修改时间前后 `diff` 退出 0 为空，`git status --porcelain formal_math` 为空。

## 观察

- **工位可能无意遗留的调试命令与外部求解器战术**：实测 `#check`、`#print`、`#reduce` 未被文本门拦下且不触发 `--wfail`，写入研究模块后 `admit --check` 仍退出 0 输出 `LAB GREEN OK 142`，其中 `#reduce` 会在编译期执行规约；若希望避免工位调试后遗留，可在后续把这三条加入文本门。另测 `import Std.Tactic.BVDecide` 配 `by bv_decide`，未在文本门禁用清单中，目标经预处理关闭时不触发公理红码，真正走外部 SAT 求解器时构建期会先调用求解器、随后被环境门以 `ENV_AXIOM` 与 `ENV_AXIOM_DEP`（`_native.bv_decide.ax_*`）拦下，不会放行不可信公理，但可按需在文本门提前拦截。`by admit`（`BUILD_WFAIL`）与 `decide (config := { native := true })`（`TEXT_COMPILE_TIME_CODE`）均已正常拦下。
- **`by_elab` 举例的细微精确度**：`formal_lab/README.md:48` 文字清单未点名 `by_elab`，第 50 行据此举 `by_elab` 为例；实测 `by_elab` 确能在 `lake env lean` 编译期读写文件，不过 `formal_lab/tools/lab.py:114` 已将其列入 `COMPILE_TIME_WORDS`，裸写会被当前文本门报 `TEXT_COMPILE_TIME_CODE`，放入字符串插值（`s!"..."` / `m!"..."`）才会绕过文本门。该说明与实测不矛盾，记此供读者参考。
- **自测样本补充建议**：`formal_lab/tools/selftest/axiom.lean.txt` 仅声明公理而无定理引用，`decide +native`、`run_cmd` 及跨模块 `macro` 尚无现成夹具；本轮已在临时副本中全部单独实测拦下，后续可按需补入 `selftest`。
- 本轮报告、脚本与日志归档于 `fm-pre-2634-verify-2665-r3`。
