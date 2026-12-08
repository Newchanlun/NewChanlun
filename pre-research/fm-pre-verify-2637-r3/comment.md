**PASS+NOTES。** 追平前后，本 PR 的 15 个文件逐项相同；新进主干的 27 个 Lean 模块没有引入跨组重名或交叉导入。新头的七步闸门全绿。保留第二轮关于正文时间口径的观察，没有新增阻断。

核验者：gpt-6.2-astra，xhigh，非作者独立核验。角色：`audit`。开工时远端 PR 头与下列新头一致。

| 绑定项 | 第二轮 | 本轮 |
|:--|:--|:--|
| verified_head 到 new_head（head_sha） | `05352f98e8ecba6f5c013ce3e626a69a597daea4` | `69eba28b275f6512b3423a0a5cc75033322d4752` |
| verified_base 到 new_base（base_sha） | `6ee0c9cdf6ba31283d94883f2830aa833cde8109` | `f8464b477934dfe3de2b5b5d4fd56793dfbf9d1d` |
| base_branch | `main` | `main` |
| 稳定 patch-id | `2bbc9afae24d17fbce41234fae58a4bacefef619` | `2bbc9afae24d17fbce41234fae58a4bacefef619`（本轮重算） |

### 1. 追平只带入主干差分

以下 `OB/OH` 指第二轮的基线与头，`NB/NH` 指本轮的基线与头。均在 Orb 独立稀疏克隆内核验。新头的两个父提交依次是 OH、NB。

| 命令或比较 | 退出码与输出 |
|:--|:--|
| `git merge-base --is-ancestor OB OH` | 0，无输出 |
| `git merge-base --is-ancestor OB NB` | 0，无输出 |
| `git merge-base --is-ancestor NB NH` | 0，无输出 |
| `git diff --raw -z --no-renames --no-abbrev`：OB 对 OH，NB 对 NH | 两次均为 0，各 15 条、2209 字节；`cmp` 为 0，无输出 |
| `git diff NB NH \| git patch-id --stable` | 两段均为 0，首列为 `2bbc9afae24d17fbce41234fae58a4bacefef619` |
| `git diff --no-renames --name-only -z`：NB 对 NH，OB 对 NB | 两次均为 0，分别得到 15、43 个路径；按完整路径求交得到空集 |
| 同样的 raw 命令：OH 对 NH，OB 对 NB | 两次均为 0，各 43 条、6239 字节；`cmp` 为 0，无输出 |

### 2. 新头七步全绿

通过新头的 `commits/{head}/check-runs` 分页接口读到 `formal-math-pr`：app.id 为 15368，head_sha 为 NH，状态为 `completed/success`。详情链接指向[运行 47997873694，作业 147245559174](https://github.com/Newchanlun/NewChanlun/actions/runs/47997873694/job/147245559174)。运行事件为 `pull_request_target`。下列各行取自该作业的 `gh run view --job 147245559174 --log` 输出。

```text
FM_CI PREFLIGHT_OK mode=pr base=f8464b477934dfe3de2b5b5d4fd56793dfbf9d1d head=69eba28b275f6512b3423a0a5cc75033322d4752
FM MODE baseline trusted=f8464b477934dfe3de2b5b5d4fd56793dfbf9d1d base=f8464b477934dfe3de2b5b5d4fd56793dfbf9d1d head=69eba28b275f6512b3423a0a5cc75033322d4752 受信代码取自基线
FM RUNNER blob=ced3df896f9f8d1eb2ba15fb7e6f5d3de9aab1c0 from=f8464b477934dfe3de2b5b5d4fd56793dfbf9d1d:formal_math/verification/runner/run.py
FM STEP 1 precheck GREEN 0.4s role=audit
FM STEP 2 fetch GREEN 1.8s 受信 840 个文件，内容 195 个模块，配置取自基线，9 个依赖缓存 HEAD 匹配清单且工作树干净，核验 1519 棵 Git 树
FM STEP 3 auditor GREEN 7.0s binary=/home/runner/work/_temp/fm-gate-t8zTha/run_workdir/trusted/verification/auditor/.lake/build/bin/fm_audit sha256=31cabd2b4d027225877da915ed56dcadc2028ef4f9e4b5c75245220589a026d8
FM STEP 4 headers GREEN 0.2s 195 个文件头
FM STEP 5 shape GREEN 291.3s 195 个文件分 44 组库导入，7635 条命令，134 个派生目标类节点；传递闭包 3428 个模块（含工具链）；1764 个外部模块通过 Lake 只读缓存核验
FM STEP 6 build GREEN 288.6s 195 个模块都有产物，.lake 全部目录项合乎形状表
FM STEP 7 env GREEN 9.3s 195 个模块，3664 条锁行
FM RESULT GREEN 七步全绿
FM_CI GREEN mode=pr base=f8464b477934dfe3de2b5b5d4fd56793dfbf9d1d head=69eba28b275f6512b3423a0a5cc75033322d4752
```

独立执行 `git rev-parse NB:formal_math/verification/runner/run.py` 得 `ced3df896f9f8d1eb2ba15fb7e6f5d3de9aab1c0`，与日志一致。按 Git 树计数，`formal_math/` 除 `verification/` 外的 Lean 模块在 OB、NB、NH 分别有 153、180、195 个。按合入提交核对：#2636 新增 19 个，#2635 新增 8 个，本 PR 新增 15 个，153 + 19 + 8 + 15 = 195；第 7 步实报 3664 条锁行。

### 3. 两组模块无命名或导入冲突

按两段 Git 差分列出路径，从 NH 取出 15 与 27 个模块，跳过注释，逐文件展开命名空间并记录显式公开声明全名，另提取 `import` 与 `public import` 的目标。本 PR 有 15 个命名空间、256 个显式公开声明、54 行导入；主干新进模块有 27 个命名空间、507 个显式公开声明、71 行导入。两组的命名空间交集与声明全名交集均为空。两边各自的结构体或归纳类型也处于不同命名空间。把各组导入目标与对方模块名求交，两个方向均为空。

### 4. 正文与继承范围

读取当前 PR 正文，按 `gh` 的 `.body` 输出（含末尾换行）计 13063 字节，SHA-256 为 `759802490f7eed07799dd823d12f1156113b1999daec66f217e530665e420269`，与第二轮评论所记相同。逐段对照此次主干增量：#2636 的 B-1 至 B-14、#2635 的基础定理和测试均未改变本 PR 所列见证范围。尤其 #2636 的 B-13 震荡见证检查的是信号归类，没有补上正文 B-37 所指的同级监控对象或实际终结次级震荡读取器。未发现因这次合入而失实的正文陈述。

继承[第一轮 BLOCK 记录](https://github.com/Newchanlun/NewChanlun/pull/2637#issuecomment-7505231173)中关于定理、证明、公理和见证范围的核验，并继承[第二轮 PASS+NOTES 记录](https://github.com/Newchanlun/NewChanlun/pull/2637#issuecomment-7506016276)对七处源码说明、正文返修和首轮阻断已消除的结论。第二轮绑定 OH 与 OB，完整提交号见首表。本轮没有重做内容核验。

**观察：** 正文保留了开 PR 时的待审说明、返修前的行数和第二轮的绑定记录，应按各段记载的时点阅读；当前核验绑定见首表。
