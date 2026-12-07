Refs #2596（map #2293 的 W3，第三组的后续节点）。本 PR 不关票。

## 内容

`git diff --numstat dd7932dbf7db4ed7eda2ef49ecd91b632c0df1c7 4e848488cffcc345963be9565e85a2dec3378778` 是五个文件：

| 文件 | 增 | 删 |
|---|---:|---:|
| `formal_math/Chan/Defs/Signal/RhythmTimeline.lean`（新增） | 81 | 0 |
| `formal_math/statement-lock.json` | 36 | 0 |
| `.github/devskim-reviewed-1488.json` | 1 | 1 |
| `formal_math/HISTORY.md` | 2 | 2 |
| `formal_math/formalization.yaml` | 3 | 2 |

- `RhythmTimeline.lean` 新增六个公开声明：`Chan.Defs.Signal.RhythmPolicy`（归纳类型，两个构造子 `latestPoint` 与 `active`）、`Chan.Defs.Signal.RhythmPolicy.latestActive`、`Chan.Defs.Signal.Decomposition.reorigin?`、`Chan.Defs.Signal.firstPointAt`、`Chan.Defs.Signal.rhythmAnchor?`、`Chan.Defs.Signal.rhythmTimeline?`。它只导入 `Chan.Defs.Signal.Rhythm`。本 PR 不修改主干已有文件里的声明。
- 声明锁由 3628 条变为 3664 条：旧条目删除 0 条、改值 0 条，新增 36 条（上面六个声明、两个构造子与自动生成的伴生声明）。
- `.github/devskim-reviewed-1488.json`：50 个文件条目里只有 `formal_math/statement-lock.json` 一项变了，其余顶层字段与条目不变；文件仍是单行紧凑 JSON 加一个换行。
- 台账动两个条目：
  - B-27：`HISTORY.md` 的 B-27 一行与 `formalization.yaml` 里 B-27 的 `history_revision` 各插入一段，登记上面六个声明；`target_modules` 加一项 `"Chan.Defs.Signal.RhythmTimeline"`。
  - B-7：`HISTORY.md` 的 B-7 一行行首括号加 `#2596`，行尾接一段；`formalization.yaml` 里 B-7 的 `history_revision` 末尾接同一段。这一段登记 PR #2617 已入库的笔状态结果，引到的 18 个声明都已在主干。

## 定义文件做什么

主干 `Chan.Defs.Signal.rhythmAt?` 只读以分解的预设观察起点开启的那一次构造。新文件沿切点把观察起点换到某个第一类买卖点上再读 `rhythmAt?`，得到整段走势上的阶段，并带一个显式的策略参数：

- `latestPoint`：取不晚于观察切点的第一类买卖点里最晚的一个。
- `active choose`：观察切点自己是第一类买卖点时取它；否则有仍在进行的切点时，把观察起点归零后的分解、力度判定与观察切点交给调用方传入的 `choose`，它给出的切点不晚于观察切点且仍在进行就取它，其余情形取仍在进行的切点里最晚的一个；没有仍在进行的切点时取最晚的第一类买卖点。
- `RhythmPolicy.latestActive` 是 `choose` 恒无值的活动策略。

## 定义文件的来历

`RhythmTimeline.lean` 的字节与过了独审封闸的 `RhythmTimelineFrozen.lean` 相同，SHA-256 `90782c8fba040786d199a1fd5535a2885d735deadd301d1a008d7acedbbd2cf9`（孤立分支 `pack/w3-stmts` 提交 `39632e5bae5ee962d951d7dff5b8f42ff52f5b77` 的 `pack/w3-stmts/RhythmTimelineFrozen.lean`）。这个定义走了三轮盲写，都记在 #2596：

- 第一轮（引文包 `pack/w3-sm2`，不带策略参数）：两份盲写稿四个定义逐点等价；独审封闸 `PASS+NOTES`，但判定不带策略参数不满足「幸存不唯一就留参数并给一致域定理」。记录：https://github.com/Newchanlun/NewChanlun/issues/2596#issuecomment-7495748100 。
- 第二轮（引文包 `pack/w3-sm3`，两个构造子 `latestPoint`、`latestActive`）：五个声明逐点等价，封闸 `PASS+NOTES`，但判定封闭成两个构造子仍不满足（另有两个幸存候选选不出来）。记录：https://github.com/Newchanlun/NewChanlun/issues/2596#issuecomment-7496505294 。
- 第三轮（引文包 `pack/w3-sm4`，活动策略带调用方传入的选择函数，即本 PR 的定义）：六个声明逐点等价，独审判定口径满足；封闸第一轮 `BLOCK`（`RhythmPolicy` 文档串一句，另有一条是主控写的验收清单量词过宽），照替换句订正后第二轮 `PASS+NOTES`，绑定上面的 SHA-256。记录：https://github.com/Newchanlun/NewChanlun/issues/2596#issuecomment-7497364732 与 https://github.com/Newchanlun/NewChanlun/issues/2596#issuecomment-7497526433 。
- 三轮的甲方都是主控（Claude Fable 5.2），乙方都是 Mac 上的工位（请求的模型是 `gemini-4-neon`，提供方回报实际运行的是 `gemini-4-neon-high`），对撞与封闸都是 `gpt-6.2-astra`（`xhigh`）。第三轮取的是甲方稿。
- 已在 #2296 留预告：https://github.com/Newchanlun/NewChanlun/issues/2296#issuecomment-7497536511 。

## 提交

- `4e848488cffcc345963be9565e85a2dec3378778`：入锁工位的提交（请求的模型是 `gemini-4-neon`，提供方回报实际运行的是 `gemini-4-neon-high`），基线 `dd7932dbf7db4ed7eda2ef49ecd91b632c0df1c7`。声明锁的新条目由七步闸门第 7 步算出；台账 B-27 与 B-7 新加的文字由主控给出，入锁工位照抄。

## 主控在 SafeCode 本机核对过的事项

都在提交 `4e848488cffcc345963be9565e85a2dec3378778` 上，用 `git show` 取文件核对：

- `formal_math/Chan/Defs/Signal/RhythmTimeline.lean` 的 SHA-256 是 `90782c8fba040786d199a1fd5535a2885d735deadd301d1a008d7acedbbd2cf9`。
- `formal_math/statement-lock.json` 相对基线：键 3628 个变 3664 个，删除 0，改值 0，新增 36。
- `.github/devskim-reviewed-1488.json` 相对基线：`files` 之外的顶层字段相同；50 个文件条目里只有 `formal_math/statement-lock.json` 一项不同；文件只有一个换行且在末尾。
- 定义文件的字节此前在本机断网、只读包缓存下放进主干 `dd7932dbf7db4ed7eda2ef49ecd91b632c0df1c7` 的 `formal_math` 源码 `lake build --wfail Chan.Defs.Signal.RhythmTimeline` 退出 0。

主控没有在本机跑七步闸门与 DevSkim 扫描门。

## 入锁工位回报、主控没有复核的事项

- 预检输出 `PRECHECK GREEN OK 4e848488cffcc345963be9565e85a2dec3378778 role=decl`。
- 从独立受信基线检出启动 `run.py`，在分支头上七步各自 `GREEN`，第 7 步为 `151 个模块，3664 条锁行`。
- DevSkim 扫描门复跑：`SARIF findings: 3664`，`Reviewed false-positive results: 3664`，相对基线新增 0。
- 台账两段文字里出现的 25 个声明名（B-27 一段 7 个，B-7 一段 18 个）逐个 `#check` 通过。
- 没有给 B-7、B-27 的 `citations` 加条目：入锁工位查了预检、闸门与 CI 的脚本，它们不校验 `history_revision` 里出现的课行号是否登记在 `citations` 里。
- 任务目录镜像提交 `f017992f7101afec8612f1a09da135d868b5b526`（分支 `wip/fm-pre-research-mirror`）。

## 后续

这组声明上的 43 条定理与判例文件在分支 `proof/fm-w3-rhythm-timeline`（头 `64cfbd838e656b3df01886c9613bad6c35794cb5`），证明移植自独审工位的草稿。本 PR 合入后追平再开 PR。

🤖 Generated with [Claude Code](https://claude.com/claude-code)

