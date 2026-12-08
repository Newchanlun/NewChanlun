**结论：PASS。** 第一轮的两个阻断项都已按替换句逐字修复。新头的托管七步全绿，DevSkim 相对基线新增 0；封闭清单无剩余阻断项。

核验者：非作者独立核验，`gpt-6.2-astra`，`xhigh`。本记录是第二轮的普通 PR 评论。

| 绑定项 | 实测值 |
|:---|:---|
| head_sha | `bfa12e3552f26941a7edb8b4edc5ffc0a3a0ac27` |
| base_sha | `dd7932dbf7db4ed7eda2ef49ecd91b632c0df1c7` |
| base_branch | `main` |
| 独立克隆重算的 `git patch-id --stable` | `55e80cc74ee21d2eb74adeff8a031ef6431d3086` |

### 1. 返修只有台账两处替换

新头的唯一父提交是首轮头 `4e848488cffcc345963be9565e85a2dec3378778`，其父提交就是绑定基线。父子差分只有 `formal_math/HISTORY.md` 与 `formal_math/formalization.yaml`，各 1 增 1 删。对首轮两个文件分别只执行一次下列第 6 项的原句替换，所得字节与新头整份文件相同。新头 YAML 可完整解析；B-7、B-27 的 `history_revision` 分别等于 HISTORY 对应条目去掉反引号后的正文。

定义文件、声明锁、DevSkim 清单在两头的 blob 分别同为 `7e12a9ef4516a9c26f74222850615d75f8813722`、`c8590e65bdf82c7dc735a3b60d389c1e6d612489`、`b07dcd8bd59cf413a772ddd677c08279eb8a1051`。因此沿用首轮核验：定义文件 SHA-256 为 `90782c8fba040786d199a1fd5535a2885d735deadd301d1a008d7acedbbd2cf9`；声明锁保留 3628 个旧键及原值，新增 36 键均在五个允许前缀的精确名称或点号子名内，格式未变；扫描清单 50 个文件条目中仅声明锁条目变化，与锁文件摘要相符。两条台账引用的 25 个全名未变，沿用首轮实际运行的 `#check`。

### 2. B-7 现在区分了六种连接与四种保持

[第 91 课第 34 行](https://github.com/Newchanlun/NewChanlun/blob/dd7932dbf7db4ed7eda2ef49ecd91b632c0df1c7/docs/chanlun/text/blog/091-第91课.md#L34)列六种改变状态的连接。[基线定义与定理](https://github.com/Newchanlun/NewChanlun/blob/dd7932dbf7db4ed7eda2ef49ecd91b632c0df1c7/formal_math/Chan/Proofs/PenStateMachine.lean#L299-L303)另允许四种状态保持。`transition_allowed091` 需要追加后的整列无包含、前后各有状态、`oneEvent091 = true`；[transition_realized](https://github.com/Newchanlun/NewChanlun/blob/dd7932dbf7db4ed7eda2ef49ecd91b632c0df1c7/formal_math/Chan/Proofs/PenStateMachine.lean#L440-L443)给十种允许结果各一个无包含、老笔、自然数价格的追加实例，没有要求实例满足 `oneEvent091`。新句把两个定理的前提分开了。

[三条见证](https://github.com/Newchanlun/NewChanlun/blob/dd7932dbf7db4ed7eda2ef49ecd91b632c0df1c7/formal_math/ChanTest/PenStateMachineWitnesses.lean#L17-L40)分别是：`[2,1,2]` 加 `0` 从上延伸变下延伸；`[0,1,0]` 加 `2` 从下延伸变上延伸；`[1,0,1,2,3,4]` 加 `3` 未跌破旧底，仍从上延伸变下延伸。三条都用追加一根的 `jump`；新句与签名相符。

### 3. 托管七步与扫描门

[运行 47935864731，作业 147036184231](https://github.com/Newchanlun/NewChanlun/actions/runs/47935864731/job/147036184231)，事件 `pull_request_target`。下列结果行取自该作业的 `gh run view --job 147036184231 --log`。我在独立克隆对基线的 `formal_math/verification/runner/run.py` 执行 `git rev-parse`，对象号与日志中的 `FM RUNNER blob` 相同。

```text
FM_CI PREFLIGHT_OK mode=pr base=dd7932dbf7db4ed7eda2ef49ecd91b632c0df1c7 head=bfa12e3552f26941a7edb8b4edc5ffc0a3a0ac27
FM MODE baseline trusted=dd7932dbf7db4ed7eda2ef49ecd91b632c0df1c7 base=dd7932dbf7db4ed7eda2ef49ecd91b632c0df1c7 head=bfa12e3552f26941a7edb8b4edc5ffc0a3a0ac27 受信代码取自基线
FM RUNNER blob=ced3df896f9f8d1eb2ba15fb7e6f5d3de9aab1c0 from=dd7932dbf7db4ed7eda2ef49ecd91b632c0df1c7:formal_math/verification/runner/run.py
FM STEP 1 precheck GREEN 0.4s role=decl
FM STEP 2 fetch GREEN 1.7s 受信 840 个文件，内容 151 个模块，配置取自基线，9 个依赖缓存 HEAD 匹配清单且工作树干净，核验 1519 棵 Git 树
FM STEP 3 auditor GREEN 7.2s binary=/home/runner/work/_temp/fm-gate-rbIfMl/run_workdir/trusted/verification/auditor/.lake/build/bin/fm_audit sha256=31cabd2b4d027225877da915ed56dcadc2028ef4f9e4b5c75245220589a026d8
FM STEP 4 headers GREEN 0.1s 151 个文件头
FM STEP 5 shape GREEN 251.2s 151 个文件分 38 组库导入，6320 条命令，134 个派生目标类节点；传递闭包 3428 个模块（含工具链）；1764 个外部模块通过 Lake 只读缓存核验
FM STEP 6 build GREEN 262.5s 151 个模块都有产物，.lake 全部目录项合乎形状表
FM STEP 7 env GREEN 9.0s 151 个模块，3664 条锁行
FM RESULT GREEN 七步全绿
FM_CI GREEN mode=pr base=dd7932dbf7db4ed7eda2ef49ecd91b632c0df1c7 head=bfa12e3552f26941a7edb8b4edc5ffc0a3a0ac27
```

我另读了三个 check-run 的 API 记录：`formal-math-pr`（`147036184231`）、[DevSkim `147036382937`](https://github.com/Newchanlun/NewChanlun/actions/runs/47935870007/job/147036382937)、[ci-ok `147036470299`](https://github.com/Newchanlun/NewChanlun/actions/runs/47935870437/job/147036470299) 的 `app.id` 均为 `15368`，`head_sha` 均为上述新头，状态均为 `completed/success`。托管 DevSkim 日志明确报告无超出基线的发现。其全仓 SARIF 结果为 33092，其中已审定误报 3800；正文的 3664 与 3664 是首轮入锁工位对五个变更文件的扫描，两者的范围不同。

### 4. 当前 PR 正文

按 `gh pr view 2620 --repo Newchanlun/NewChanlun --json body -q .body` 取值，首轮 6912 字节，SHA-256 `82b57db2ddf7413c52c3765d25ab6af08f5cbe12977cf00a1da19dee014d1eee`；本轮 8547 字节，SHA-256 `0462af26a34ac9da918a252deab3f63e030f34cb41dd4615fbeebccb308ac8d8`。两版差分有五处：

1. 「内容」命令已换为绑定基线与新头。表中定义文件 81 增 0 删、锁 36 增 0 删、扫描清单 1 增 1 删、HISTORY 2 增 2 删、YAML 3 增 2 删，与实跑的五行逐一相等。定义文件是唯一新增路径，未改动已有定义文件。
2. 「定义文件做什么」的引导句与首轮第 7 项替换句逐字相同。[选点与阶段定义](https://github.com/Newchanlun/NewChanlun/blob/bfa12e3552f26941a7edb8b4edc5ffc0a3a0ac27/formal_math/Chan/Defs/Signal/RhythmTimeline.lean#L50-L79)先排除越界；界内若还没有一类点，最近点为空，[活动构造也不能成立](https://github.com/Newchanlun/NewChanlun/blob/dd7932dbf7db4ed7eda2ef49ecd91b632c0df1c7/formal_math/Chan/Defs/Signal/Rhythm.lean#L28-L32)，两种策略都没有起点，阶段随之为空。
3. 「提交」新增的返修号、父提交、首轮结论与镜像路径、两处台账的原句与替换范围、父子 numstat 和稳定 patch-id 全部相符。独立克隆复跑预检原样输出 `PRECHECK GREEN OK bfa12e3552f26941a7edb8b4edc5ffc0a3a0ac27 role=decl`。本次发评前，PR 普通评论列表为空。
4. 「主控在 SafeCode 本机核对过的事项」仍标为首轮头取证，四项涉及的三个文件在新头均复用了同一 blob。
5. 「入锁工位回报」现标明首轮头。核对[入锁工位报告与日志](https://github.com/Newchanlun/NewChanlun/tree/f017992f7101afec8612f1a09da135d868b5b526/pre-research/fm-pre-w3-timeline-decl)，终轮闸门绑定首轮头；该段没有把旧运行写成本轮托管结果。正文其余未改句沿用首轮结论。

### 首轮未发评的两个阻断项

[首轮报告、内核反例与替换清单，镜像提交 `2610177d7bec9214642163bec6fc384dae4c3a7f`](https://github.com/Newchanlun/NewChanlun/tree/2610177d7bec9214642163bec6fc384dae4c3a7f/pre-research/fm-pre-verify-2620-r1)。首轮结论为 **BLOCK**，绑定 `4e848488cffcc345963be9565e85a2dec3378778`，没有发 PR 评论。

**第 6 项，台账 B-7。** 首轮核过 `[2,1,2]` 追加 `3`，满足 `oneEvent091`，前后都是上延伸。原文的六种连接不含这类保持。

原句：其一，「追加一根合并 K 线后，前后状态落在 091:34 的连接表内」有内核反例 ChanTest.PenStateMachineWitnesses.up_extending_to_down_extending、ChanTest.PenStateMachineWitnesses.down_extending_to_up_extending 与 ChanTest.PenStateMachineWitnesses.up_extending_to_down_extending_without_break（延伸状态追加一根后直接到反向的延伸状态）；加上结构前提 Chan.Proofs.PenStateMachine.oneEvent091 后连接表成立（Chan.Proofs.PenStateMachine.transition_allowed091），连接表里的每一种连接都有实例（Chan.Proofs.PenStateMachine.transition_realized）。

替换句：其一，追加一根合并 K 线可以从延伸直接转为反向延伸，越过 091:34 列出的连接，见 ChanTest.PenStateMachineWitnesses.up_extending_to_down_extending、ChanTest.PenStateMachineWitnesses.down_extending_to_up_extending 与 ChanTest.PenStateMachineWitnesses.up_extending_to_down_extending_without_break。若追加后的整列无包含、前后状态都有值，且满足结构前提 Chan.Proofs.PenStateMachine.oneEvent091，则状态要么保持不变，要么按 091:34 所列的六种连接之一改变（Chan.Proofs.PenStateMachine.transition_allowed091）；这六种连接与四种状态保持，在老笔规则和自然数价格下各有无包含的追加实例（Chan.Proofs.PenStateMachine.transition_realized）。

**第 7 项，正文「定义文件做什么」。** 首轮判例有 14 段，切点 8 已有一类买点，但观察切点 15 越界，两种策略都返回 `none`。

原句：新文件沿切点把观察起点换到某个第一类买卖点上再读 `rhythmAt?`，得到整段走势上的阶段，并带一个显式的策略参数：

替换句：新文件按显式策略选择第一类买卖点，把观察起点换到该点，再用 `rhythmAt?` 读取阶段。观察切点超过段数，或到该切点为止还没有第一类买卖点时，两种策略都返回 `none`，没有起点也没有阶段。其余情况下，按以下规则选起点：

**观察：** 发评前重读的头、目标分支及正文摘要均匹配。此时远端 `main` 为 `dd7932dbf7db4ed7eda2ef49ecd91b632c0df1c7`，与绑定基线相同。 [本轮核验镜像 `34731aa4dd670f95d0dad9f6b6bfea5bd48be332`](https://github.com/Newchanlun/NewChanlun/tree/34731aa4dd670f95d0dad9f6b6bfea5bd48be332/pre-research/fm-pre-verify-2620-r2)。

