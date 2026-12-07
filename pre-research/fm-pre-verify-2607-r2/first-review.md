**结论：BLOCK。第 6 项的同一句话在两份台账里都需要改。** 台账说五个声明都读取一次构造；实际是两个无参数的枚举类型和三个读取函数。本轮无需改 Lean 定义或声明锁。

核验者：非作者独立工位，`gpt-6.2-astra`，`xhigh`。分支 `decl/fm-w3-rhythm`，角色 `decl`。

| 绑定 | 本轮核得的值 |
|---|---|
| head_sha | `31444e8cde4f5d4ffff422545ee134df4a89469e` |
| base_sha | `703d9e2c18c6b604016e41f6fcc149f0f4abe38e` |
| base_branch | `main` |
| `git diff "$base_sha" "$head_sha" \| git patch-id --stable` | `cadf70d365f7339aad2796791cb2207204f58e2f` |

**1. 七步闸门。** 在 Apple Silicon Mac 的 Orb Linux aarch64 中，从基线的独立完整克隆运行 `python3 -I formal_math/verification/runner/run.py`。工作目录在 tmpfs；九包依赖来自外置 APFS 的独占只读副本；cgroup 的 `memory.max=10737418240`。先等 #2606 的运行器退出，再从第 1 步串行运行。本轮首次运行退出 0。

```text
FM STEP 1 precheck GREEN 0.5s role=decl
FM STEP 2 fetch GREEN 10.3s 受信 840 个文件，内容 133 个模块，配置取自基线，9 个依赖缓存 HEAD 匹配清单且工作树干净，核验 1519 棵 Git 树
FM STEP 3 auditor GREEN 4.6s binary=/tmp/fm-pre-verify-2607-r1/gate-1/trusted/verification/auditor/.lake/build/bin/fm_audit sha256=f77bbec2275b612ee38f98d91f4c0e1a9cfc9f928c9cad94a716202badb11369
FM STEP 4 headers GREEN 0.1s 133 个文件头
FM STEP 5 shape GREEN 183.5s 133 个文件分 35 组库导入，5452 条命令，124 个派生目标类节点；传递闭包 3428 个模块（含工具链）；1764 个外部模块通过 Lake 只读缓存核验
FM STEP 6 build GREEN 131.6s 133 个模块都有产物，.lake 全部目录项合乎形状表
FM STEP 7 env GREEN 7.9s 133 个模块，3628 条锁行
FM RESULT GREEN 七步全绿
```

**2 至 4. 封闸稿、声明锁与文件范围。** 我将 head 的 `Rhythm.lean` 与孤立分支 `pack/w3-stmts` 提交 `ba17b8449a677874ef511bc28338af17a7b13f02` 的 `pack/w3-stmts/draft/RhythmFused2.lean` 逐字节比较，相同。分别计算的 SHA-256 都是 `375af84a0ecdcc0e62294e8e2f91cb08e6a7e39438ac1c1f01535bdd679d3c5c`。定义本身的八项核对沿用[第二轮封闸 PASS](https://github.com/Newchanlun/NewChanlun/issues/2596#issuecomment-7485492933)。

声明锁从 3564 条增至 3628 条，旧键删除 0、改值 0。按全名相等或后接点号的子名分组，去掉共同前缀 `Chan.Defs.Signal.` 后，新增为 `ConstructionOutcome` 23、`Rhythm` 23、`constructionOutcome?` 6、`inConstruction` 1、`instDecidableEqConstructionOutcome` 3、`instDecidableEqRhythm` 3、`rhythmAt?` 5，共 64，越界 0。基线和 head 均与按键排序、两空格缩进、保留 Unicode、末尾一个换行的 JSON 重编码逐字节相同。

`git diff --name-status` 与 `--numstat` 的完整路径如下。唯一新增的 Lean 文件有 86 行，第 3 行是唯一导入 `public import Chan.Defs.Signal.Points`；任务列出的禁用构造命中 0。

```text
状态  增  删  路径
M      1   1  .github/devskim-reviewed-1488.json
A     86   0  formal_math/Chan/Defs/Signal/Rhythm.lean
M      1   1  formal_math/HISTORY.md
M      2   1  formal_math/formalization.yaml
M     64   0  formal_math/statement-lock.json
```

**5. DevSkim。** 清单的 49 个文件项中只有声明锁一项变化，其余 48 项、顺序和顶层字段不变。锁文件的实算 SHA-256 与登记值均为 `7e6ca09dcfe3bf4fa0dac83926b66b4f4cddcd28e782237681a22ea22461f9ca`。对上述五个差分文件，用本机镜像 `devskim-scanner:1.0.90` 扫描：3628 个原始结果全部来自声明锁，与登记的 3628 个结果逐个匹配。用完整误报清单、原件和仓内基线运行 `scripts/devskim_sarif_gate.sh`，结果为 `SARIF findings: 3628`、`Reviewed false-positive results: 3628`、基线外新增 0、退出 0。这是差分复跑，未把本机运行计作 CI。

**6. 台账。** `Rhythm.lean:17 至 19,65 至 67` 的 `ConstructionOutcome` 和 `Rhythm` 是枚举，没有分解参数。真正读取构造的是三个函数：`:30` 的 `constructionOutcome?` 在 `d.origin` 检查 `firstPoint`；`:60` 的 `inConstruction` 比较该函数的结果是否为 `some .forming`；`:79` 的 `rhythmAt?` 读取同一起点的买卖两侧。三者都不寻找另一个起点。因此，台账所写的观察范围正确，读取者的数量不正确。

在单独构建 Rhythm 的目录中，Lean 首次导入 Fractal 报缺少 `Fractal.olean`。改用第 6 步为同一 head 构建的全包产物，Lean 4.36.0 对以下七个名字执行 `#check`，退出 0：`Chan.Defs.Signal.ConstructionOutcome`、`Chan.Defs.Signal.constructionOutcome?`、`Chan.Defs.Signal.inConstruction`、`Chan.Defs.Signal.Rhythm`、`Chan.Defs.Signal.rhythmAt?`、`Chan.Defs.Base.LocalFractal.range`、`Chan.Defs.Base.fractalEdge`。 `Rhythm.lean:16,27,57,75` 的文档串引 `108:14`，`:64,76` 引 `108:36`。`Fractal.lean:50,93` 两处均引 `108:18`；`:51 至 52` 取三根的区间，`:95 至 96` 取顶的下边沿或底的上边沿。YAML 只改 B-27 的 `history_revision` 和 `target_modules`，后者只加 `Chan.Defs.Signal.Rhythm`。HISTORY 只改 B-27；去掉 Markdown 反引号，两份修订文字完全相等，基线 B-27 和相邻 B-26 也是这个写法。

**完整逐句替换，共两处。** 其余句子不用替换。

1. [`formal_math/HISTORY.md:30`](https://github.com/Newchanlun/NewChanlun/blob/31444e8cde4f5d4ffff422545ee134df4a89469e/formal_math/HISTORY.md#L30)

原句：

```text
依 #2596，“底部”的走势类型版（`108:14`）落为 Chan.Defs.Signal.ConstructionOutcome、Chan.Defs.Signal.constructionOutcome? 与 Chan.Defs.Signal.inConstruction，三阶段（`108:36`）落为 Chan.Defs.Signal.Rhythm 与 Chan.Defs.Signal.rhythmAt?；这五个声明读的是以分解的观察起点为第一类买卖点的那一次构造。
```

替换句：

```text
依 #2596，“底部”的走势类型版（`108:14`）落为 Chan.Defs.Signal.ConstructionOutcome、Chan.Defs.Signal.constructionOutcome? 与 Chan.Defs.Signal.inConstruction，三阶段（`108:36`）落为 Chan.Defs.Signal.Rhythm 与 Chan.Defs.Signal.rhythmAt?；两个枚举分别列出构造结局和走势阶段，三个函数只读取以分解的观察起点为第一类买卖点的那一次构造。
```

2. [`formal_math/formalization.yaml:1786`](https://github.com/Newchanlun/NewChanlun/blob/31444e8cde4f5d4ffff422545ee134df4a89469e/formal_math/formalization.yaml#L1786)，B-27 的 `history_revision`

原句：

```text
依 #2596，“底部”的走势类型版（108:14）落为 Chan.Defs.Signal.ConstructionOutcome、Chan.Defs.Signal.constructionOutcome? 与 Chan.Defs.Signal.inConstruction，三阶段（108:36）落为 Chan.Defs.Signal.Rhythm 与 Chan.Defs.Signal.rhythmAt?；这五个声明读的是以分解的观察起点为第一类买卖点的那一次构造。
```

替换句：

```text
依 #2596，“底部”的走势类型版（108:14）落为 Chan.Defs.Signal.ConstructionOutcome、Chan.Defs.Signal.constructionOutcome? 与 Chan.Defs.Signal.inConstruction，三阶段（108:36）落为 Chan.Defs.Signal.Rhythm 与 Chan.Defs.Signal.rhythmAt?；两个枚举分别列出构造结局和走势阶段，三个函数只读取以分解的观察起点为第一类买卖点的那一次构造。
```

**7. PR 正文。** `#2596` 写明属于 #2293 的 W3，第二组为三阶段，第三组为底部；PR 的 `closingIssuesReferences=[]`。`git show` 核得入锁提交 `077bc075046cd6fdb54267dd9ef9cded3b31e7ea` 的唯一父提交是 `5a6ab76810cb223acaecc37c12d44b7bb241a74c`。head 的两个父提交依次为入锁提交和本记录的 base；以这两个父提交运行 `git merge-tree --write-tree` 退出 0，得到 `47cf49c84d81ff8fc1a7a5d9a0a9df5dc5999701`，与 head 的整棵树相同。

我读了正文引用的评论：[甲方封存](https://github.com/Newchanlun/NewChanlun/issues/2596#issuecomment-7483561005)和[乙方揭示](https://github.com/Newchanlun/NewChanlun/issues/2596#issuecomment-7483859928)分别记录 Claude Fable 5.2，以及请求 `gemini-4-neon`、提供方回报 `gemini-4-neon-high`；引文包在无父提交 `33beaa8cff286eb555e4b0421f9ed602b04b5098` 的 `pack/w3-sm/PACK.md`。[对撞记录](https://github.com/Newchanlun/NewChanlun/issues/2596#issuecomment-7484788689)报告五对逐点等价，取乙稿，列出 `rhythmAt?` 文档串内两处修改。[第一轮封闸](https://github.com/Newchanlun/NewChanlun/issues/2596#issuecomment-7485156251)因第 56 行一句话判 BLOCK，也记载了固定起点不能表达整段节奏的边界；[第二轮](https://github.com/Newchanlun/NewChanlun/issues/2596#issuecomment-7485492933)对订正稿判 PASS。[#2296 预告](https://github.com/Newchanlun/NewChanlun/issues/2296#issuecomment-7485341681)列出同五个新声明。

[入锁回报](https://github.com/Newchanlun/NewChanlun/issues/2596#issuecomment-7486422239)将七步全绿、DevSkim 新增 0 归于 `077bc075…`，并记录工位的请求模型、提供方回报模型及台账文字来源。其镜像 `bd2ff000147809ec4f0b3db5df0dce7e3368fc4c` 的 `gate-draft.log` 有 64 条第 7 步现算摘要，我与 head 锁中全部 64 个新增键值逐一比较，相同。

SafeCode 本机结果用 Orb 复现：`PRECHECK GREEN OK 31444e8cde4f5d4ffff422545ee134df4a89469e role=decl`；在断网 `bwrap` 中将任务自己的包缓存只读挂载，`lake build --wfail Chan.Defs.Signal.Rhythm` 退出 0。字节摘要、锁计数及 patch-id 如上。正文无需替换。

**观察。** B-27 原有的目标名 `Chan.Defs.Glossary` 在 base 和 head 中都没有同名的 `formal_math/Chan/Defs/Glossary.lean` 文件；本次新加的目标 `Chan.Defs.Signal.Rhythm` 有对应文件。开工及发评前，PR 头均为 `31444e8cde4f5d4ffff422545ee134df4a89469e`。发评前远端 `main` 为 `703d9e2c18c6b604016e41f6fcc149f0f4abe38e`，与绑定基线相同。

