# NT-17：从原 K 到技术段反例的内核证明（R2）

`Technical.Kernel.rawToCert : Technical.closed Technical.quotes = Technical.base`。据此，`Technical.Kernel.parsed` 直接应用冻结的 `Technical.Realized.parsedIf`，不再要求调用方提供解析等式。在该报价带的已终止技术段上，对每个力度函数 `J`，底段界 71 是已确认的跌转涨，却无现行三类信号；同一底座在 52 和 123 各有信号。这里的 71 是技术段界，不是原 K 拍号。

[两个主定理及调用](proof/KernelResult.lean) · [完整重编回执](evidence/build.log)

## 复建

解包后在包含本文件的目录执行：

```sh
python3 rebuild.py --out build
```

`build` 须为空或尚不存在。需要 Lean **4.36.0** 和与 `frozen/context/lake-manifest.json` 匹配的已编第三方包。异机指定：

```sh
LEAN_BIN=/path/to/lean-4.36.0/bin/lean PACKAGES_DIR=/path/to/packages \
  python3 rebuild.py --out build
```

本次从空目录重编通过 **57 个模块**（45 个冻结依赖、12 个新增证明模块）；搜索路径只有新建的 `build/obj` 和第三方库。末尾打印两个定理各自的公理闭包：`[propext, Classical.choice, Quot.sound]`。使用方导入 `KernelResult`，对自己的 `J` 使用 `Technical.Kernel.parsed J`。

## 证明如何接上正式函数

| 接点 | 已证内容 |
|---|---|
| 原 K → 分型 | [Stages](proof/Stages.lean) 对冻结的 `norm quotes` 证明 **整列等于** 1,709 根合并 K 的证书，再对 `scanLocalFractals` 证明整列等于 427 个带三根原窗的分型。 |
| 分型 → 426 笔 | [Edges](proof/Edges.lean) 在同一份完整的合并 K 表上逐边核验正式 `ValidPenPair`（含相邻端点之间的价格窗），再将 426 个结果组成一条链。[Stack](proof/Stack.lean) 由相邻均异性且可连证明在线栈留下全部分型。 |
| 饱和修补 | 收尾的 `penRepair` 沿链递归，每个位置又搜索全体候选。这里所有候选已经按时序占满；合格边严格向后，邻点之间没有第二个候选，首尾也无可延伸处。[Repair](proof/Repair.lean) 证明正式的 `penRepair` 在此条件下返回 `none`；[Grid](proof/Grid.lean) 证明此带满足条件。因此正式 `saturatePivots` 第一次查询即停，[Link](proof/Link.lean) 保留原预算并接回 `penPivots`。 |
| 笔 → 技术段 | [Walk](proof/Walk.lean) 证明：若真前缀已被 `inits.findSome? atTimeMain` 首先选中，延长后缀不会改变首次命中。[Trace](proof/Trace.lean) 对前 141 段各核验最初六笔前缀、三笔切片、两处零编辑及原列投回；最后三笔走开放尾段分支。得到的是正式 `segmentTrace .main ps0 0` 的整个 142 段列表。 |
| 已终止前缀 → 反例 | [Endpoints](proof/Endpoints.lean) 保留 `parseSegments.go` 的方向处理和 `takeWhile endedBy.isSome` 的连续终止条件，将投影后的项目列表与 `base.items` 比对。由此得到整个 `AltSeq` 的等式，而非仅长度、价格或切点相等。 |

直接比较在线折栈的输出与分型整表，在 Lean 的 3,600 MiB 限额下仍耗尽内存；改为局部合法边加栈不变量，而不是调高限额。新模块均在同一 3,600 MiB 限额下编译；该上限不用于衡量冻结依赖自身的旧证明。

## 固定输入与证书来源

冻结对象为 `365ae8a9e164d6b0b2d87b265d7a6f07707684f4:pre-research/fm-pre-2763-r2-nt/nt17-technical-parse`，基线 `6f453fe5`。`frozen/` 取自该对象及其中的可携源包；`proof/` 是全部新增模块。

具体中间值由同一控制价和插值公式生成；其正确性只依赖 Lean 的等式证明。所有生成好的 Lean 源已随包，复建无须先运行生成器。如需查看表的来源，可运行 `python3 generate.py --out regenerated`，生成 Data、Edges、Grid、Pieces、Trace 五个证书模块；生成器不读取运行时输出。
