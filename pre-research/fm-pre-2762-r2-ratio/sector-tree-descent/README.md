# 板块树下钻：独审与复算

看 [中文结论](结果.md) 或直接看 [四组原生账](evidence/ledgers.tsv)。本包是 #2634 的仓外候选；依赖的是已审的 `query-segment-center` 与正本 `formal_math`、`formal_lab`，无需数据库、网络行情或交易接口。

## 先验自己的四只股票

使用 Lean 4.36.0 与下述匹配编译物，在本目录运行：

```zsh
./replay.zsh
./run.zsh --run Ledger.lean path evidence/mixed.tsv
# 路径    输入    [1, 0]    丙
./run.zsh --run Ledger.lean book evidence/swap.tsv
```

`path` 先为所有叶验同一份笔查询回执及背景，再只用两个坐标选路；0 表示左、1 表示右。`book` 另对七个节点运行原生解析，打印每个实选枢及其核心、外沿。两者都接收相同的五列 TSV（表头 `tick A B C D` 以制表符分开），拍号为 0 至 110，价格为正整数或精确正分数。固定示例树为 `((A,B),(C,D))`，每层等权。将 [M](evidence/mixed.tsv) 换成 [S](evidence/swap.tsv)，根及两个板块报价仍相同，路径变为右、右，到丁。将 M 中甲的第 89 拍由 531 改为 530 后，背景要求的 `p[66]<p[89]` 恰好取等，[输入](evidence/rejected.tsv) 和 [实际拒签](evidence/rejected.log) 已保存。

## 依赖与移交

本机脚本默认只读使用相邻的 `query-segment-center/verified/{local,native}` 和现有匹配的 Mathlib 包。换机、换目录时：

```zsh
export LEAN_BIN=/path/to/lean-4.36.0/bin/lean
export PACKAGES=/path/to/matching/.lake/packages
export QSC=/path/to/compiled/query-segment-center
./replay.zsh
```

上游证书来源是 Git `904310c0f9d248f46035a603cf0e87cc8f8119e1` 的 `pre-research/fm-pre-2762-r2-ratio/query-segment-center`；上游原生解析固定在 `7d9b859143a00772453190818ad544f18107ab31` 的 `formal_math/` 与 `formal_lab/`。无匹配 QSC 编译物时，在**新的空目录**中展开随包的 [已审源包](frozen/query-segment-center-R2.tar.gz)，将该目录作为 QSC，在其中设置 `REPO=/path/to/NewChanlun`（含上述原生提交）和 `PACKAGES` 后运行冻件自己的 `./replay.zsh`。它从 Git 按固定版本读源码，核对包清单，在该空目录生成编译物，不复制 Mathlib。回本目录运行上述命令。本包的 `replay.zsh` 新产物只写入 `build/` 和 `evidence/`（可用 `OUT=/其他可写目录` 更改证据位置）。

## 独审从哪里切入

| 要核的结论 | 入口 |
|---|---|
| 笔查询的短路、假答、并列和来源，能否经任意正权合成？ | [Gate.lean](Gate.lean)：`keepAnswer / keepWord / keepAtom / PassSpec.closed / authentic`。上游 `upstream/Decision.lean` 定义精确回放。 |
| 是否只验叶？证明是否覆盖任意深度、不同分叉数和价格域？ | [Descent.lean](Descent.lean)：`lifted / matchingChild / nativePath / namedBudget / namedRouteIff / allNative`；[Walk.lean](Walk.lean)：`walk_sound`。一般价格与权重取同一线性序域；[Audit.lean](Audit.lean) 另显式实例化实数。 |
| 输出是否真为原生两本账？ | [Native.lean](Native.lean)：`readout / xidxRoute`。叶端入口为冻结的公有 `Markets.select`，输出端调用 `Markets.xidx_out`，不是另写解释器。 |
| 根和板块全行情相同，为何仍不能点名？ | [Worlds.lean](Worlds.lean)：`rawRoot / sameSectors / namedCounter / rightFlip`；[Identifiability.lean](Identifiability.lean)：`twinRoutes / noNamedSelector`。 |
| 已观察根及指定个股的整带，能否验沿途？ | [OneStock.lean](OneStock.lean)：`crossSame / sameNamedTapesDifferentPath`；[实读对照](evidence/named-swap-book.tsv)。 |
| 两个反例市场是真正在同一张票内吗？ | [WordFacts.lean](WordFacts.lean)、[GuardFacts.lean](GuardFacts.lean) 内核核对八叶的具体查询和背景；[TwinGate.lean](TwinGate.lean) 的 `enrolledTwins` 将公有叶门联系到单一编译事实。[编译回执](evidence/TwinGate.log)、[表绑定](evidence/guard-bind.log)、[84 个原子](evidence/guards.tsv)。 |
| 如何复读 28 个节点、验证等号和拒签？ | [Ledger.lean](Ledger.lean) 打印正式解析和证书各自的结果，并检查二者一致；[check.py](check.py) 从导出的逐拍行情独立做分数运算，对账及查路径，不解析缠论。[四组路径](evidence/check.tsv)、[Lean 公理依赖](evidence/axioms.log)、[工具链版本](evidence/version.txt)。 |

若需回看未归约的单一编译事实，见 [诊断](diagnostics/README.md)；其失败探针不被任何交付定理 import。
