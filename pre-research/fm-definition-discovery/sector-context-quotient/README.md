# 成分语境商：用一个固定兄弟检验替换

给两条都判上涨、而第二条恰好是第一条两倍的报价，下面的命令会为它们配上同一只股票。第一条与它等权合成，判向上扩展；替换成第二条，根判上涨。输出文件保留两条输入、这只兄弟和两个根的全部 242 拍，[原生账](evidence/scale-book.tsv) 保留实际选中的段和枢。

```zsh
./replay.zsh
./run.zsh --run Read.lean compare evidence/scale.tsv /tmp/scale-witness.tsv
```

[研究结论](结果.md) 解释为什么这不是一个特选比例的巧合：同一域内，任何两个不同的有序差对都能这样分开；相同差对在任意正权成分树里都分不开。

## 读自己的两条行情

输入恰好三列 TSV，表头 `tick<TAB>A<TAB>B`，按顺序列出 0…241 拍的同步有理点价；支持整数或分母为正的分数。股票、兄弟和树都不使用跨时调权。`compare 输入.tsv 分离报价.tsv` 先按 [Multi.Chart.fitsIff 的冻结实现](frozen/sector-multicut-descent-R2.tar.gz) 逐拍核全域，不只看三个价格。

- **不等价**：若第一差不同，自动调第 180 拍，否则调第 228 拍。标准输出列出两股、同一兄弟与两个等权根的原生全窗／去尾账；指定文件写入五列逐拍原价及拍号。[第一差分离](evidence/scale-witness.tsv) · [仅第二差不同](evidence/second-witness.tsv)。
- **等价**：打印两股的原生账和全语境等价判决，不写分离文件。[不同整带、相同差对](evidence/alias-book.tsv)。
- **域外**：报错退出；不返回等价或不等价。本包的 [域外输入](evidence/outside.tsv) 只改第 0 拍，仍然全为正价、指定三拍原价也未改，却被[整带门拒绝](evidence/rejected.log)。

`demo 目录` 只生成三组具名股票输入，`compare` 可在这些文件或同格式的其他输入上独立使用。账中 U、E 是两份确定的结构签名；消费者直接以完整签名相等核对，不以窗口个数或分支名字代替成员比较。

## 内核与原生执行各核什么

| 命题 | 复核入口 |
|---|---|
| 任意目标差对都能由域内正价行情实现，正权逐拍合成保持线性 | [Margins.lean](Margins.lean) 的 `priceCode / rightInverse / codeCombine`；[Witness.lean](Witness.lean) 的 `realizedSupply` 明确接共同笔回执、严格背景和正价。 |
| 两种窗口和完整签名均由差对恢复 | [Margins.lean](Margins.lean) 的 `nativeSig / fullRead / endedRead`。 |
| 单个具名叶、任意有限叉数与嵌套，所有兄弟固定 | [Contexts.lean](Contexts.lean) 的 `Ctx.plug / blockQuote / Ctx.commutes`；`halfVal` 核定逐拍等权根。 |
| 任一非等对可在一处触等、另一处严格留余量；回答反过来确定差对 | [Probe.lean](Probe.lean) 的 `lowerCut / separateAt`；[Witness.lean](Witness.lean) 的 `nativeOrthant / tieAndPass` 读原生分支。 |
| 最粗同余、单层已足、任何充分表示都可恢复差对 | [Quotient.lean](Quotient.lean) 的 `nativeQuot / fullQuot / endedQuot / justOneLevel / quotientPlane / recoverRepresentation`。 |
| 同签名但不同根、不同历史却可替换 | [Witness.lean](Witness.lean) 的 `Sample.sameNow / readings / distinguish / secondOnly / distinctAlias / interchangeable`。 |
| 给定报价实际选出什么 | [Read.lean](Read.lean) 直接调用正式 `Xidx.parse / book / fullBranch / branch`，分别核对两套成员表和分支，再与差对读数对照。[原生账](evidence/scale-book.tsv)、[分数核对](evidence/check.tsv)。[check.py](check.py) 单独核对逐拍组合、正价、等号和结构读数，不重实现解析。 |

[公理依赖](evidence/axioms.log) 由 [Audit.lean](Audit.lean) 导出；所列定理的传递依赖仅 `propext`、`Classical.choice`、`Quot.sound`。全部五个证明模块由 [Lean 4.36.0](evidence/version.txt) 在告警为错模式编译。输入是有限数学实验的实例报价，不是交易所成交记录。

## 复算依赖与移机

在空目录解开本包。有匹配编译物时直接复用；本机默认路径见 [run.zsh](run.zsh)，其他机可设：

```zsh
export LEAN_BIN=/path/to/lean-4.36.0/bin/lean
export PACKAGES=/path/to/compatible/.lake/packages
export QSC=/path/to/query-segment-center   # verified/{native,local}
export TREE=/path/to/sector-tree-descent  # build/{Gate,Descent}.olean，或见下条
export MULTI=/path/to/sector-multicut-descent  # build/Chart.olean 及其导入
./replay.zsh
```

若没有科学模块编译物，[随包双切源件](frozen/sector-multicut-descent-R2.tar.gz) 逐字取自已审提交 `b165d60c1cd58b8c5322b80c68c2563329ff4a84` 下 `pre-research/fm-pre-2762-r2-ratio/sector-multicut-descent/`。将它解到另一个空目录并设为 MULTI；该包还含如下上游源码，不附 Mathlib：

1. 在第三个空目录解开 `$MULTI/frozen/query-segment-center-R2.tar.gz`，设为 QSC。按其 README 设 REPO 为能读取原生 `7d9b859143a00772453190818ad544f18107ab31` 的 NewChanlun 仓，复用匹配的 PACKAGES，执行 QSC 的 replay.zsh。QSC 冻结来源为 `904310c0f9d248f46035a603cf0e87cc8f8119e1`。
2. 在 MULTI 执行其 replay.zsh。TREE 若没有可复用编译物，设为一个不存在的路径；MULTI 会从自带的冻结 Gate / Descent 源码编译到自己的 build/（来源 `0c476a18f4b802947de8f36f96aa7e73f1ab33e5`）。
3. 回到本包执行 `./replay.zsh`。它写入本目录的 build/ 和 evidence/；可用 OUT 单独指定证据输出目录。无需把代码移入正式库。
