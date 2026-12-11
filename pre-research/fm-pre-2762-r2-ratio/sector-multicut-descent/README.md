# 从两枢关系下钻到一只股票｜多比较同窗候选

两只子股都是向上扩展时，板块能不能是上涨？把 [box.tsv](evidence/box.tsv) 交给下面的消费者，就能读出两个子股及其等权父各自的两个实选枢。两股都有一处后枢 Z 低点落在前枢外沿以下，父的两处却都超过外沿。

```zsh
./replay.zsh
./run.zsh --run Ledger.lean book evidence/box.tsv 1/2 1/2
```

[中文结论](结果.md) 给出任意有限层的充要条件、已经证明的双切域、两个相反方向的原生反例以及不能跨层随手归一化的原因。[原生账](evidence/ledgers.tsv) 列明各行情的段方向、原拍和笔界、终结类型、实选枢及 Z 成员起拍、核心／外沿、全窗与去尾关系。

## 复读自己的两条报价

输入恰好三列 TSV，表头为 `tick<TAB>A<TAB>B`；拍号 0…241，两个同步严格正价可写为整数或精确分数。命令行最后两个参数是甲乙各自的固定正权，**不自动归一化**。文件消费者分别对两股及父的实际行情验共同笔词、八项背景和正价，再读原生账；如果在双切域内，还用独立的两问读数与正式解析对拍。超出共同门则报错，超出双切域但仍在共同门内则仍可输出原生账，不套两问公式。

三个可直接重放的对照：[父扩展而两股均上涨](evidence/outer.tsv)、[父上涨而两股均扩展](evidence/box.tsv)、[能追分支、不能追完整签名](evidence/signature.tsv)。四股两级验证输入见 [tree.tsv](evidence/tree.tsv)，由 `demo 输出目录` 按等权树和仅左板块三倍两种权重重读；标注好的结果见 [核对表](evidence/check.tsv)。

## 在其他位置复算

依赖 Lean 4.36.0、zsh、Python 3.10+，以及相应版本**现成的** Mathlib 包缓存。主机默认路径就在 `run.zsh`；其他环境显式设置：

```zsh
export LEAN_BIN=/path/to/lean-4.36.0/bin/lean
export PACKAGES=/path/to/compatible/.lake/packages
export QSC=/path/to/query-segment-center   # 有 verified/{local,native}
export TREE=/path/to/sector-tree-descent  # 有 build/{Gate,Descent}.olean 时复用
./replay.zsh
```

- 原生 `formal_math/`、`formal_lab/` 固定 `7d9b859143a00772453190818ad544f18107ab31`；QSC 固定 `904310c0f9d248f46035a603cf0e87cc8f8119e1`。若没有匹配的 QSC 编译物，在新的空目录展开 [冻结源包](frozen/query-segment-center-R2.tar.gz)，设 `REPO` 为含该原生提交的 NewChanlun 仓、`PACKAGES` 如上，然后在空目录执行冻件的 `./replay.zsh`。将这个空目录的绝对路径设为 QSC。冻件检查工具链和各依赖版本，不写项目仓、不复制 Mathlib。
- 本件只用 [已审单切研究](https://github.com/Newchanlun/NewChanlun/issues/2634#issuecomment-7619717453) 冻结版本 `0c476a18f4b802947de8f36f96aa7e73f1ab33e5` 的两个模块。若没有 TREE 缓存，令 TREE 指向一个不存在的目录；脚本用随包的 [Gate.lean](frozen/tree/Gate.lean) 和 [Descent.lean](frozen/tree/Descent.lean) 在本地编译这两项。
- 在新目录解包即可。重算只写本目录的 `build/` 和 `evidence/`（可用 `OUT=/其他可写目录` 更改证据位置）。不需要原探索进程或绝对路径下的案例文件。

## 独审入口

| 核验问题 | 定理、输入或可执行证据 |
|---|---|
| 是否真是“下钻当且仅当补集封闭”？尺度前提是什么？ | [Criterion.lean](Criterion.lean)：`descentCriterion / unanimityIff / normalize / closedIffUnitScale`；[Binary.lean](Binary.lean)：`binaryDescent`，在正尺度封闭时任意多子归约为两输入加法。 |
| 同一前提真的涵盖两种翻转和整个双切域吗？ | [Admission.lean](Admission.lean)、[ReplayWord.lean](ReplayWord.lean)、[Counts.lean](Counts.lean)、[AllVotes.lean](AllVotes.lean)、[Family.lean](Family.lean)：`validReplay / domainClosed / allOK / case1Gate / coneAdmitted`。[完整回执](evidence/word.tsv) 保留 2,789 行，回放由原生笔的已证查询程序完成。 |
| 有限代表怎能推出所有域内有理报价？ | [Equiv.lean](Equiv.lean) 的 `congrSig / scaled` 用同序的有限价格支撑构造双嵌入，接正式原生取笔及签名映射；[Region.lean](Region.lean) 的 `reps / boxWeak` 覆盖三值的全部弱序和并列；[Link.lean](Link.lean) 的 `fullGap / classify` 把每个输入送到一个代表。 |
| 会不会用整数简化模型替代正式解析？ | [Original.lean](Original.lean)、[Bind.lean](Bind.lean) 内核逐价绑定原生 P/Q 和子股基带；[Fast.lean](Fast.lean) 中 `money(n)=n/80` 是保序换价，不换程序。[Shapes.lean](Shapes.lean) 的两份显式签名经 [CellsFacts.lean](CellsFacts.lean) 的 25 项原生计算逐项核对；[Profiles.lean](Profiles.lean) 的 `gridValid` 无外部制票假设。[Anatomy.lean](Anatomy.lean) 对照两签名全部非价格成员。 |
| 哪些真实结果可追、哪些不可追？ | [Cone.lean](Cone.lean)、[Lift.lean](Lift.lean)、[Phase.lean](Phase.lean)、[Findings.lean](Findings.lean)：`rubric / canDescend / noDescend / shortDescends / tallCannot / neitherBranch / projections`。 |
| 普通成分行情怎样验明双切域并取得完整签名？ | [Chart.lean](Chart.lean) 的 `fitsIff / read? / sound`；[Ledger.lean](Ledger.lean) 另行调用正式 `Xidx.parse / book / fullBranch` 对账。[文件复读](evidence/file-box.tsv)、[越共同门的拒签](evidence/rejected.log)。 |
| 逐层归一化会不会真的换根分支或断掉路径？ | [ExampleTree.lean](ExampleTree.lean)、[Routes.lean](Routes.lean)：`readRoot / normalizedRoute / rawNoRoute`。树不存内部节点的行情或票。 |
| 哪些部分经过内核？ | [Audit.lean](Audit.lean) 的 [公理回执](evidence/axioms.log)。显式整数输入、回执和签名是待检查数据，均有正式绑定；Python 仅对导出的报价和原生账作独立分数核算，不实现解析、不参与 Lean 证明。 |
