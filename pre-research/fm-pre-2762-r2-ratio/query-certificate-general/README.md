# 在已见报价上核对查询回执

**不必让所有拍对保序。** 对任意有限原 K 带，参考带可开一张只写「哪两个原始低点／高点、用什么关系比较、得到什么答案」的回执。另一条同钟带通过分型回执，就有相同的顶底序列、三根窗源跨度和极值拍；通过笔回执，还能按顺序得到相同的笔方向和原始闭跨度，并恢复目标报价自己的完整原生笔表。笔接口的适用域恰好是原生选笔器保留全部局部分型的窗口。有跳点时，仍可使用分型接口。

**技术段与两枢有一道真实的边界。** 一对新造的 111 拍报价使用同一张笔回执，原生笔均为同样的 27 个有向源跨度；原生主段规却分别产出 7 段和 5 段。对各自全段表从 0 实取 `.maxExt` 中枢，前者恰有两枢、向上扩展，后者只有一枢。笔回执可以替目标带省下重新选笔，但不能替它作段与中枢的价格判断。[研究结论与证据](结果.md)

## 复跑

输入是已含固定主干提交的本地 NewChanlun 仓、Lean 4.36.0、Python 3、zsh 和已编译的匹配 Mathlib packages。不要复制 `.lake`。在解包目录执行：

```zsh
export REPO=/绝对路径/NewChanlun
export PACKAGES=/绝对路径/formal_math/.lake/packages
# 非默认位置时：export LEAN_BIN=/绝对路径/lean
./replay.zsh
```

复跑检查每个外部包的固定版本，只从 Git 对象导出用到的 Chan / ChanLab 模块，在包内 `build/` 编译；不要求仓库切换分支。结果在 `evidence/`。报告基线是 `7d9b859143a00772453190818ad544f18107ab31`，Mathlib 是 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。

## 给另一条带验票

带文件每行是「最低价、最高价」，用制表符分隔；命令行用整数报价单位，Lean 接口接受任意线性序。不提供目标输出给验证器。以下两带在第 3 和第 14 拍之间的价格次序相反；这对拍没有出现在参考回执中：

```zsh
./lean.zsh --run Tool.lean issue up old examples/reference.tsv > ref.tsv
./lean.zsh --run Tool.lean check up old examples/inverted.tsv ref.tsv
```

输出是 ↑1–6、↓6–12、↑12–17（零基、闭区间）。改用 `examples/tie-broken.tsv`，第 7 拍高价从与前拍并列变为严格更高，验证器拒收，退出码 2。参考带若有相邻候选不能成笔，出票器退出 3；此时不能把无票解释成无笔。

只问分型时，规则参数并不存在：

```zsh
./lean.zsh --run Tool.lean issue-fractals up examples/reference.tsv > f.tsv
./lean.zsh --run Tool.lean check-fractals up examples/inverted.tsv f.tsv
```

该例依次给出底、顶、底、顶，极值在 1、6、12、17；第二个候选的三根窗覆盖 **5–8**，不等于笔终点 **6**。笔规命令支持 `old`、`new`、`six`、`old-disjoint`，初始包含方向支持 `up`、`down`。文件头绑定协议、窗长、方向和规则；每行守卫的端点下标均须落在已见窗内。

R2 独审可从 [通用核验](Decision.lean)、[适用域与笔迁移](Windows.lean)、[两枢反例](Selected.lean) 入手；[公理闭包](evidence/axioms.log)、[真实回执](evidence/receipt.tsv)、[拒收记录](evidence/rejected.log) 随包提供。


笔命令 `issue`、`check` 不接受 `fractals` 作笔规；分型请用 `issue-fractals`、`check-fractals`。完成复编后，运行 `./stage-check.zsh` 可用三拍 1、4、2 检查两种回执不能混用。
