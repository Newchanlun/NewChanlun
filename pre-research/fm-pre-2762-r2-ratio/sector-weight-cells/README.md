# 复算：给定甲例权重，读回两枢

[科学结论、判据和全域分区 →](结果.md)　[完整源拍比较轨迹索引 →](evidence/trace-cells.tsv)

## 读取一个权重

在本机本目录执行以下命令，会从两只股票原始报价重新解析，而不是查结果表。

```sh
printf '1\t2\n1\t3\n3\t5\n' > 三个权重.tsv
./run.zsh --run Consumer.lean details 三个权重.tsv
```

每行是：第一股权重／合并后 K 数／笔数／段数／两枢各自的 ZD,ZG,DD,GG／完整身份及关系。段 `-52:72` 表示向下、原始源跨度 [52,72]；枢前缀 `0:6@` 表示段号 [0,6)；`E+` 为向上扩展，`U` 为上涨。0 和 1 不在本次实验域中。

## 在另一处重做

**正式输入版本：** Newchanlun/NewChanlun **6f453fe5c36ea16c8ccc2abca2a93b9cbed02961**（#2784 合入）。会话的稀疏／旧工作树 HEAD 不是这个版本。完整消费者只导入 `ChanLab.Proved.Fin.Xidx.TwoCenters` 所公开的原带与正式解析入口；`ChanLab.Refuted.Fin.Xidx.TwoCenters` 从同一入口取数。独立者使用这一版本已编好的 `formal_lab`、`formal_math` 和匹配 manifest 的第三方包；无需重跑 #2784 的旧验收或重建其论文。需要 Lean 4.36.0、zsh、Python 3（仅标准库）。

在空目录解开本包，将 `RUN` 设为解包后的绝对路径。**在已有的正式 Lake 环境启动**：

```sh
cd /path/to/NewChanlun/formal_lab
RUN=/absolute/path/to/unpacked/sector-weight-cells
OUT="$RUN/recomputed" lake env "$RUN/replay.zsh"
```

若已有绝对路径组成的 `PROJECT_LEAN_PATH`，也可直接在包中运行 `OUT=recomputed ./replay.zsh`；`LEAN_BIN` 可指定同版本 Lean。复算在候选目录编译新模块，写到自己指定的 OUT（默认 `evidence`）。首次使用必须先运行 `replay.zsh` 建立新模块，之后即可按第一节单读。作为对照，`src/` 附钉住版本中原样提取的两份 Xidx 源码；它们不替换正式读取器实现。

复算顺序：

1. `Bridge.lean` / `Affine.lean` 证明带标签读取与原读取一致、同一无交点开区间的真实选枢输出一致；`Quotes.lean` 把 4 个条件还原成原行情的分数根；`Concrete.lean` 以内核重读 8 个具体结果。
2. `Consumer.lean raw` 从正式的 P/Q 导出 242 行。之后 `cells.py` 穷举 234 个内部交点与 235 个开区间，`Consumer.lean cells` 在 469 个代表上跑正式裸有理解析；`outputs.tsv` 合并相邻相同读数。
3. `traces.py` 从等权及 1/3 起，每次调用 `Trace.lean`，求已执行比较的约束交集，再补未覆盖处。40 份证书独立覆盖全域，最后和 469 个正式运行比对；`audit.py` 验证浓缩的读数判据、两组负控和边界实测。

`trace-cells.tsv` 五列依次为代表权重、完整轨迹保持集、原始比较调用数、去重约束数、输出。每条 `trace-*.tsv.gz` 保留完整顺序；`guards-*.tsv` 只用于区间求交，保有操作数、结果、出现次数和仿射系数。`controls.tsv` 末 7 行依次为左右权重、首个不同事件序号（从 1 起）、操作、左／右来源拍、两次布尔值、差值斜率、差值截距。`boundaries.tsv` 给 5 个标志权重及其最近左右弱序单元的读数。

本机复用已审对象，两个 Xidx 模块从上述合入版本原样取出并编成本机对象；通用数学／解析依赖来自同源既有对象。交付包不带 .olean、共享缓存、其他工作树或机器秘密。
