# 验过混合入口，再逐根读段空

先交替报最高价和中价 10 根，再交替报最低价和中价 24 根。这段前史记作 S₁₀。在[示例行情](../../../../tools/ternary/mixed.json)的三档 **10、21/2、12** 上，S₁₀ 通过入口检查，当前相位为「一」，段表为空。追加 [21/2,12]，相位变成「上宽」，仍空；再报点 10，才出现一行**向上开放段**。碰到最高价与扫到最高档顶分型，是两件事。

在构建过的 `formal_lab/` 下运行：

```sh
lake env lean --run tools/ternary/Mixed.lean tools/ternary/mixed.json
```

把自己的三个递增价档填入 `levels`，将入口前史填入 `bars`，之后的原始棒填入 `suffix`。每根棒写成 `[低价,高价]`；整数和精确分数字符串均可。默认包含初向上，可在文件名前加 `--down`。五态续读固定旧笔取早，主线段表从第 0 笔开始，开放尾算一行。

- `entry` 是验出的相位；`trace` 从进入时开始，逐根列出相位与空位（`true` 为空）。`native` 是在原价上独立重算的末次完整笔、段读数。入口不合格时，前两项为 `null`，仍可读 `native`。
- `certifiedBreak=true` 表示已封深度、最近两帧价带与后续突破均通过检查：任一固定破平下，今后都有段。为 `false` 时不能据此判空。

## 五态何时恰好够用？

从通过 `admit` 的历史起，后续只需保存零、一、上宽、二、已有段五个相位之一。检查入口本身仍要读已封帧的实存成员、前驱路径和旧分型池。`streaming` 把**实际返回**的相位接到任意原始后缀；`price_streaming` 将该结论送回任意三个严格递增的报价。

精确五类的范围是**S₁₀ 的全部延拓**。分别追加点 0、空串、[1,2]、点 2、([1,2], 点 0)，即可实现上述五个相位。下面的命令在价格秩 0、1、2 上返回两个代表的完整前史、共同后缀以及两边的原生段行：

```sh
lake env lean --run tools/ternary/Mixed.lean --phases 一 上宽
```

`exactFive` 判定任意两段延拓对所有后缀是否同答；`phaseProbe_separates` 保证任意不同相位都返回一条真实分离串。输出 `suffix=[]` 指当前即异答，`suffix=null` 指输入的是同一代表。

## 全域至少 136 类：重放第 116 号的碰撞

[科研冻结](https://github.com/Newchanlun/NewChanlun/tree/087e69c61d5c9013e0c9de2d74d7663e7ba7f0e5/pre-research/fm-pre-2756-r2-bar-pen/mixed-entry-residuals)的 **135** 个代表编号为 0 至 134；[非作者独审](https://github.com/Newchanlun/NewChanlun/issues/2756#issuecomment-7625161942)又找到 **1** 个，编号 135，即 S₁₀ 再接 [1,2]。旧查询树把它送到 116 号叶。两条前史当下都空；共同追加点 1 后，新代表仍空，原 116 号出现一行向上开放段。

```sh
lake env lean --run tools/ternary/Mixed.lean --pair 135 116
```

换成任意两个不同编号，都能重放同一条分离后缀。`lower136` 直接把这些前史映入任意全域正确逐根读数机的可达状态，假设为初向上、旧笔取早。**136 是下界**，不是全域充分状态数。

## 只验深低带，能少比较哪些后缀？

若两条前史只有「已封栈深至少五、最近两帧都在低带」，且同一包含初向下的探测相位相同，`quietSuffices` 允许只在**探测器尚未突破**的共同后缀上比较段空位。突破以后两边都非空。取早、取晚都可使用，但两边须用同一种破平。例如 S₁₆ 未通过完整入口，当下取早无段、取晚有一行向下开放段；追加 [1,2]、点 0 后，两种破平对所有未来都非空。

[公共 import 消费例](../../../../tools/ternary/MixedControls.lean)直接连接原生段器，覆盖五类的四问签名、未通过入口的两种破平，以及 136 个可达状态的单射：

```sh
lake env lean -DwarningAsError=true tools/ternary/MixedControls.lean
```
