**1. 正文第 95 行：与草稿逐字节相同的是 13 个文件。**

原句：这四个文件现在与草稿的差别是被删的 `set_option` 行（前三个中的两个有）加这四处文档串；其余 15 个文件仍与草稿逐字节相同。

替换：与三份草稿相比，`SegmentStandardizationCase.lean` 和 `SegmentBoundaryRefutation.lean` 各删了 2 行 `set_option`，并各改一处文档串；`Fm80UpperScan.lean` 和 `Fm82SecondBuy.lean` 只改了文档串；`SegmentRuleSeparation.lean` 和 `Fm82Oscillation.lean` 分别只删了 14 行和 1 行 `set_option`。其余 13 个文件与草稿逐字节相同。

**2. 正文第 96 行：五项要求是三处替换、两处补写。**

原句：正文：「这些见证没有说的事」一节按评论第 5 至 9 条替换了两句、补了三句。

替换：正文：「这些见证没有说的事」一节按第一轮评论第 5、7、8 条各替换一处，按第 6、9 条各补写一处。

**3. 正文第 98 行：本机返修构建漏列了一个直接导入方。**

原句：主控在本机把改过的四个模块连同导入它们的模块带 `--wfail` 重编通过。

替换：主控在本机对改过的四个模块及三个导入方 `Fm82WeakSafety`、`Fm82BottomThirdSell`、`SegmentRuleSeparation` 运行 `lake build --wfail`，退出码为 0。另一个直接导入方 `Fm82Oscillation` 不在这次本机构建的目标或导入闭包内；本轮托管闸门已覆盖该模块。
