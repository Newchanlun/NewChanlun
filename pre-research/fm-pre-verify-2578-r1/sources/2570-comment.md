第一部分已合入（2026-12-07）：PR #2576，合入提交 `9e658f8ed2a578e534bd7bb80ae3526a41069411`。

- 入库 12 个模块、4993 行：`Chan/Proofs/DirectionReaders{Defs,Structure,Reachability,Coupling}.lean` 与 `ChanTest/Fm2555{Structure,OscReachability,TrendReachability,Cases,Coupling,MatrixAndExtra,BridgeFrames,JoinedFrame}Witnesses.lean`；89 条公开定理与见证、4 个 `DivFrame` 见证定义、25 条私有引理，与研究稿和独审补证逐条对应，陈述不变。已在主干的 7 条基线定理没有重复入库；与主干同题的定理直接引用主干证明。
- 六轮非作者核验（`gpt-6.2-astra`）。定理与七步闸门从第一轮起就通过，后几轮的阻塞项都在文档串与 PR 正文的表述上。核验中订正、后续引用时要注意的三点：
  1. 「取所列读取器组合时与主干逐点相等」的五条定理给的是充分条件，不主张唯一性（核验者给了 Lean 反例：另一个读取器在所有分解、两侧、所有切点上给出与主干相同的震荡判定）。
  2. 镜像等变定理里的读取器等变是充分假设，不是必要条件；`c9_mirror` 固定读法，没有读取器等变前提。
  3. 见证取的是规范塔的深度 1 分解，塔本身可以有两行；不要写成「深度 1 规范塔」。
- 结论与绑定见 https://github.com/Newchanlun/NewChanlun/pull/2576#issuecomment-7474081317 。
- 第二部分（`decl`：`firstPoint`、`divJudge`、`oscillationPoint` 与两条确认版声明、`Decomposition` 收笔字段的文档串，以及台账登记）未做，与 #2558 的 B-7 修订句收尾合成一个 `decl` 角色的 PR。本票在第二部分合入后关闭。

