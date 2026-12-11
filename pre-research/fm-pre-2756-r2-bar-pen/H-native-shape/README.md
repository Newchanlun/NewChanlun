# FM-61：H 的原生全后缀右商

在把 S₁₆ 第 16 根由点 1 改成点 0 的入口 H 上，两段原棒历史在所有共同后缀下给出相同的段表空性，当且仅当它们到达同一个 13 态机状态。取价为 Fin 3，六种合法原棒都可追加；初始包含方向向上，旧笔取晚，读数为完整 `segmentTrace .main … 0` 的 `isEmpty`。一条未终结的段也算非空。

```lean
import ShapeH
#check HBridge.shapeLaw  -- Phase.Consumer.ShapeLaw 的闭合证明
#check HBridge.quotient  -- 直接传入 u v，不需要调用者证明 ShapeLaw
```

`ShapeH.lean` 的 `quotient` 直接实例化冻结的 `Phase.Consumer.quotient`。`AuditH.lean` 把两边的归一化、解析和段表读数全部展开，作为调用例。`Phase.reachable` 已覆盖 13 态；`HBridge.minimal` 将原生读数接回 `Peer.lower`，所以少于 13 态的摘要不能对所有后缀答对。此结论只对 H 的右锥成立；一般三档输入的有限性仍未解决。

## 沿原生递归检查证明

1. **实际锚链。** `Track.lean` 的 `commonPrefix` 取共同的 22 根封棒。由这 20 个候选直接算出初始栈；`AnchorH.lean` 的 `residual/blocks/anchor` 使用 `FoldPeer.part`，按五个候选递推，末尾 0–4 个候选只消费已经出现的部分。得到的是真实分型链，不只是中心编号。
2. **四次修补后的整条链。** `ReplayH.lean` 的 `afterFour` 用冻结的 `Evidence.four` 重放四步，把脚本两端与原生锚链的共同尾巴对齐，得到中心 5、10、…、5k。
3. **哪个槽先动。** `SlotsH.lean` 接到原生 `fullSlot`；`WaveH.lean` 的 `carry` 越过任意长的不可动前缀。尾槽直接调用 `RailPeer.lastRepair`；`waveMiddle` 每次只动尚未移过的最右槽，`waveHead` 最后把首点 5 换为 7，并在它之前添入 2。突破后的任意续串由 `PulsePeer.broke` 覆盖。
4. **预算。** 令 N 为实际扫描到的分型数，k=⌊N/5⌋。对 quiet 后缀，N≥35。若 N mod 5 为 0 或 1，四次成功修补后原生 `penRepair` 返回 `none`；再给多少燃料都保留空段表所需的端点形状。若余数为 2、3、4，则四次修补后，k−1 个槽各右移两格，再换首一次。此时前两项之后已有顶 2 和底 0，任何剩余燃料均由 `satEmbed/embBoth` 保留二者。`endsOfFuel` 证明这两支的充分预算分别是 4、4+(k−1)+1；后一个数是到达双见证的步数，不是到最终不动点的上界。`shapeLaw` 对原解析器的 2N²+1 预算直接应用该定理。

上述代码的新增定理均位于 `HBridge` 命名空间。

## 复跑

在解包目录运行，输出路径须尚不存在：

```sh
zsh recheck.zsh /Volumes/AgentStorage/2756-shape-recheck-01
```

入口使用 Lean 4.36.0（611c117）、一个 Lean 工作线程，只重编本件七个模块。末模块用 `Lean.collectAxioms` 检查十个声明的传递公理；出现白名单 `propext, Classical.choice, Quot.sound` 以外的任一项即编译失败。随包的 `kernel.log` 是作者在空输出目录的运行记录。

本机默认只读复用已验依赖；移机时设置 `LEAN_BIN` 和 `FM61_DEPS`。后者按顺序列出含 Native、FoldPeer、RailPeer、PulsePeer 对象的目录，PhaseConsumer 等冻结模块的目录，以及 Quiet、Mixed、Residual、Head、Tern、Cont、Seg、Wipe 和兼容 mathlib 的 Lean 搜索路径（冒号分隔）。`deps/` 中保留了前件原始源码包及复跑说明；本件不附编译对象。

- [冻结 0e9da2eb 的索引与独审](https://github.com/Newchanlun/NewChanlun/issues/2756#issuecomment-7627177048)
- [PhaseConsumer 源码](https://github.com/Newchanlun/NewChanlun/blob/0e9da2ebce32865f0396a2b19fb3b1e7ba2a51b7/pre-research/fm-pre-2756-r2-bar-pen/phase-residual-transfer/PhaseConsumer.lean)
- [原生折栈、修补与 2N²+1 预算](https://github.com/Newchanlun/NewChanlun/blob/3e405c318cab255d489c39f8c11a07b8232dd5b7/formal_math/Chan/Defs/Base/Pen.lean#L149-L271)
