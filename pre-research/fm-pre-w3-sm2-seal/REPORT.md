# #2596，w3-sm2，非作者独审
基线 7171ee197302ab0a101903ffd29b2ff4ec73a53e；送审提交 7e27e5491227d3bc0df05e4dbf472f99f8aea0b3。两件送审文件的指定长度与 SHA-256 均相符。

## 一、定义的封闭清单：PASS+NOTES
绑定 024602874dccd1f830280d29c0fd933a0cdd8854900141c1046b38ed71d79ffc。封闸只接受这四个定义作为最近点策略实现，不认可其唯一性。
1. 108:14 四处、108:36 两处，与正文整行逐字比较相等。作者标记在第 12 行，正文界在第 44 行，两行无注。
2. 两段引文没有规定重叠优先级、首点以前及未来点参选。文档写明无阶段、取最新、只搜索至 cut。没有读成原文的反面。
3. 换起点更新唯一起点及其界证；firstPointAt 换到 k 再调用 firstPoint，越界为假；锚反序求首命中，显式拒绝越界；阶段读锚上 reset 后的 rhythmAt?。所有非引文句子逐句相符。未来不参选只指固定几何的事件前缀，不是任改价格后缀的在线保证。
4. 区间界、锚点资格由 SealProperties.anchor_bounds 的对应定理通过内核；非空前缀覆盖亦经内核。SealGuards 的 7、8、14、15 及恒假读取未返回垃圾。
5. SealGuards 在买完成例 7 无、8 底、14 中、卖完成例 8 顶，锚无与有均可达；移植对撞的 SealWitnesses 全部在冻结对象重新编译。
6. module、public import、@[expose] public section 齐全，返回 Bool/Option，六类边界可计算；无禁用构造。Linux aarch64，Lean 4.36.0，lake build --wfail Chan.Defs.Signal.RhythmTimeline 成功。
7. 基线该路径原不存在，原样单独加入即构建成功；只委托主干 firstPoint 和 rhythmAt?，没有复制判据。
8. 取甲合理。与封存甲本同字节；乙稿第 53 行写“截断段表内”，实际只截候选下标。甲 reverse.find? 可在命中处停止判一类点；乙 filter.getLast? 扫完所有候选。两者都结构终止、可判定，公开无值域相同，没有为同一行为改取乙的理由。
观察：是否用唯一策略作为整段读取接口，见第二项，不能由本次字节封闸推出。
