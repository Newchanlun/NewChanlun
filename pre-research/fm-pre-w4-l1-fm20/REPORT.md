# FM-20（#2622）证明阶梯第一级报告

## 基本信息

- 分支：`proof/fm-w4-fm20-center-basics`
- 头提交：`130bb38e6ed8d9d2e506a44f45c12b4ce156a8f5`
- 基线提交：`37cb70ab3d02c490e6c244e5d694de530c5bad6b`
- 入库证明文件：`formal_math/Chan/Proofs/CenterBasics.lean`（801 行，SHA-256 `79314175724bb3626b2390a61258a14da03ae97cca059602929099269ac73187`）
- 入库判例文件：`formal_math/ChanTest/CenterBasicsWitnesses.lean`（123 行，SHA-256 `ee807ffd9b07476b21a7dbd7aba4454b61419f53b1fb9595a06d95cc480e35c3`）
- 统计：73 条定理全部证出（73/73），11 条判例全部以 `decide +kernel` 通过（11/11），无不可证项。
- 全包 `lake build --wfail` 退出码：0（3858 个任务）。
- 依赖方式：OrbStack Linux 原生文件系统 `/var/tmp/fm-pre-w4-l1-fm20-lake/packages` 独占只读副本（7.3G，无回指金源符号链接，未挂载只读金源）。

## 核验要点

- 冻结件 `Fm20Frozen.lean`（SHA-256 `3c6c560170b257836035b1282904ef34cedeecd228bb24a5c53bca7959bf5150`）与 `Fm20Witnesses.lean`（SHA-256 `5c8a0573edcbc176af6ca3c7f7bc663e39e7d2154306b90c1394ee433d240289`）均已核对一致。
- 通过 `check_sigs.py` 逐条核对：`CenterBasics.lean` 的 74 条公开声明（1 个辅助定义 `evens` 与 73 条定理）和 `CenterBasicsWitnesses.lean` 的 20 条公开声明（9 个辅助定义与 11 条判例，已删除重复 `evens` 并改为导入 `Chan.Proofs.CenterBasics`）在名称、绑定元与类型上与冻结件逐条一致，零禁用标记。
- 通过 `#print axioms` 核对全部 73 条定理与 11 条判例，仅依赖标准公理（`propext`、`Classical.choice`、`Quot.sound` 或无公理）。
- 本次复用了上一轮草稿 `/Users/silencehan/.t3/worktrees/NewChanlun/proof-fm-w4-fm20-center-47240e252a0353c8/formal_math/Chan/Proofs/CenterBasics.lean` 作为起点，在自有克隆里修复了 4 处编译问题（`extract_succ_eq_append` 语法、`window?_succ_isSome_iff` 的 `dite` 归约、`zone_mapEmb` 与 `zone_dual` 的 `dsimp` 与 `List.map_map` 对齐）并完整重编通过。
