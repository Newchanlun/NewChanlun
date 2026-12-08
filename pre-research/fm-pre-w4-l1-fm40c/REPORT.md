# FM-40c（#2651）证明阶梯第一级交付报告

## 基本信息

- 仓库：Newchanlun/NewChanlun
- 票号：#2651（FM-40c，M16c 三分量接口与不变性）
- 基线提交：10cd29857b1805699638177e05324c6cf152c2e5
- 分支名：proof/fm-w4-fm40c
- 头提交：22a039becba402843be6024780800b88de194b3d
- 冻结件提交：9a68d9f04d03e139ae249fa5e3e6c02ad42b098b
- 任务书提交：ba06a7e188c4fcfa3a74fdfc5297a0ba5ca05d91（SHA-256 核对一致：477e37725dc57c35e2ed1c8ebe80609413fd981d714660ce96b92ec50105a505）
- 工具链：OrbStack Linux（ubuntu arm64）Lean 4.36.0
- 依赖方式：Orb 原生文件系统独占副本（从只读金源 /Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0 拷入 /var/tmp/fm-pre-w4-l1-fm40c/repo/formal_math/.lake/packages，未建 bind 挂载，未从源码编译 Mathlib）
- 全包 `lake build --wfail` 退出码：0（3956 jobs，零警告零错误）

## 磁盘空间基线（开工前 df -h）

- Mac `/`（含 `/System/Volumes/Data`）：容量 926Gi，已用 835Gi，可用 46Gi（95%）
- Mac `/Volumes/AgentStorage`：容量 931Gi，已用 903Gi，可用 28Gi（97%）
- Mac `/Users/silencehan/OrbStack`：容量 115Gi，已用 71Gi，可用 44Gi（62%）
- OrbStack Linux `/dev/vdb1`：拷入依赖前 容量 116G，已用 72G，可用 44G（62%）；拷入 7.3G 依赖后 已用 78G，可用 38G（68%）

## 逐条证明统计（18/18 全部证出）

| 序号 | 定理名 | 结果 | 证明行数 | 第几轮 | 提交 SHA |
| --- | --- | --- | --- | --- | --- |
| 1 | `price_shift_nonrest` | 已证出 | 6 | 2 | d2fd6b191752aa59f5fd00d4d50f28649678578d |
| 2 | `price_posAffine_nonrest` | 已证出 | 5 | 1 | e31f8dd3c021bd64e14b70ab531f2cdbae502aa8 |
| 3 | `price_mirror` | 已证出 | 5 | 1 | badea94c57bdb10b6ddaad3ba1b406ec91ca6637 |
| 4 | `scheduledSpeed_shift` | 已证出 | 11 | 2 | ab80d6f0dcbe96ba566b5b28d6354d114647c64e |
| 5 | `scheduledSpeed_posAffine` | 已证出 | 6 | 1 | 6564a4177c52a34b5f9b654b460d21692c63c809 |
| 6 | `scheduledSpeed_mirror` | 已证出 | 11 | 1 | 5c6a40ec1d589ffc7286bf6effbde65e57c2e2ac |
| 7 | `forceWeaker_strict_implies_nonStrict` | 已证出 | 9 | 1 | a1b395178309c2b4076711713d7a89b11856ca61 |
| 8 | `makesNewExtreme_strictMono` | 已证出 | 10 | 2 | 98083fc5579210721d08b253eee862d44fcc9dff |
| 9 | `progresses_strictMono` | 已证出 | 10 | 1 | 509c5c891cad2f60ea1ff95bfdca2d7cf116ecc4 |
| 10 | `bounds_strictMono` | 已证出 | 1 | 1 | 3067a922cb66e528ede6855a50f6caa110797a40 |
| 11 | `touches_mapEmb` | 已证出 | 3 | 1 | f0202598c0d22b1dfcb280110b389c9151b3a924 |
| 12 | `trendSide_mapEmb` | 已证出 | 12 | 2 | 1354a42e7beb4000fb82d75f39406cb29b2a8fce |
| 13 | `matchesWindow_mapEmb` | 已证出 | 13 | 2 | c72551d1250c7e75c35a09528ec277b5e7e37bde |
| 14 | `dip_readings_all` | 已证出 | 25 | 2 | 6d90dd6af1d60a2b64f0bd2b0b1463ece5721cda |
| 15 | `dip_positiveVariation_gap` | 已证出 | 4 | 1 | db709277938ee2df066126a42006986d489c160f |
| 16 | `dip_jump_in_every_neighborhood` | 已证出 | 9 | 1 | 4611619bbd36583f6feb7321f5363a1b51c04bfc |
| 17 | `impulseIn_posVar_linear_on_common_branch` | 已证出 | 24 | 1 | 4d5528963ec20f900ed8047bfa6e025f54799e2b |
| 18 | `impulsePre_posVar_linear_on_common_branch` | 已证出 | 7 | 1 | 5e11369325139d9faecb317a597131816675b8d3 |

见证文件提交：22a039becba402843be6024780800b88de194b3d（35 条见证与 1 条辅助定理 `hinge_strictMono` 全部通过）。

## 入库文件与一致性核查

- `formal_math/Chan/Proofs/ForceSpecBasics.lean`：629 行。全部 9 个辅助定义与 18 条定理声明（含名字、绑定元次序与显隐、类型、文档串）与冻结件 `Fm40cFrozen.lean` 逐字一致，无新增公开声明，无禁用词，18 条定理仅依赖 `[propext, Classical.choice, Quot.sound]`。
- `formal_math/ChanTest/ForceSpecWitnesses.lean`：334 行。相对冻结件 `Fm40cWitnesses.lean` 仅修改第 3 行：将 `public import Fm40cStmts` 改为 `public import Chan.Proofs.ForceSpecBasics`，其余逐字未动。

## 不可证报告

无未证出定理（0 条）。

## 附加任务（`Fm40cOnlineWitness.lean`）处理说明

未并入 `formal_math/ChanTest/ForceSpecWitnesses.lean`。卡点为命名空间内的定义冲突与陈述锁定的直接矛盾：

1. `ForceSpecWitnesses.lean` 第 172 行已在 `ChanTest.ForceSpecWitnesses` 命名空间内定义 `def hinge (x : ℚ) : ℚ := x + max (x - 3) 0`（折点 3，斜率由 1 变 2）。
2. `Fm40cOnlineWitness.lean` 第 12 行在草稿命名空间 `IndependentOnline` 内定义了同名但不同公式的 `def hinge (x : ℚ) : ℚ := x + 7 * max (x - 10) 0`（折点 10，斜率由 1 变 8），并在 `observed_entry_can_flip_online` 的陈述体内直接引用 `hinge` 断言 `hinge 10 - hinge 9 = 1 ∧ hinge 11 - hinge 10 = 8 ∧ warped = [0,10,6,9,7,18]`。
3. 任务书同时要求：放入同一命名空间 `ChanTest.ForceSpecWitnesses`、`observed_entry_can_flip_online` 陈述一字不改、与已有声明重名的 `hinge` 不重复定义而直接复用已有定义。复用 `ForceSpecWitnesses.hinge` 会导致目标陈述为假（`hinge 10 - hinge 9 = 2`，`hinge 11 - hinge 10 = 2`，`w13aH.map hinge = [0,17,9,15,11,19]`）；若改名 `hingeOnline` 则必须改动定理陈述中的标识符 `hinge`；若在同命名空间重复定义 `hinge` 则 Lean 报重复声明错误。三项要求无法同时满足，按任务书约定不并入。
