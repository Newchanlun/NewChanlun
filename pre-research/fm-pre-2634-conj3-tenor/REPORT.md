# #2634 猜想第三批辛：多级别价位嵌套与大一级结构保护价位报告

## 一、元数据与运行环境

- 仓库：`Newchanlun/NewChanlun`
- 基线 SHA：`71b85f9ff3cfeaf26ff053a489f1ba4845c034c3`（`origin/main`）
- 交付分支：`lab/conj3-tenor`
- 头 SHA：`25821a7f31057af05658b9b25e12786717caf1c1`
- 工具链：Lean 4.36.0（`aarch64-unknown-linux-gnu`，`LEAN_NUM_THREADS=4`，OrbStack 原生文件系统独占依赖副本 `/var/tmp/fm-pre-2634-conj3-tenor/packages`，自只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 复制，7.3 GiB）
- 台账主题：`Tower`（沿用已有主题），来源：`#2634 猜想第三批`；本次新增 41 条（37 条已证定理，4 条已否证命题），台账总数 732 条。

### 启动前磁盘余量（`df -h`）

macOS 宿主：

```
/dev/disk3s5         926Gi    826Gi    55Gi    94%   /System/Volumes/Data
/dev/disk7s1         931Gi    913Gi    19Gi    99%   /Volumes/AgentStorage
OrbStack:/OrbStack   111Gi    58Gi     52Gi    53%   /Users/silencehan/OrbStack
```

OrbStack Linux 内部：

```
/dev/vdb1            111G     59G      53G     53%   /
mac                  932G     913G     19G     99%   /Volumes
```

## 二、前置源码核查：第 1 层粗段区间与方向定义

核查主线 `formal_math/Chan/Defs/Level/Rule.lean`（`BlockRule.coarsen`）、`formal_math/Chan/Defs/Level/Tower.lean`（`Stage.ascend`）与 `formal_math/Chan/Defs/Center/Center.lean`（`zone` 与 `zZone`）：

1. **粗段价格区间取整块极值包络，而非块首尾端点**：对覆盖下层 `[i, j)` 的合法块，`BlockRule.coarsen` 把粗段 `S` 的值域 `S.range` 定义为块内全部下层段 `range` 的凸包 `hullInterval`（即 `[min lo, max hi]`），同时记录 `entry` 为首段入口、`exit` 为末段出口并由 `coarsen_ends_inside` 证明二者落入 `S.range` 内部。
2. **粗段方向仅继承首段方向，不要求相邻交替**：在 `CoarseDirPolicy.firstSegment` 下，`S.dir = xs[i].dir`。下层存在偶数长块时，相邻两第 1 层粗段可同向；下层存在奇数长块时，相邻两第 1 层粗段反向。
3. **中枢的两类包络**：`Center.zone.hull` 为所有覆盖段 `z.cover` 的凸包（全覆盖凸包）；教义波动区间 `[DD, GG]` 为 `Center.zZone.hull`，仅对 `z.zSegs`（`z.cover` 中与成核首段 `z.a` 同向的段）与核 `z.core` 取凸包。`StructuralStopLoss.lean` 中的保护价位 `GG` 即 `z.zZone.hull.hi`，`DD` 即 `z.zZone.hull.lo`。

## 三、证伪做法、范围与读数总表

证伪与读数工具位于 `formal_lab/ChanLabTools/TowerTenor.lean`（不入台账），规则固定为 `R := carryNineRule CarryNineParams.default`，粗化方向策略为 `CoarseDirPolicy.firstSegment`：

1. **3 至 8 段全量稠密序型穷举**：共 250,688 条（`n = 3..8` 分别为 22、102、562、3,618、26,586、219,798 条），第 1 层段数达到 3 的序列数为 0。
2. **9 段完备排空**：由已证定理 `ChanLab.Tower.walkRow_length_le_two_of_le_nine` 对任意长度不超过 9 的段列严格证明 `walkRow` 长度至多为 2，第 1 层段数不可能达到 3，故 9 段及以内无任何第 1 层中枢。
3. **10 段完备三块前件剪枝全量穷举**：在 `n = 10` 上，由最小块长 3 及末块无后续脱核段时长度至少 6（`carryClass_at_end_len_ge_six`）可知，产出 3 个第 0 层块的唯一可能切分是 `[3, 6, 9]`，即 0..3、3..6、6..9 均三段成核并在紧后段脱核。据此剪枝枚举全部 64,158 条满足前件的 10 段稠密序型（38 秒，零遗漏）。
4. **12 至 17 段随机样本（种子 `26340301`，每长度 5,000 条）**：覆盖 T1、T2 与 T3 初次出现窗口。
5. **15、17、22 段独立随机样本（各 5,000 条，种子分别为 `26340315`、`26340317`、`26340322`）与 26 段补充样本（2,000 条，种子 `26340326`）**：用于 T2 价位关系与 T3 两层止损嵌套组合读数。

### 表 1：T1 区间嵌套扫描读数

| 样本范围与种子 | 序列数 | `L1段数>=3` | 第 1 层中枢数 | 块首枢配对 / `zZone` 失败 | 全块内配对 / `zZone` 失败 | 任意 L0 配对 / `zZone` 失败 | `zone` 失败 | 同向块检验 / 失败 | 全同向中枢检验 / 失败 | 规范首块中枢 / 失败 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 穷举 `n=3..8` | 250,688 | 0 | 0 | 0 / 0 | 0 / 0 | 0 / 0 | 0 | 0 / 0 | 0 / 0 | 0 / 0 |
| 穷举 `n=10` 完备前件 | 64,158 | 64,158 | 64,104 | 192,312 / 14,504 | 192,312 / 14,504 | 448,728 / 72,520 | 0 | 128,208 / 0 | 0 / 0 | 0 / 0 |
| 随机 `n=12` (`26340301`) | 5,000 | 46 | 31 | 93 / 13 | 138 / 15 | 274 / 47 | 0 | 60 / 0 | 0 / 0 | 0 / 0 |
| 随机 `n=13` (`26340301`) | 5,000 | 69 | 39 | 118 / 12 | 234 / 17 | 413 / 59 | 0 | 77 / 0 | 8 / 0 | 0 / 0 |
| 随机 `n=14` (`26340301`) | 5,000 | 88 | 50 | 151 / 13 | 458 / 48 | 774 / 100 | 0 | 100 / 0 | 6 / 0 | 0 / 0 |
| 随机 `n=15` (`26340301`) | 5,000 | 165 | 117 | 357 / 46 | 1,464 / 229 | 2,478 / 483 | 0 | 228 / 0 | 14 / 0 | 2 / 1 |
| 随机 `n=16` (`26340301`) | 5,000 | 259 | 186 | 565 / 82 | 3,243 / 539 | 5,611 / 1,146 | 0 | 361 / 0 | 203 / 0 | 1 / 1 |
| 随机 `n=17` (`26340301`) | 5,000 | 428 | 319 | 967 / 168 | 6,238 / 1,305 | 10,944 / 2,547 | 0 | 590 / 0 | 238 / 0 | 4 / 0 |
| 随机 `n=15` (`26340315`) | 5,000 | 147 | 99 | 300 / 36 | 1,489 / 161 | 2,296 / 387 | 0 | 191 / 0 | 8 / 0 | 1 / 1 |
| 随机 `n=17` (`26340317`) | 5,000 | 475 | 369 | 1,128 / 185 | 6,750 / 1,327 | 11,822 / 2,609 | 0 | 704 / 0 | 457 / 0 | 5 / 2 |
| 随机 `n=22` (`26340322`) | 5,000 | 1,878 | 1,651 | 5,053 / 948 | 55,012 / 11,346 | 104,027 / 25,616 | 0 | 3,182 / 0 | 7,601 / 0 | 52 / 24 |

### 表 2：T2 `GG₁` 与 `GG₀` 大小关系及底层保护检验读数

四种 `GG₀` 口径：A1 为第 0 层最后已定块（`row0.dropLast` 末块）前枢；A2 为按 10 段延迟冻结（`c + 10 <= L`）的最后一块前枢；A3 为第 1 层前枢 `z1` 覆盖的最后一块（第 `j1 - 1` 块）前枢；A4 为当前完整 `row0` 末块前枢。

| 样本与种子 | `L1` 向上离开前件数 | A1 (`>` / `=` / `<`) | A2 (`>` / `=` / `<`) | A3 (`>` / `=` / `<`；同向`<`) | A4 (`>` / `=` / `<`) | 底层严格 `> GG₁` 检验 / 失败 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `n=15` (`26340301`) | 2 | 0 / 1 / 1 | 1 / 1 / 0 | 0 / 1 / 1 (0) | 0 / 0 / 2 | 0 / 0 |
| `n=17` (`26340301`) | 7 | 0 / 7 / 0 | 7 / 0 / 0 | 0 / 7 / 0 (0) | 0 / 0 / 7 | 4 / 0 |
| `n=15` (`26340315`) | 0 | 0 / 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 (0) | 0 / 0 / 0 | 0 / 0 |
| `n=17` (`26340317`) | 11 | 3 / 8 / 0 | 10 / 1 / 0 | 3 / 8 / 0 (0) | 0 / 4 / 7 | 7 / 0 |
| `n=22` (`26340322`) | 60 | 12 / 30 / 18 | 49 / 11 / 0 | 12 / 35 / 13 (0) | 3 / 7 / 50 | 33 / 0 |
| `n=26` (`26340326`, x2000) | 123 | 45 / 45 / 33 | 93 / 28 / 2 | 48 / 47 / 28 (0) | 6 / 16 / 101 | 81 / 0 |

### 表 3：T3 两层向上离开的嵌套止损组合读数（15、17、22 段各 5,000 条 + 26 段 2,000 条）

口径 `L0-settled` 取 `row0.dropLast` 末块（已定块）且向上离开；口径 `L0-last` 取完整 `row0` 末块且向上离开。`L0H` 表示从 `j₀` 起所有底层段严格高于 `GG₀`；`L1H` 表示从 `q₁` 起所有底层段严格高于 `GG₁`。

| 样本与种子 | 口径 | 命中数 | `GG₁>=GG₀` / `GG₁<GG₀` | 双成立 (`L0H∧L1H`) | `L0` 失效且 `L1` 成立 | `L0` 成立且 `L1` 失效 | 双失效 (`L0F∧L1F`) | 安全条件 (`GG₁<=GG₀ ∧ j₀<=q₁ ∧ L0H`) 下 L1 改写 |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `n=15` (`26340315`) | `L0-settled` | 0 | 0 / 0 | 0 | 0 | 0 | 0 | 0 |
| `n=15` (`26340315`) | `L0-last` | 0 | 0 / 0 | 0 | 0 | 0 | 0 | 0 |
| `n=17` (`26340317`) | `L0-settled` | 7 | 7 / 0 | 0 | 0 | 2 | 5 | 0 |
| `n=17` (`26340317`) | `L0-last` | 4 | 0 / 4 | 0 | 0 | 0 | 4 | 0 |
| `n=22` (`26340322`) | `L0-settled` | 33 | 24 / 9 | 0 | 3 | 0 | 30 | 0 |
| `n=22` (`26340322`) | `L0-last` | 19 | 0 / 19 | 2 | 0 | 5 | 12 | 0 |
| `n=26` (`26340326`, x2000) | `L0-settled` | 64 | 51 / 13 | 7 | 6 | 20 | 31 | 0 |
| `n=26` (`26340326`, x2000) | `L0-last` | 44 | 5 / 39 | 0 | 13 | 1 | 30 | 0 |

注：在 `genRandomZigzag` 随机游走模型下，`n <= 26` 内第 1 层后枢成核并完成途径二改写属稀有尾事件（样本中 `L1Rew = 0`），因此对 T2 锐度与 T3 改写组合我们进一步通过解析构造得到 22 至 23 段最小内核反例并由 Lean 内核（`decide +kernel`）直接证实。

## 四、各猜想精确结论、反例、定理与操盘读法

### T1：区间嵌套

- **结论**：原陈述（按教义波动区间 `z1.zZone.hull = [DD₁, GG₁]`）**已否证**；修正后的三条精确正面条件**已证出**。
- **被否证陈述与绝对最短反例**：
  - 已否证条目：`ChanLab.Tower.Layer1ZZoneNestsLower`（`ChanLab/Refuted/Tower/Layer1ZZoneNestsLower.lean`，证明 `Layer1ZZoneNestsLower_refuted`）。
  - 10 段绝对最短反例 `tenorNestingMin10`：`[0, 1, 0, 3, 2, 4, 0, 1, 0, 3, 2]`（`tenorNestingMin10_kernel`）。由 `walkRow_length_le_two_of_le_nine` 知 9 段及以内第 1 层至多 2 段，10 段为绝对最短长度。
  - **缠论读法**：第 0 层规范行为 `[3, 6, 9]`，粗化出 3 条第 1 层段 `S₀ = (up, [0, 3])`、`S₁ = (down, [0, 4])`、`S₂ = (up, [0, 3])`。因 `S₁` 与 `S₀` 反向，主线教义外缘 `z1.zZone` 只对同向段 `z1.zSegs = [S₀, S₂]` 取凸包，得到 `[DD₁, GG₁] = [0, 3]`；但落在时间范围 `[0, 9)` 内的块 1 中枢 `z0[3..6]` 的教义波动区间为 `[DD₀, GG₀] = [0, 4]`，`GG₀ = 4 > 3 = GG₁`，突破了第 1 层 `[DD₁, GG₁]`。
  - 另附 13 段规范行首块加强反例 `tenorNestingCanon13`（`[0, 2, 0, 6, 4, 12, 0, 2, 0, 10, 9, 10, 7, 8]`，`row1 = [3]`），说明即便限定 `z1` 是第 1 层规范行正式首块前枢，该现象仍在理论最短长度 13 段发生。
- **正面成立条件与定理**（`ChanLab/Proved/Tower/TenorNesting.lean`，对任意线性序 `P : Type u`、任意 `Stage.ascend` 相邻两层、任意一般段列成立，无需 `Zigzag`）：
  1. `stage_ascend_zone_contains_lower_center` / `stage_ascend_zone_contains_lower_zZone`：改取上层中枢的全覆盖凸包 `z1.zone.hull`，则无条件包含落在其时间范围内的每个下层中枢的 `z0.zone.hull` 与教义波动区间 `z0.zZone.hull`（包括跨块下层中枢）。
  2. `stage_ascend_zZone_contains_sameDir_block_center`：保持教义波动区间 `z1.zZone.hull = [DD₁, GG₁]`，只要下层中枢 `z0` 落在 `z1` 覆盖的某条与 `z1.a` 同向的粗段对应块内，则 `z1.zZone.hull` 必然包含 `z0.zone.hull` 与 `z0.zZone.hull`。
  3. `stage_ascend_zZone_contains_all_of_all_sameDir`：若 `z1` 覆盖的全部上层段均与 `z1.a` 同向，则 `z1.zZone.hull = z1.zone.hull`，无条件包含该时间范围内所有下层中枢。
- **对操盘意味着什么**：
  - 依据 `Layer1ZZoneNestsLower_refuted`（覆盖任意第 1 层中枢静态窗口）与 `stage_ascend_zone_contains_lower_center`（覆盖任意两相邻层的单中枢窗口），算法只保证第 1 层中枢的全覆盖极值区间 `zone` 包住内部所有小级别中枢，不保证教义外缘 `zZone`（`[DD₁, GG₁]`）包住反向大粗段内部的小级别中枢。
  - 依据 `stage_ascend_zZone_contains_sameDir_block_center`（覆盖同向粗段对应的单块），若操盘手把大级别 `[DD₁, GG₁]` 当作内部全部小级别中枢的价格包络，只在与大中枢首段同向的粗段内有严格保证；遇到反向粗段时，内部小级别中枢的极值可合法超出 `[DD₁, GG₁]` 而不破坏大中枢定义。

### T2：大一级的结构保护价位

- **结论**：
  - 第一半（`GG₁ ≥ GG₀` 猜想）：**已否证**；在全向一般情形下 `GG₁` 与 `GG₀` 无固定偏序（可大可小），同向块修正条件**已证出**。
  - 第二半（底层价格保护翻写与精确起算下标）：**已证出**（含一般段列前缀版、向上与向下对偶、`Zigzag` 无需冻结第 `j₁` 块版、`Zigzag` 最紧底层端点版），且价位（严格高于 `GG₁`）与起点（`p_{q₁+1}`）的锐度反例均**已入库否证或内核证实**。
- **被否证陈述与反例**：
  - `ChanLab.Tower.Layer1GGGeSettledL0GG`（`ChanLab/Refuted/Tower/Layer1GGGeSettledL0GG.lean`）：15 段反例 `tenorGG1LtGG0_15`（`[16, 17, 12, 14, 8, 10, 9, 16, 15, 23, 19, 26, 24, 25, 17, 18]`）上，第 0 层规范行 `[4, 7, 11, 14]`，第 1 层首切点 `[3]` 向上离开，`GG₁ = 17`，而第 0 层最后已定块（块 2 `[7, 11)`，同时也是 `z1` 覆盖末块且向上离开）的前枢 `GG₀ = 26 > 17 = GG₁`。成因是块 2 与 `z1.a` 反向，被排除出 `z1.zSegs`。对照见证 `tenorGG1GtGG0_15` 则同时给出最后已定块 `GG₁ = 18 > 11 = GG₀` 与未定末块 `GG₁ = 18 < 25 = GG₀`。
  - `ChanLab.Tower.Layer1StopWeakGeGG`（`ChanLab/Refuted/Tower/Layer1StopWeakGeGG.lean`）：22 段反例 `tenorStopGeGG1_22` 及其 16 段前缀 `tenorStopGeGG1_16`，从 `q₁ = 12` 起全部底层段满足 `≥ 24 = GG₁`（仅触及 `GG₁`），第 1 层首切点即由 `4` 改写为 `7`。
  - 起点锐度见证 `tenorStopSkipQ1_23`（23 段，17 段前缀 `tenorStopSkipQ1_17`）：仅 `p_{q₁+1} = 24 = GG₁`，跳过 `p_{q₁+1}` 后从 `p_{q₁+2}` 起全部底层端点严格高于 `24 = GG₁`，第 1 层首切点仍由 `4` 改写为 `7`。
- **正面定理**（`ChanLab/Proved/Tower/TenorStopLoss.lean` 与 `TenorNesting.lean`）：
  1. `layer1_GG_ge_lower_GG_of_sameDir_block`：当第 0 层块位于 `z1` 覆盖的与 `z1.a` 同向的第 1 层粗段内时，必有 `GG₀ ≤ GG₁`（对任意线性序与一般段列成立）。
  2. `layer1_structural_stop_up_base_segs` / `layer1_structural_stop_down_base_segs`：对任意前缀稳定的上层 `upF <+: upY`（任意层深 `k`、任意起点 `i` 与历史 `past`，一般段列无需 `Zigzag`），记 `q = upF.raw[j₁]`，只要从底层下标 `q` 起全部底层段严格高于 `GG₁`（或严格低于 `DD₁`），第 1 层唯一占优首块尾恒为 `j₁` 且对应底层边界恒为 `q`。
  3. `zigzag_layer1_structural_stop_up_base_segs`：在 `Zigzag P` 上，直接对第 0 层完整规范行粗化出的 `upX`、`upY` 成立，**不需要第 `j₁` 块自身已冻结**（只需 `upX.items[j₁]` 存在，借非末块冻结定理自动锁定前 `j₁` 块与边界 `q`），从底层下标 `q` 起全部底层段严格高于 `GG₁` 即保证第 1 层首切点恒为 `(j₁, q)`。
  4. `zigzag_layer1_structural_stop_up_endpoints`：在 `Zigzag P` 且第 1 层向上离开（`z1.leavesUp lv1`）时，无需约束 `p_q`（第 `q` 段起点），**仅需从第 `q` 段终点 `ys[q].zigEnd`（即底层端点 `p_{q+1}`）起**的全部底层端点严格高于 `GG₁`，第 1 层首切点与底层边界 `q` 即在任意延长下不变。结合 `tenorStopSkipQ1_23_kernel`，`p_{q+1}` 是精确最紧的底层端点起算下标。
- **对操盘意味着什么**：
  - 依据 `Layer1GGGeSettledL0GG_refuted`（覆盖第 1 层首块与第 0 层最后已定块）与 `tenorGG1GtGG0_15_kernel`，算法不保证长周期向上保护位 `GG₁` 恒高于或恒低于短周期保护位 `GG₀`：进入高位离开段后 `GG₀` 常上移至 `GG₁` 之上，而反向块内 `GG₀` 也可超过 `GG₁`，止损远近必须按当期两数实值比较，不能预设固定大小关系。
  - 依据 `zigzag_layer1_structural_stop_up_endpoints`（管第 1 层首块切点在任意 `Zigzag` 延拓下的单步不变性，覆盖未冻结末块情形）与 `Layer1StopWeakGeGG_refuted`，只要底层从大一级离开块首段的终点 `p_{q₁+1}` 起全部已完成段终点严格守在 `GG₁` 之上，算法严格保证第 1 层首切点（含其底层位置 `q₁`）永不改写；仅守住不低于 `GG₁` 或漏看 `p_{q₁+1}` 均无此保证。

### T3：两层止损的嵌套读法

- **结论**：原陈述（不会出现「第 1 层切点被改写而第 0 层最后已定切点不变且从未触及 `GG₀`」）**已否证**；两类非对称保护情形的精确刻画与安全嵌套修正定理**已证出**。
- **被否证陈述与双机制反例**：
  - 已否证条目：`ChanLab.Tower.Layer1RewriteRequiresL0TouchGG`（`ChanLab/Refuted/Tower/Layer1RewriteRequiresL0TouchGG.lean`，由 `Layer1RewriteRequiresL0TouchGG_refuted` 否证）。
  - **机制一（价位倒挂 `GG₀ < GG₁`）23 段反例** `tenorT3BadMech1_23`（20 段前缀 `tenorT3BadMech1_20`）：第 0 层规范行 `[3, 6, 9, 12, 16, 19]` 延长为 `[3, 6, 9, 12, 16, 19, 22]`，最后已定块 `[12, 16)` 向上离开且切点 `16` 不变、`GG₀ = 12`；第 1 层 `z1[0..4]` 向上离开（`q₁ = 12`）、`GG₁ = 20`。从 `16` 起全部底层段低点位于 `[13, 18]`，严格高于 `GG₀ = 12`（从未触及 `GG₀`），却落入 `(12, 20)` 夹层触发第 1 层途径二扩张，使第 1 层首切点由 `4` 改写为 `7`。
  - **机制二（时间错位 `q₁ < j₀`，即使 `GG₁ ≤ GG₀`）23 段反例** `tenorT3BadMech2_23`（20 段前缀 `tenorT3BadMech2_20`）：最后已定块 `[12, 16)` 向上离开且切点 `16` 不变、`GG₀ = 14`，第 1 层 `z1[0..4]` 的 `GG₁ = 12 ≤ 14 = GG₀`，且从 `16` 起全部底层段严格高于 `14`（同时严格高于 `GG₁ = 12`）；但因 `[12, 16)` 块位于 `[q₁, j₀) = [12, 16)` 且其内部曾回踩至 `8 ≤ 12 = GG₁`，后续高位新块与之成核扩张，第 1 层首切点仍由 `4` 改写为 `7`。
- **正面刻画与修正定理**（`ChanLab/Proved/Tower/TenorStopLoss.lean`）：
  1. `tenor_l0_fail_l1_hold_implies_gg1_lt_gg0`：当 `q₁ ≤ j₀` 时，「第 0 层保护失效（触及 `GG₀`）而第 1 层保护仍成立」必然蕴含 `GG₁ < GG₀`（价格回撤落入 `(GG₁, GG₀]` 夹层，短周期被扫而长周期安然无恙）。
  2. `tenor_l0_hold_l1_fail_dichotomy`：「第 1 层保护失效（触及 `GG₁`）而第 0 层保护仍成立」精确分为两类：要么触及 `GG₁` 发生在 `[q₁, j₀)` 时间错位区内，要么存在价位倒挂 `GG₀ < GG₁`。
  3. `zigzag_tenor_no_l1_rewrite_of_l0_hold_and_nested`：在 `Zigzag P` 上，当**同时**满足价位正序（`GG₁ ≤ GG₀`）与时间覆盖（`j₀ ≤ q₁`）时，从 `j₀` 起底层价格从未触及 `GG₀` 即严格保证第 1 层首切点与底层边界 `q₁` 永不改写。机制一与机制二反例说明两个条件缺一不可。
- **对操盘意味着什么**：
  - 依据 `Layer1RewriteRequiresL0TouchGG_refuted` 与 `tenorT3BadMech2_23_kernel`（覆盖第 1 层首块与第 0 层最后已定块的前缀延拓），短周期止损位 `GG₀` 未被触及且短周期最后已定切点不变，并不能自动保证长周期首切点不改写：一旦出现长周期 `GG₁` 高于 `GG₀`，或长周期离开后在当前短周期块结束前就已经回踩过 `GG₁`，后续即便一路守在 `GG₀` 之上，大级别结构仍可能被扩张改写。
  - 依据 `tenor_l0_fail_l1_hold_implies_gg1_lt_gg0`（刻画两层保护区间关系）与 `zigzag_tenor_no_l1_rewrite_of_l0_hold_and_nested`（管第 1 层首块在任意 `Zigzag` 延拓下的单步不变性），只有同时核实 `GG₁ ≤ GG₀` 且从大级别切点 `q₁` 起全段均守在 `GG₁` 之上时，短周期与长周期止损才构成严格嵌套关系（此时若回撤落入 `(GG₁, GG₀]`，短周期先失效而长周期首切点仍受算法锁定）。

## 五、推送前自查命令与结果

| 检查项 | 命令 | 退出码 | 关键输出 |
| :--- | :--- | ---: | :--- |
| 研究库严格构建 | `cd formal_lab && LEAN_NUM_THREADS=4 lake build --wfail ChanLab ChanLabTools` | `0` | `Build completed successfully (2242 jobs).` |
| 台账审核与核验 | `LEAN_NUM_THREADS=4 python3 -I formal_lab/tools/lab.py admit --check` | `0` | `LAB GREEN OK 732` |
| 主线预检门 | `git cat-file blob HEAD:.github/workflows/formal-math.yml >/dev/null && python3 -I formal_math/verification/precheck/precheck.py "$PWD" 71b85f9ff3cfeaf26ff053a489f1ba4845c034c3 25821a7f31057af05658b9b25e12786717caf1c1 lab/conj3-tenor` | `0` | `PRECHECK GREEN OK 25821a7f31057af05658b9b25e12786717caf1c1 role=-` |
| 主线无重编验证 | `cd formal_math && LEAN_NUM_THREADS=4 lake build --wfail` | `0` | `Replayed Chan.Smoke`；`Build completed successfully (4004 jobs).` |
| 公理核验 | `cd formal_lab && lake env lean /var/tmp/fm-pre-2634-conj3-tenor/check_axioms.lean` | `0` | 全部 41 条新定理与 `_refuted` 定理仅依赖 `propext`、`Classical.choice`、`Quot.sound` 的子集 |
| 改动范围核验 | `git status --short && git diff --numstat formal_lab/ledger.jsonl` | `0` | 仅新增 8 个文件，台账 `41 0`（严格只增行） |

## 六、观察

1. **最紧底层端点起点 `p_{q₁+1}` 的隐蔽机制**：初看之下，当第 1 层离开块 `up[j₁]` 的首段 `ys[q₁]` 为向上段时，其起点 `p_{q₁}` 可低于等于 `GG₁`，似乎会导致保护失效。但形式化证明揭示：一旦 `ys[q₁].dir = .up`，由 `CoarseDirPolicy.firstSegment` 得 `up[j₁].dir = .up`，恰好排除了 `k = j₁ - 1` 处向上第三类买点（要求回试段 `back.dir = .down`）与向下第三类卖点（与向上离开矛盾），迫使任何第三类离开只能落于 `k = j₁`、后枢只能从 `j₁ + 1` 起算，从而跳过 `p_{q₁}` 仍绝对安全；而 23 段反例 `tenorStopSkipQ1_23` 表明再跳过 `p_{q₁+1}` 则立刻失效。
2. **非末块冻结定理对第 1 层的免冻结红利**：借助 `walkRow_dropLast_prefix_zigzag`，只要第 `j₁` 个第 1 层粗段已经出现（即第 0 层至少切出 `j₁ + 1` 块），第 `j₁` 块之前全部第 0 层切点与边界 `q₁` 已经自动冻结，因此 `zigzag_layer1_structural_stop_up_base_segs` 与 `zigzag_layer1_structural_stop_up_endpoints` 无需等待第 `j₁` 块本身冻结（即使该末块在后续延长中被改写拉长，第 1 层首切点仍锁死在 `(j₁, q₁)`）。
3. **随机游走模型与稀有结构尾事件**：在 `genRandomZigzag` 随机样本中，`n <= 26` 内第 1 层向上离开已多次出现，但第 1 层途径二改写出现频次极低（0 次），需要结合解析构造与内核判例（`decide +kernel`）才能捕获精确最短反例；这也说明在更高层级的证伪工作中，纯无偏随机抽样只能作为统计读数，不能替代结构化反例构造。
4. **公理与台账策略**：`lab.py admit` 要求 `ChanLab/` 内所有环境定理（含 `private theorem`）全部入台账，故将 9 条内部辅助引理改为公开 `theorem` 并以规范命名入账，避免台账出现 `_private.*` 内部名。
