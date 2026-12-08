# #2634 级别塔属性接进出题工具：实现与读数报告

## 基本信息

- 仓库：`Newchanlun/NewChanlun`
- 分支：`lab/tower-mine`（已推送至 `origin`，未开 PR，未改动任何 issue 或 PR）
- 基线 SHA：`85116cdac6f24c2e9e1516e1834097f9758e5dbf`
- 头 SHA：`a1abaa8656015849de3217e84c4693fb64334ed3`
- 改动文件（仅限白名单范围）：
  - 新增 `formal_lab/ChanLab/Proved/Tower/RowInvariance.lean`
  - 新增 `formal_lab/tools/smallmodel/tower.json`
  - 更新 `formal_lab/ledger.jsonl`（仅新增 12 行，台账总数 271 增至 283）
  - 更新 `formal_lab/tools/sm.py`、`formal_lab/tools/sm_mine.py`
  - 更新 `formal_lab/ChanLabTools/MineProbe.lean`、`formal_lab/ChanLabTools/SmallModel.lean`
  - 更新 `formal_lab/README.md`

## 初始磁盘余量（`df -h`）

宿主机 Mac：

```text
Filesystem            Size    Used   Avail Capacity Mounted on
/dev/disk3s5         926Gi   824Gi    58Gi      94% /System/Volumes/Data
/dev/disk7s1         931Gi   909Gi    23Gi      98% /Volumes/AgentStorage
OrbStack:/OrbStack   113Gi    58Gi    55Gi      52% /Users/silencehan/OrbStack
```

OrbStack Linux（`/var/tmp` 所在原生文件系统）：

```text
Filesystem      Size  Used Avail Use% Mounted on
/dev/vdb1       113G   58G   55G  52% /
```

## 做法

### 1. 工具：`sm.py mine` 支持研究库导入与多局部属性文件

- `formal_lab/tools/sm.py`：给 `mine` 子命令新增可重复的 `--import <模块全名>`（与 `table`、`falsify`、`separate` 同名同义），作用到对象表生成、`Candidates.lean` 文件头及探针三处；将 `--local` 改为可重复，多个属性文件按给出顺序拼接，默认不传时仍使用 `formal_lab/tools/smallmodel/local.json`。
- `formal_lab/tools/sm_mine.py`：`load_local` 支持单个路径或路径序列，跨文件共享名称去重集合，遇重名属性报错，对偶配对在拼接后的全表上核对。新增可选字段 `"universe"`（合法值为 `"u"` 或 `0`，省略默认 `"u"`）；渲染 Lean 命题时，凡参与命题的任一属性标有 `"universe": 0`，命题以 `∀ {P : Type}` 渲染，其余保持 `∀ {P : Type u}`。
- `formal_lab/ChanLabTools/MineProbe.lean`：修改 `attempt`、`classify`、`classifyTimed`，通过 `targetOf` 读取目标声明在环境中的实际 `levelParams`（`[`u]` 或 `[]`）再实例化与送内核校验，无缝兼容 `Type u` 与 `Type 0` 两类候选陈述。
- `formal_lab/ChanLabTools/SmallModel.lean` 与 `sm.py` 的 `object_table`：
  - 不传新选项且长度在 3..6 时行为与基线逐字节一致；经与基线提交 `85116cdac6f24c2e9e1516e1834097f9758e5dbf` 在 `--len 3..5` 上逐字节实测对拍，`objects.tsv`、`always.json`、`classes.json`、`Candidates.lean`、`candidates.jsonl` 均逐字节相同，`basis.jsonl` 去除 `probe_ms` 后逐行相同。
  - 针对大长度（`n ≥ 7`），新增 `visitZigzagRange`、`writeLocalMaskRange` 与 `writeLocalMaskRangeIO`，按首价位连续区间拆分为最多 4 个分片并行求值后按字典序合流（不超 4 进程上限）。
  - 针对 `ChanLab.Proved.Tower.RowInvariance` 已严格证明保序不变且源码不读 `Seg.source` 的三条主线规则（默认九段、无上限、0 级同级别）的 `walkRow` / `confirmedRow` 窗口首元调用，同位置重复项经 `let` 共享求值，且在大长度（`n ≥ 7`）按切片稠密排名编码 `denseSliceCode`（4 bit 每价位打包为自然数）经 `memoTower` 做进程内惰性记忆化。已在 3..7 段全量（7,203,655 字节）上与无记忆化版本做 `cmp` 逐字节对拍，确认零字节差异，从而使 `--len 3..9` 全量出题在 42 分钟内顺利完成。

### 2. 保序不变背书：`ChanLab/Proved/Tower/RowInvariance.lean`

新建 `formal_lab/ChanLab/Proved/Tower/RowInvariance.lean`，共证明并入账 12 条定理（`topic` 均为 `Tower`，`source` 均为 `#2634 塔属性出题`）：

1. `ChanLab.Tower.confirmedWalk_map_invariant`：当规则的 `rank` 与 `confirmed` 在变换 `ϕ` 下同时不变时，`confirmedWalk` 不变。
2. `ChanLab.Tower.walkRow_mapEmb`、`confirmedWalk_mapEmb`、`confirmedRow_mapEmb`：满足主线 `InterfaceLaws` 的规则，三者在严格保序嵌入 `Seg.mapEmb` 下不变。
3. 三条规则各自的无前提推论（6 条）：`walkRow_carry_default_mapEmb`、`walkRow_nocap_mapEmb`（`Type 0`）、`walkRow_sameLevel_zero_mapEmb`、`confirmedRow_carry_default_mapEmb`、`confirmedRow_nocap_mapEmb`（`Type 0`）、`confirmedRow_sameLevel_zero_mapEmb`。
4. 两条跨规则合取无前提推论（2 条）：`walkRow_carry_nocap_mapEmb`（`Type 0`）与 `walkRow_carry_sameLevel_zero_mapEmb`，使跨规则一致属性的 `backed_by` 完整覆盖等式两侧规则。

全部 12 条定理经 `#print axioms` 核验仅依赖 `[propext, Quot.sound]` 或 `[propext, Classical.choice, Quot.sound]`。

### 3. 塔属性表：`formal_lab/tools/smallmodel/tower.json`（共 24 项）

设计预算与取舍理由：

- 所有属性均以 `fun xs i => decide (…)` 书写，只读 `(xs.drop i).take w` 或 `(xs.drop i).take (w + 1)`，最大窗口 `w = 8`，`span` 如实声明为 `[0, w]` 或 `[0, w + 1]`，镜像不变（`dual` 取自身），全部 24 项均由 `RowInvariance.lean` 的无前提推论背书。
- 窗口选取理由：默认九段规则最短 4 段成块（`w = 4`）、6 段首次出现未确认块被 7 段途径二升级改写（`w = 6` 与 `6→7`）、7 段首次出现已确认升级块（`w = 7` 与 `7→8`）、8 段覆盖前导 1 段或 8 段升级确认（`w = 8`）；无上限规则在共端折线上最短 5 段成块（`w = 5`），在 `w = 5, 6, 7` 上与九段对齐比较；0 级同级别规则只看前 3 段，设 `w = 6` 与 `6→7` 既可复现与 `Seed+0` 的等价，也可验证 `Same0StableW6+0` 恒真进入 `always.json`。
- 相等口径：所有「窗口加长一段第一块不变」（`*StableW*`）与「跨规则一致」（`*Eq*`）属性均采用 `.head? = .head?`，即两边均无块也算相等；这样 `CarryConfW7+0 → CarryStableW7+0`、`NoCapHasW5+0 → NoCapStableW5+0`、`NoCapHasW6+0 → NoCapStableW6+0` 均为非平凡蕴含，而 `Same0StableW6+0` 恒真进入 `always.json`，同时也能区分「无块保持无块」与「已有第一块仍不改写」。
- 宇宙处理：`noCapRule` 定义在 `Type 0` 上，凡涉及它的 8 个属性标有 `"universe": 0`，涉及这些属性的候选自动渲染为 `∀ {P : Type}`，其余 16 个属性及 `local.json` 保持宇宙多态 `∀ {P : Type u}`。

| 序号 | 属性名 | 类别 | 规则 | 窗口 `span` | 宇宙 | 背书定理 | 含义 |
|---:|---|---|---|---|---|---|---|
| 1 | `CarryHasW4+0` | 第一块存在 | 默认九段 | `[0, 4]` | `Type u` | `walkRow_carry_default_mapEmb` | 默认九段规则在位置 i 起的 4 段窗口上存在第一块。 |
| 2 | `CarryHasW6+0` | 第一块存在 | 默认九段 | `[0, 6]` | `Type u` | `walkRow_carry_default_mapEmb` | 默认九段规则在位置 i 起的 6 段窗口上存在第一块。 |
| 3 | `CarryHasW7+0` | 第一块存在 | 默认九段 | `[0, 7]` | `Type u` | `walkRow_carry_default_mapEmb` | 默认九段规则在位置 i 起的 7 段窗口上存在第一块。 |
| 4 | `CarryLen3W6+0` | 第一块块长 | 默认九段 | `[0, 6]` | `Type u` | `walkRow_carry_default_mapEmb` | 默认九段规则在位置 i 起的 6 段窗口上第一块长度为 3 段。 |
| 5 | `CarryLen5W6+0` | 第一块块长 | 默认九段 | `[0, 6]` | `Type u` | `walkRow_carry_default_mapEmb` | 默认九段规则在位置 i 起的 6 段窗口上第一块长度为 5 段。 |
| 6 | `CarryLen3W7+0` | 第一块块长 | 默认九段 | `[0, 7]` | `Type u` | `walkRow_carry_default_mapEmb` | 默认九段规则在位置 i 起的 7 段窗口上第一块长度为 3 段。 |
| 7 | `CarryLen5W7+0` | 第一块块长 | 默认九段 | `[0, 7]` | `Type u` | `walkRow_carry_default_mapEmb` | 默认九段规则在位置 i 起的 7 段窗口上第一块长度为 5 段。 |
| 8 | `CarryConfW7+0` | 第一块已确认 | 默认九段 | `[0, 7]` | `Type u` | `confirmedRow_carry_default_mapEmb` | 默认九段规则在位置 i 起的 7 段窗口上第一块已确认。 |
| 9 | `CarryConfW8+0` | 第一块已确认 | 默认九段 | `[0, 8]` | `Type u` | `confirmedRow_carry_default_mapEmb` | 默认九段规则在位置 i 起的 8 段窗口上第一块已确认。 |
| 10 | `CarryStableW4+0` | 加长一段不变 | 默认九段 | `[0, 5]` | `Type u` | `walkRow_carry_default_mapEmb` | 默认九段规则在 4 段与 5 段窗口上第一块相同（均无块也算相等）。 |
| 11 | `CarryStableW5+0` | 加长一段不变 | 默认九段 | `[0, 6]` | `Type u` | `walkRow_carry_default_mapEmb` | 默认九段规则在 5 段与 6 段窗口上第一块相同（均无块也算相等）。 |
| 12 | `CarryStableW6+0` | 加长一段不变 | 默认九段 | `[0, 7]` | `Type u` | `walkRow_carry_default_mapEmb` | 默认九段规则在 6 段与 7 段窗口上第一块相同（均无块也算相等）。 |
| 13 | `CarryStableW7+0` | 加长一段不变 | 默认九段 | `[0, 8]` | `Type u` | `walkRow_carry_default_mapEmb` | 默认九段规则在 7 段与 8 段窗口上第一块相同（均无块也算相等）。 |
| 14 | `NoCapHasW5+0` | 第一块存在 | 无上限 | `[0, 5]` | `Type 0` | `walkRow_nocap_mapEmb` | 无上限规则在位置 i 起的 5 段窗口上存在第一块。 |
| 15 | `NoCapHasW6+0` | 第一块存在 | 无上限 | `[0, 6]` | `Type 0` | `walkRow_nocap_mapEmb` | 无上限规则在位置 i 起的 6 段窗口上存在第一块。 |
| 16 | `NoCapHasW7+0` | 第一块存在 | 无上限 | `[0, 7]` | `Type 0` | `walkRow_nocap_mapEmb` | 无上限规则在位置 i 起的 7 段窗口上存在第一块。 |
| 17 | `NoCapLen3W6+0` | 第一块块长 | 无上限 | `[0, 6]` | `Type 0` | `walkRow_nocap_mapEmb` | 无上限规则在位置 i 起的 6 段窗口上第一块长度为 3 段。 |
| 18 | `NoCapLen5W6+0` | 第一块块长 | 无上限 | `[0, 6]` | `Type 0` | `walkRow_nocap_mapEmb` | 无上限规则在位置 i 起的 6 段窗口上第一块长度为 5 段。 |
| 19 | `NoCapStableW5+0` | 加长一段不变 | 无上限 | `[0, 6]` | `Type 0` | `walkRow_nocap_mapEmb` | 无上限规则在 5 段与 6 段窗口上第一块相同（均无块也算相等）。 |
| 20 | `NoCapStableW6+0` | 加长一段不变 | 无上限 | `[0, 7]` | `Type 0` | `walkRow_nocap_mapEmb` | 无上限规则在 6 段与 7 段窗口上第一块相同（均无块也算相等）。 |
| 21 | `Same0HasW6+0` | 第一块存在 | 0 级同级别 | `[0, 6]` | `Type u` | `walkRow_sameLevel_zero_mapEmb` | 0 级同级别规则在位置 i 起的 6 段窗口上存在第一块。 |
| 22 | `Same0StableW6+0` | 加长一段不变 | 0 级同级别 | `[0, 7]` | `Type u` | `walkRow_sameLevel_zero_mapEmb` | 0 级同级别规则在 6 段与 7 段窗口上第一块相同（均无块也算相等）。 |
| 23 | `CarryEqNoCapW6+0` | 跨规则一致 | 九段 / 无上限 | `[0, 6]` | `Type 0` | `walkRow_carry_nocap_mapEmb` | 默认九段与无上限规则在位置 i 起的 6 段窗口上第一块相同（均无块也算相等）。 |
| 24 | `CarryEqSame0W6+0` | 跨规则一致 | 九段 / 0 级同级别 | `[0, 6]` | `Type u` | `walkRow_carry_sameLevel_zero_mapEmb` | 默认九段与 0 级同级别规则在位置 i 起的 6 段窗口上第一块相同（均无块也算相等）。 |

## `--len 3..9` 出题读数

运行命令：

```sh
python3 -I formal_lab/tools/sm.py mine \
  --len 3..9 \
  --local formal_lab/tools/smallmodel/local.json \
  --local formal_lab/tools/smallmodel/tower.json \
  --import ChanLab.Proved.Tower.RowInvariance \
  --out /var/tmp/fm-pre-2634-tower-mine/mine39
```

选择 `local.json` 与 `tower.json` 全量联合运行在 `--len 3..9`：只有跑到 9 段，`span = [0, 8]` 的 `CarryStableW7+0` 与 `CarryConfW8+0` 才覆盖长度 8 和 9 两个长度，满足两长度门槛，从而直接检验九段规则的 `CarryConfW7+0 → CarryStableW7+0` 并同时在 `6→7` 与 `7→8` 上寻找更宽稳定条件。

### 总体计数与各阶段耗时

- 覆盖空间：`zigzag` 3..9 段，共 `2,269,374` 种序型、`20,137,652` 个局部对象（3 段 66、4 段 408、5 段 2,810、6 段 21,708、7 段 186,102、8 段 1,758,384、9 段 18,168,174）。
- 属性总数：110（`local.json` 86 + `tower.json` 24），有保序不变背书属性：82（`local.json` 58 + `tower.json` 24/24 全部背书）。
- 原始合格候选数：`15,030`（等价 `90`、蕴含 `14,940`）；等价类：`34`；规范蕴含组：`2,242`。
- **基（`basis.jsonl`）总条数：`278`**
  - 等价式（`equivalence`）：`44`
  - 单前件蕴含（`implication_1`）：`128`
  - 双前件蕴含（`implication_2`）：`106`
- **`always.json` 总条数：`14`**（全部 `qualified: true`），其中含塔属性 2 条：
  - `!NoCapLen3W6+0`（支持 `8,790,928`，覆盖 6..9 段）：共端折线上相邻段首尾相接，不存在跳空离开，因此无上限规则的块尾恒为 `k + 1 ≥ 4`，不可能出现长度为 3 的块。
  - `Same0StableW6+0`（支持 `6,522,240`，覆盖 7..9 段）：0 级同级别规则只看起始 3 段是否成核，窗口从 6 段加长到 7 段时第一块恒不变。
- 探针结果（默认预算 20s / 20s / 20s / 60s）：5 条平凡命中（`exact?` 4 条、`intro_simp_all` 1 条，其中 `sm_implies_nNoCapHasW6_p0_and_pCarryEqNoCapW6_p0_to_nCarryHasW6_p0` 由 `intro_simp_all` 直接证出）。`Candidates.lean` 独立经 `lake env lean` 核验退出 0。
- **各阶段耗时**：
  - 对象表（`object_seconds`）：`2324.663` 秒（约 38 分 45 秒；`objects.tsv` 体积 `699,181,431` 字节；其中 3..8 段约 5 分钟，9 段四个分片约 33 分钟）
  - 挖掘与约简（`mining_seconds`）：`9.233` 秒
  - 探针（`probe_seconds`）：`174.026` 秒

### 已知定理复现核对

1. **九段规则 `CarryConfW7+0 → CarryStableW7+0`**（`confirmedRow_mono` 实例，支持 `367,612`，覆盖 8: `20,392`、9: `347,220`）：
   - 在 `candidates.jsonl` 中成立且达门槛，**被约简掉（未入基）**。
   - 推出它的两条基规则：
     - `sm_implies_pCarryConfW7_p0_to_nCarryStableW6_p0`：`CarryConfW7+0 → !CarryStableW6+0`（7 段已确认必是在第 7 段新完成的途径二波动扩展升级，因此 6→7 必然改写原未确认块或新成块）。
     - `sm_implies_nCarryStableW6_p0_to_pCarryStableW7_p0`：`!CarryStableW6+0 → CarryStableW7+0`（只要 6→7 刚改写或新成块，7→8 就一定不变）。
2. **无上限规则 5→6 `NoCapHasW5+0 → NoCapStableW5+0`**（`confirmedRow_eq_walkRow_nocap` 与 `confirmedRow_mono` 实例，支持 `769,204`，覆盖 6: `284`、7: `4,392`、8: `55,912`、9: `708,616`）：
   - 在 `candidates.jsonl` 中成立且达门槛，**被约简掉（未入基）**。
   - 推出它的三条基规则：
     - `sm_implies_pCarryStableW4_p0_to_nNoCapHasW5_p0`：`CarryStableW4+0 → !NoCapHasW5+0`（逆否为 `NoCapHasW5+0 → !CarryStableW4+0`）。
     - `sm_implies_nCarryStableW4_p0_to_nCarryLen5W6_p0`：`!CarryStableW4+0 → !CarryLen5W6+0`。
     - `sm_iff_pCarryLen5W6_p0_to_nNoCapStableW5_p0`：`CarryLen5W6+0 ↔ !NoCapStableW5+0`。
3. **无上限规则 6→7 `NoCapHasW6+0 → NoCapStableW6+0`**（支持 `1,136,944`，覆盖 7: `4,392`、8: `74,144`、9: `1,058,408`）：
   - 在 `candidates.jsonl` 中成立且达门槛，**被约简掉（未入基）**。
   - 推出它的两条基规则：
     - `sm_implies_nCarryHasW6_p0_to_nNoCapHasW6_p0`：`!CarryHasW6+0 → !NoCapHasW6+0`（逆否为 `NoCapHasW6+0 → CarryHasW6+0`）。
     - `sm_implies_nNoCapStableW6_p0_to_nCarryHasW6_p0`：`!NoCapStableW6+0 → !CarryHasW6+0`（逆否为 `CarryHasW6+0 → NoCapStableW6+0`）。
4. **0 级同级别规则 6→7 `Same0HasW6+0 → Same0StableW6+0`**：
   - 后件 `Same0StableW6+0` 在全部适用对象上恒真，**进入 `always.json`**（支持 `6,522,240`，覆盖 7..9 段，`qualified: true`），因此不作为蕴含规则出现在 `basis.jsonl` 或 `candidates.jsonl` 中。

### 含塔属性的基规则全表（共 180 条）

#### 第一组：只含塔属性的规则（58 条）

精选缠论解读：

- **`CarryHasW4+0 ↔ CarryLen3W6+0 ↔ CarryLen3W7+0`**：默认九段规则在 4 段窗口就截出第一块（必为首 3 段成核且第 4 段即脱核），在 6 段乃至 7 段窗口上第一块长度依然是 3 段。这说明前 3 段成核后第 4 段即脱核离开的走势，在 7 段内不会出现途径二升级把 3 段块改写掉（见下文 `!Seed+1 → CarryStableW7+0`，甚至到第 8 段也不改写）。
- **`CarryLen5W6+0 ↔ NoCapLen5W6+0 ↔ !CarryStableW5+0 ↔ !NoCapStableW5+0`**：在共端折线的 5→6 段窗口上，九段与无上限规则的稳定性完全重合。因为 5→6 远未达到九段升级门槛（最早 7 段），两规则在此长度窗口上都不会改写已有块，唯一变化是 5 段无块、第 6 段新截出长 5 的第一块。
- **`!CarryStableW6+0 → CarryStableW7+0`**：只要九段规则在 6→7 段窗口发生了变化（要么第 7 段刚新截出长 6 脱核块，离下一次升级还差至少 2 段；要么第 7 段刚完成途径二波动扩展升级并获确认），那么窗口再加长到 8 段时第一块必定稳定。这条规则直接涵盖并严格宽于 `CarryConfW7+0 → CarryStableW7+0`。
- **`!CarryHasW6+0 → !NoCapHasW6+0` 与 `!CarryHasW7+0 → !NoCapHasW7+0`**（逆否即 `NoCapHasW6+0 → CarryHasW6+0`、`NoCapHasW7+0 → CarryHasW7+0`）：在 6、7 段窗口上，只要无上限规则已经截出第一块（发生了第三类离开或扩展闭合），默认九段规则也一定已经截出第一块（九段在脱核即先给出普通块，比等待第三类回试确认更早成块）。
- **`!CarryConfW7+0 ∧ CarryConfW8+0 → !CarryStableW7+0`**：如果 7 段窗口未确认而 8 段窗口变为已确认，说明第 8 段新触发了途径二升级，必然改写 7 段窗口的原切点（或无块变为 8 段确认块）。

| 序号 | 类型 | 规则 | 支持数 | 段数覆盖 | 背书 | 探针 |
|---:|---|---|---:|---|---|---|
| 1 | `equivalence` | `CarryHasW4+0 ↔ CarryLen3W6+0` | 511104 | 6:162, 7:2784, 8:36530, 9:471628 | True | `None` |
| 2 | `equivalence` | `CarryHasW4+0 ↔ CarryLen3W7+0` | 368624 | 7:1178, 8:23568, 9:343878 | True | `None` |
| 3 | `equivalence` | `CarryLen5W6+0 ↔ CarryLen5W7+0` | 532744 | 7:1672, 8:34108, 9:496964 | True | `None` |
| 4 | `equivalence` | `CarryLen5W6+0 ↔ NoCapLen5W6+0` | 851608 | 6:424, 7:5212, 8:63920, 9:782052 | True | `None` |
| 5 | `equivalence` | `CarryLen5W6+0 ↔ !CarryStableW5+0` | 851608 | 6:424, 7:5212, 8:63920, 9:782052 | True | `None` |
| 6 | `equivalence` | `CarryLen5W6+0 ↔ !NoCapStableW5+0` | 851608 | 6:424, 7:5212, 8:63920, 9:782052 | True | `None` |
| 7 | `equivalence` | `CarryStableW5+0 ↔ NoCapStableW5+0` | 7939320 | 6:3194, 7:47960, 8:595474, 9:7292692 | True | `None` |
| 8 | `equivalence` | `CarryStableW5+0 ↔ !CarryLen5W7+0` | 5989496 | 7:24914, 8:405488, 9:5559094 | True | `None` |
| 9 | `equivalence` | `CarryStableW5+0 ↔ !NoCapLen5W6+0` | 7939320 | 6:3194, 7:47960, 8:595474, 9:7292692 | True | `None` |
| 10 | `implication` | `CarryStableW4+0 → !NoCapHasW5+0` | 9949872 | 5:484, 6:6516, 7:71668, 8:791804, 9:9079400 | True | `None` |
| 11 | `implication` | `!CarryStableW5+0 → NoCapHasW6+0` | 7170116 | 6:2910, 7:43568, 8:539562, 9:6584076 | True | `None` |
| 12 | `implication` | `!CarryHasW6+0 → CarryStableW4+0` | 6643896 | 6:2742, 7:40696, 8:501966, 9:6098492 | True | `None` |
| 13 | `implication` | `!CarryHasW6+0 → CarryStableW5+0` | 6643896 | 6:2742, 7:40696, 8:501966, 9:6098492 | True | `None` |
| 14 | `implication` | `!NoCapStableW6+0 → !CarryStableW6+0` | 5426836 | 7:21004, 8:365820, 9:5040012 | True | `None` |
| 15 | `implication` | `!CarryStableW5+0 → NoCapHasW7+0` | 4844056 | 7:19000, 8:328492, 9:4496564 | True | `None` |
| 16 | `implication` | `!NoCapHasW7+0 → NoCapStableW6+0` | 4844056 | 7:19000, 8:328492, 9:4496564 | True | `None` |
| 17 | `implication` | `!CarryHasW7+0 → CarryStableW4+0` | 4462736 | 7:17752, 8:304092, 9:4140892 | True | `None` |
| 18 | `implication` | `!CarryHasW7+0 → CarryStableW5+0` | 4462736 | 7:17752, 8:304092, 9:4140892 | True | `None` |
| 19 | `implication` | `!CarryHasW7+0 → CarryStableW6+0` | 4462736 | 7:17752, 8:304092, 9:4140892 | True | `None` |
| 20 | `implication` | `!CarryEqNoCapW6+0 → !NoCapHasW7+0` | 1678184 | 7:7586, 8:111104, 9:1559494 | True | `None` |
| 21 | `implication` | `!CarryHasW7+0 → !NoCapHasW7+0` | 1678184 | 7:7586, 8:111104, 9:1559494 | True | `None` |
| 22 | `implication` | `!CarryEqNoCapW6+0 → !NoCapHasW6+0` | 1620812 | 6:708, 7:9604, 8:119832, 9:1490668 | True | `None` |
| 23 | `implication` | `!CarryHasW6+0 → !NoCapHasW6+0` | 1620812 | 6:708, 7:9604, 8:119832, 9:1490668 | True | `None` |
| 24 | `implication` | `!CarryHasW7+0 → !CarryHasW6+0` | 1518264 | 7:5640, 8:98544, 9:1414080 | True | `None` |
| 25 | `implication` | `!NoCapStableW6+0 → !CarryHasW6+0` | 1518264 | 7:5640, 8:98544, 9:1414080 | True | `None` |
| 26 | `implication` | `!NoCapHasW7+0 → !NoCapHasW6+0` | 1136944 | 7:4392, 8:74144, 9:1058408 | True | `None` |
| 27 | `implication` | `!CarryStableW5+0 → CarryStableW6+0` | 1095404 | 7:5582, 8:73776, 9:1016046 | True | `None` |
| 28 | `implication` | `!CarryStableW6+0 → NoCapHasW7+0` | 1095404 | 7:5582, 8:73776, 9:1016046 | True | `None` |
| 29 | `implication` | `!CarryStableW4+0 → !CarryEqSame0W6+0` | 952388 | 6:380, 7:5544, 8:69664, 9:876800 | True | `None` |
| 30 | `implication` | `!CarryStableW5+0 → !CarryEqSame0W6+0` | 952388 | 6:380, 7:5544, 8:69664, 9:876800 | True | `None` |
| 31 | `implication` | `CarryEqSame0W6+0 → !NoCapHasW6+0` | 952388 | 6:380, 7:5544, 8:69664, 9:876800 | True | `None` |
| 32 | `implication` | `!CarryStableW4+0 → !CarryLen5W6+0` | 851608 | 6:424, 7:5212, 8:63920, 9:782052 | True | `None` |
| 33 | `implication` | `!NoCapHasW6+0 → !NoCapHasW5+0` | 769204 | 6:284, 7:4392, 8:55912, 9:708616 | True | `None` |
| 34 | `implication` | `!CarryEqNoCapW6+0 → !CarryConfW8+0` | 729620 | 8:38108, 9:691512 | True | `None` |
| 35 | `implication` | `!CarryHasW6+0 → !CarryConfW8+0` | 729620 | 8:38108, 9:691512 | True | `None` |
| 36 | `implication` | `!NoCapHasW6+0 → !CarryConfW8+0` | 729620 | 8:38108, 9:691512 | True | `None` |
| 37 | `implication` | `!CarryStableW7+0 → NoCapStableW6+0` | 703702 | 8:39546, 9:664156 | True | `None` |
| 38 | `implication` | `!CarryStableW6+0 → CarryStableW7+0` | 652178 | 8:34430, 9:617748 | True | `None` |
| 39 | `implication` | `!CarryEqNoCapW6+0 → !CarryConfW7+0` | 554164 | 7:2388, 8:36816, 9:514960 | True | `None` |
| 40 | `implication` | `!CarryHasW6+0 → !CarryConfW7+0` | 554164 | 7:2388, 8:36816, 9:514960 | True | `None` |
| 41 | `implication` | `!CarryStableW5+0 → !CarryConfW7+0` | 554164 | 7:2388, 8:36816, 9:514960 | True | `None` |
| 42 | `implication` | `!NoCapHasW5+0 → !CarryConfW7+0` | 554164 | 7:2388, 8:36816, 9:514960 | True | `None` |
| 43 | `implication` | `CarryConfW7+0 → !CarryStableW6+0` | 554164 | 7:2388, 8:36816, 9:514960 | True | `None` |
| 44 | `implication` | `!CarryConfW8+0 → !CarryConfW7+0` | 367612 | 8:20392, 9:347220 | True | `None` |
| 45 | `implication` | `!CarryEqNoCapW6+0 → CarryStableW7+0` | 248692 | 8:11204, 9:237488 | True | `None` |
| 46 | `implication` | `!NoCapHasW5+0 ∧ CarryStableW5+0 → !NoCapHasW6+0` | 7170116 | 6:2910, 7:43568, 8:539562, 9:6584076 | True | `None` |
| 47 | `implication` | `!CarryStableW6+0 ∧ CarryStableW4+0 → !NoCapStableW6+0` | 5364104 | 7:20602, 8:361768, 9:4981734 | True | `None` |
| 48 | `implication` | `!CarryHasW6+0 ∧ !NoCapHasW7+0 → !CarryHasW7+0` | 4462736 | 7:17752, 8:304092, 9:4140892 | True | `None` |
| 49 | `implication` | `!NoCapHasW7+0 ∧ CarryEqNoCapW6+0 → !CarryHasW7+0` | 1678184 | 7:7586, 8:111104, 9:1559494 | True | `None` |
| 50 | `implication` | `!NoCapHasW6+0 ∧ CarryEqNoCapW6+0 → !CarryHasW6+0` | 1620812 | 6:708, 7:9604, 8:119832, 9:1490668 | True | `intro_simp_all` |
| 51 | `implication` | `!CarryHasW6+0 ∧ CarryHasW7+0 → !NoCapStableW6+0` | 1518264 | 7:5640, 8:98544, 9:1414080 | True | `None` |
| 52 | `implication` | `CarryEqSame0W6+0 ∧ CarryStableW6+0 → !NoCapHasW7+0` | 705256 | 7:2992, 8:46856, 9:655408 | True | `None` |
| 53 | `implication` | `!NoCapHasW6+0 ∧ CarryStableW6+0 → !NoCapHasW7+0` | 582780 | 7:2004, 8:37328, 9:543448 | True | `None` |
| 54 | `implication` | `!CarryConfW7+0 ∧ CarryConfW8+0 → !CarryStableW7+0` | 367612 | 8:20392, 9:347220 | True | `None` |
| 55 | `implication` | `!CarryConfW8+0 ∧ !CarryStableW5+0 → CarryStableW7+0` | 341694 | 8:21830, 9:319864 | True | `None` |
| 56 | `implication` | `!CarryStableW7+0 ∧ CarryEqSame0W6+0 → !CarryHasW7+0` | 250594 | 8:11218, 9:239376 | True | `None` |
| 57 | `implication` | `!CarryConfW7+0 ∧ !CarryStableW4+0 → CarryStableW6+0` | 62732 | 7:402, 8:4052, 9:58278 | True | `None` |
| 58 | `implication` | `!CarryConfW8+0 ∧ !CarryStableW4+0 → CarryStableW7+0` | 27398 | 8:1618, 9:25780 | True | `None` |

#### 第二组：塔属性与中枢属性相连的规则（122 条）

精选缠论解读：

- **`Seed+0 ↔ Same0HasW6+0`**：0 级同级别规则在 6 段窗口存在第一块，当且仅当首三段成核，精确复现同级别分解「三段成核即成块」的定义。
- **`Seed+1 ↔ !CarryHasW4+0`**：在共端折线上，位置 `i + 1` 不成核（即第 2、3、4 段没有公共交）当且仅当默认九段规则在 4 段窗口已经截出第一块。几何原因是共端折线任意连续四段必至少有一组三段成核（`Seed+0 ∨ Seed+1` 恒真），且当 `Seed+0` 成立时第 4 段是否触及 `0..3` 的核恰等价于第 2、4 两段是否重叠（即 `Seed+1`）。
- **`!Break4Down+0 ∧ !Break4Up+0 → !NoCapHasW5+0`**（逆否为 `NoCapHasW5+0 → Break4Up+0 ∨ Break4Down+0`）：无上限规则在 5 段窗口内能截出第一块，必然伴随着前 4 段中枢在第 5 段发生向上或向下的第三类破坏事件，精确对应无上限规则依赖第三类离开回试闭合的机制。
- **`!ExtendsWith+0 → !CarryConfW7+0` 与 `!ExtendsWith+3 → !CarryConfW7+0`**（逆否为 `CarryConfW7+0 → ExtendsWith+0 ∧ ExtendsWith+3`）：默认九段规则要在最短的 7 段窗口完成已确认升级，首三段中枢不仅必须先至少延伸到第 4 段（`ExtendsWith+0`），而且从位置 `i + 3` 起的三段中枢也必须延伸触及第 7 段（`ExtendsWith+3`），体现了 7 段内前后两枢靠波动扩展衔接的紧凑几何结构。
- **`!CarryEqSame0W6+0 ∧ !CarryHasW6+0 → CoresOverlap+0`**：如果 6 段窗口上九段规则还没截出块，且九段与 0 级同级别给的第一块不同（即首三段已成核，否则两者均无块而相等），则前 6 段必然全程同核延伸，两个相邻三段窗口 `0..3` 与 `3..6` 必处于核重叠（`CoresOverlap+0`）。
- **`!Seed+1 → CarryStableW7+0`**（原式 `!CarryStableW7+0 → Seed+1`，等价于 `CarryHasW4+0 → CarryStableW7+0`）：首三段成核且第 4 段即脱核成块时，窗口从 7 段加长到 8 段不会改写该第一块，是一条出人意料的 8 段无反例稳定规律（值得在更长窗口检验其是否可升格证明）。

| 序号 | 类型 | 规则 | 支持数 | 段数覆盖 | 背书 | 探针 |
|---:|---|---|---:|---|---|---|
| 1 | `equivalence` | `Seed+0 ↔ Same0HasW6+0` | 8197420 | 6:3316, 7:49568, 8:614856, 9:7529680 | True | `None` |
| 2 | `equivalence` | `Seed+1 ↔ !CarryHasW4+0` | 12480320 | 4:96, 5:1060, 6:10228, 7:99956, 8:1030884, 9:11338096 | True | `None` |
| 3 | `equivalence` | `Seed+1 ↔ !CarryLen3W6+0` | 8279824 | 6:3456, 7:50388, 8:622864, 9:7603116 | True | `None` |
| 4 | `equivalence` | `Seed+1 ↔ !CarryLen3W7+0` | 6153616 | 7:25408, 8:416028, 9:5712180 | True | `None` |
| 5 | `equivalence` | `CarryHasW4+0 ↔ !Window3+1` | 849210 | 4:6, 5:64, 6:626, 7:6388, 8:68106, 9:774020 | True | `None` |
| 6 | `equivalence` | `CarryHasW4+0 ↔ !Triple+1` | 849210 | 4:6, 5:64, 6:626, 7:6388, 8:68106, 9:774020 | True | `None` |
| 7 | `equivalence` | `CarryHasW4+0 ↔ !EndOverlap+1` | 849210 | 4:6, 5:64, 6:626, 7:6388, 8:68106, 9:774020 | True | `None` |
| 8 | `equivalence` | `CarryHasW4+0 ↔ !ExtRunGe3+1` | 849210 | 4:6, 5:64, 6:626, 7:6388, 8:68106, 9:774020 | True | `None` |
| 9 | `implication` | `!Seed+2 → !CarryStableW4+0` | 9949872 | 5:484, 6:6516, 7:71668, 8:791804, 9:9079400 | True | `None` |
| 10 | `implication` | `!CarryStableW4+0 → !ExtRunGe5+0` | 8611726 | 5:422, 6:5740, 7:62654, 8:688832, 9:7854078 | True | `None` |
| 11 | `implication` | `!Seed+1 → !CarryEqNoCapW6+0` | 8264708 | 6:3450, 7:50300, 8:621798, 9:7589160 | True | `None` |
| 12 | `implication` | `!CarryEqSame0W6+0 → Seed+1` | 7838540 | 6:3238, 7:47628, 8:589730, 9:7197944 | True | `None` |
| 13 | `implication` | `!CarryEqNoCapW6+0 → !ExtendsWith+1` | 7768720 | 6:3294, 7:47604, 8:586334, 9:7131488 | True | `None` |
| 14 | `implication` | `!CarryEqNoCapW6+0 → !ExtendsWith+0` | 7686316 | 6:3154, 7:46784, 8:578326, 9:7058052 | True | `None` |
| 15 | `implication` | `!CarryHasW6+0 → ExtendsWith+1` | 6643896 | 6:2742, 7:40696, 8:501966, 9:6098492 | True | `None` |
| 16 | `implication` | `!CarryHasW6+0 → ExtendsWith+2` | 6643896 | 6:2742, 7:40696, 8:501966, 9:6098492 | True | `None` |
| 17 | `implication` | `!CarryEqNoCapW6+0 → !CoresOverlap+0` | 6202612 | 6:2524, 7:37936, 8:468832, 9:5693320 | True | `None` |
| 18 | `implication` | `!CarryStableW4+0 → !CoresOverlap+0` | 6202612 | 6:2524, 7:37936, 8:468832, 9:5693320 | True | `None` |
| 19 | `implication` | `!CarryStableW5+0 → !CoresOverlap+0` | 6202612 | 6:2524, 7:37936, 8:468832, 9:5693320 | True | `None` |
| 20 | `implication` | `CoresOverlap+0 → !NoCapHasW6+0` | 6202612 | 6:2524, 7:37936, 8:468832, 9:5693320 | True | `None` |
| 21 | `implication` | `!CarryHasW7+0 → ExtendsWith+1` | 4462736 | 7:17752, 8:304092, 9:4140892 | True | `None` |
| 22 | `implication` | `!CarryHasW7+0 → ExtendsWith+2` | 4462736 | 7:17752, 8:304092, 9:4140892 | True | `None` |
| 23 | `implication` | `!CarryEqNoCapW6+0 → !ExtRunGe7+0` | 4126104 | 7:15938, 8:280804, 9:3829362 | True | `None` |
| 24 | `implication` | `!CarryStableW4+0 → !ExtRunGe7+0` | 4126104 | 7:15938, 8:280804, 9:3829362 | True | `None` |
| 25 | `implication` | `!CarryStableW5+0 → !ExtRunGe7+0` | 4126104 | 7:15938, 8:280804, 9:3829362 | True | `None` |
| 26 | `implication` | `!CarryStableW6+0 → !ExtRunGe7+0` | 4126104 | 7:15938, 8:280804, 9:3829362 | True | `None` |
| 27 | `implication` | `ExtRunGe7+0 → !NoCapHasW7+0` | 4126104 | 7:15938, 8:280804, 9:3829362 | True | `None` |
| 28 | `implication` | `!CarryEqNoCapW6+0 → !ExtRunGe8+0` | 2432042 | 8:120990, 9:2311052 | True | `None` |
| 29 | `implication` | `!CarryStableW4+0 → !ExtRunGe8+0` | 2432042 | 8:120990, 9:2311052 | True | `None` |
| 30 | `implication` | `!CarryStableW5+0 → !ExtRunGe8+0` | 2432042 | 8:120990, 9:2311052 | True | `None` |
| 31 | `implication` | `!CarryStableW6+0 → !ExtRunGe8+0` | 2432042 | 8:120990, 9:2311052 | True | `None` |
| 32 | `implication` | `!CarryStableW7+0 → !ExtRunGe8+0` | 2432042 | 8:120990, 9:2311052 | True | `None` |
| 33 | `implication` | `CarryHasW6+0 → !CoresOverlap+0` | 2147032 | 6:876, 7:12476, 8:157428, 9:1976252 | True | `None` |
| 34 | `implication` | `CarryHasW7+0 → !ExtRunGe7+0` | 2059504 | 7:8834, 8:135504, 9:1915166 | True | `None` |
| 35 | `implication` | `!CarryStableW4+0 → Contains1+3` | 1110306 | 5:78, 6:720, 7:8090, 8:87388, 9:1014030 | False | `None` |
| 36 | `implication` | `!CarryStableW4+0 → Seed+1` | 1110306 | 5:78, 6:720, 7:8090, 8:87388, 9:1014030 | True | `None` |
| 37 | `implication` | `!CarryStableW6+0 → Seed+3` | 1095404 | 7:5582, 8:73776, 9:1016046 | True | `None` |
| 38 | `implication` | `!ExtendsWith+0 → !NoCapHasW5+0` | 1088144 | 5:76, 6:708, 7:7932, 8:85724, 9:993704 | True | `None` |
| 39 | `implication` | `!CarryStableW5+0 → ExtendsWith+1` | 1022208 | 6:324, 7:5568, 8:73060, 9:943256 | True | `None` |
| 40 | `implication` | `CarryEqSame0W6+0 → !Contains2+0` | 952388 | 6:380, 7:5544, 8:69664, 9:876800 | False | `None` |
| 41 | `implication` | `CarryEqSame0W6+0 → !CoresOverlap+0` | 952388 | 6:380, 7:5544, 8:69664, 9:876800 | True | `None` |
| 42 | `implication` | `CarryEqSame0W6+0 → !ExtRunGe5+0` | 952388 | 6:380, 7:5544, 8:69664, 9:876800 | True | `None` |
| 43 | `implication` | `CarryEqSame0W6+0 → !ExtendsWith+0` | 952388 | 6:380, 7:5544, 8:69664, 9:876800 | True | `None` |
| 44 | `implication` | `!CarryEqNoCapW6+0 → !BreakW7Down+0` | 781684 | 7:3522, 8:51824, 9:726338 | True | `None` |
| 45 | `implication` | `!CarryHasW7+0 → !BreakW7Down+0` | 781684 | 7:3522, 8:51824, 9:726338 | True | `None` |
| 46 | `implication` | `!NoCapHasW7+0 → !BreakW7Down+0` | 781684 | 7:3522, 8:51824, 9:726338 | True | `None` |
| 47 | `implication` | `!CarryHasW6+0 → !ExpansionDown+0` | 769204 | 6:284, 7:4392, 8:55912, 9:708616 | True | `None` |
| 48 | `implication` | `!CarryStableW7+0 → Seed+1` | 703702 | 8:39546, 9:664156 | True | `None` |
| 49 | `implication` | `!Contains1+3 → !CarryConfW7+0` | 554164 | 7:2388, 8:36816, 9:514960 | False | `None` |
| 50 | `implication` | `!ExtendsWith+0 → !CarryConfW7+0` | 554164 | 7:2388, 8:36816, 9:514960 | True | `None` |
| 51 | `implication` | `!ExtendsWith+3 → !CarryConfW7+0` | 554164 | 7:2388, 8:36816, 9:514960 | True | `None` |
| 52 | `implication` | `!NoCapHasW5+0 → !Break4Down+0` | 544072 | 5:38, 6:354, 7:3966, 8:42862, 9:496852 | True | `None` |
| 53 | `implication` | `CarryLen5W6+0 → !LeavesDown+3` | 532744 | 7:1672, 8:34108, 9:496964 | True | `None` |
| 54 | `implication` | `!CarryEqNoCapW6+0 → !Break5Down+0` | 357250 | 6:173, 7:2228, 8:26791, 9:328058 | True | `None` |
| 55 | `implication` | `!CarryHasW6+0 → !Break5Down+0` | 357250 | 6:173, 7:2228, 8:26791, 9:328058 | True | `None` |
| 56 | `implication` | `!CarryLen5W6+0 → !Break5Down+0` | 357250 | 6:173, 7:2228, 8:26791, 9:328058 | True | `None` |
| 57 | `implication` | `!Break4Down+0 ∧ !Break4Up+0 → !NoCapHasW5+0` | 9972034 | 5:486, 6:6528, 7:71826, 8:793468, 9:9099726 | True | `None` |
| 58 | `implication` | `!ExtRunGe5+0 ∧ CarryStableW4+0 → !ExtendsWith+0` | 8611726 | 5:422, 6:5740, 7:62654, 8:688832, 9:7854078 | True | `None` |
| 59 | `implication` | `!LeavesDown+0 ∧ CarryStableW5+0 → !LeavesDown+2` | 7683768 | 6:3113, 7:46568, 8:577209, 9:7056878 | True | `None` |
| 60 | `implication` | `!Seed+3 ∧ CarryStableW5+0 → !Seed+1` | 7428216 | 6:3032, 7:45176, 8:558944, 9:6821064 | True | `None` |
| 61 | `implication` | `!ExtendsWith+2 ∧ CarryStableW5+0 → !ExtendsWith+1` | 6917112 | 6:2870, 7:42392, 8:522414, 9:6349436 | True | `None` |
| 62 | `implication` | `!LeavesDown+0 ∧ !NoCapHasW6+0 → !ExpansionDown+0` | 6914564 | 6:2829, 7:42176, 8:521297, 9:6348262 | True | `None` |
| 63 | `implication` | `!CarryEqSame0W6+0 ∧ !CarryHasW6+0 → !GapDown2+0` | 6202612 | 6:2524, 7:37936, 8:468832, 9:5693320 | False | `None` |
| 64 | `implication` | `!CarryEqSame0W6+0 ∧ !CarryHasW6+0 → CoresOverlap+0` | 6202612 | 6:2524, 7:37936, 8:468832, 9:5693320 | True | `None` |
| 65 | `implication` | `!CoresOverlap+0 ∧ CarryStableW5+0 → !ExtRunGe5+0` | 6202612 | 6:2524, 7:37936, 8:468832, 9:5693320 | True | `None` |
| 66 | `implication` | `!CarryStableW4+0 ∧ Contains1+0 → !Seed+2` | 5463888 | 5:256, 6:3680, 7:40048, 8:438496, 9:4981408 | False | `None` |
| 67 | `implication` | `CarryStableW4+0 ∧ Contains1+1 → !ExpansionDown+0` | 4477500 | 6:2024, 7:28120, 8:341692, 9:4105664 | False | `None` |
| 68 | `implication` | `!CarryStableW5+0 ∧ Contains1+1 → !Seed+3` | 4474816 | 6:1968, 7:28080, 8:340896, 9:4103872 | False | `None` |
| 69 | `implication` | `!Contains1+1 ∧ !NoCapHasW5+0 → Seed+2` | 4385560 | 5:180, 6:2664, 7:30320, 8:343416, 9:4008980 | False | `None` |
| 70 | `implication` | `!CarryEqSame0W6+0 ∧ !CarryHasW7+0 → ExtRunGe7+0` | 4126104 | 7:15938, 8:280804, 9:3829362 | True | `None` |
| 71 | `implication` | `!ExtRunGe7+0 ∧ CarryStableW6+0 → !CoresOverlap+0` | 4126104 | 7:15938, 8:280804, 9:3829362 | True | `None` |
| 72 | `implication` | `!CarryConfW8+0 ∧ !LeavesDown+1 → !Break4Down+0` | 3513851 | 8:180881, 9:3332970 | True | `None` |
| 73 | `implication` | `!ExtRunGe8+0 ∧ CarryStableW7+0 → !ExtRunGe7+0` | 2432042 | 8:120990, 9:2311052 | True | `None` |
| 74 | `implication` | `!CarryHasW7+0 ∧ !Contains1+2 → !LeavesDown+3` | 1865884 | 7:7106, 8:125044, 9:1733734 | False | `None` |
| 75 | `implication` | `!CarryHasW7+0 ∧ !Contains1+2 → ExtendsWith+3` | 1865884 | 7:7106, 8:125044, 9:1733734 | False | `None` |
| 76 | `implication` | `!ExtRunGe5+0 ∧ !NoCapHasW5+0 → !Contains2+0` | 1360308 | 5:64, 6:788, 7:9172, 8:104636, 9:1245648 | False | `None` |
| 77 | `implication` | `!ExtRunGe5+0 ∧ !NoCapHasW5+0 → !ExtendsWith+0` | 1360308 | 5:64, 6:788, 7:9172, 8:104636, 9:1245648 | True | `None` |
| 78 | `implication` | `!ExtendsWith+2 ∧ CarryEqSame0W6+0 → !Seed+1` | 1089496 | 6:458, 7:6300, 8:80002, 9:1002736 | True | `None` |
| 79 | `implication` | `!CarryEqSame0W6+0 ∧ !CarryStableW6+0 → !GapDown2+0` | 1075756 | 7:5418, 8:72584, 9:997754 | False | `None` |
| 80 | `implication` | `!ExtendsWith+0 ∧ NoCapHasW6+0 → !Seed+3` | 1042420 | 6:412, 7:6088, 8:76360, 9:959560 | True | `None` |
| 81 | `implication` | `!Seed+0 ∧ CarryHasW6+0 → !ExtendsWith+2` | 1042420 | 6:412, 7:6088, 8:76360, 9:959560 | True | `None` |
| 82 | `implication` | `!Break4Down+0 ∧ !CarryStableW6+0 → !ExpansionDown+0` | 818322 | 7:4388, 8:55368, 9:758566 | True | `None` |
| 83 | `implication` | `!Break4Down+0 ∧ !CarryStableW6+0 → !LeavesDown+1` | 818322 | 7:4388, 8:55368, 9:758566 | True | `None` |
| 84 | `implication` | `!Contains1+1 ∧ !CoresOverlap+0 → NoCapStableW6+0` | 795068 | 7:2640, 8:50612, 9:741816 | False | `None` |
| 85 | `implication` | `!CarryStableW5+0 ∧ !Contains1+1 → ExtRunGe5+0` | 788196 | 6:244, 7:4212, 8:55872, 9:727868 | False | `None` |
| 86 | `implication` | `!CarryStableW4+0 ∧ !LeavesDown+1 → !GapDown2+0` | 742289 | 5:55, 6:488, 7:5485, 8:58638, 9:677623 | False | `None` |
| 87 | `implication` | `!Contains2+3 ∧ CarryLen5W6+0 → !Contains1+3` | 715000 | 6:360, 7:4364, 8:53696, 9:656580 | False | `None` |
| 88 | `implication` | `!Break4Down+0 ∧ !CarryStableW7+0 → !LeavesDown+1` | 699470 | 8:39350, 9:660120 | True | `None` |
| 89 | `implication` | `!Break4Down+0 ∧ !CarryStableW7+0 → !LeavesDown+3` | 699470 | 8:39350, 9:660120 | True | `None` |
| 90 | `implication` | `!CarryStableW7+0 ∧ !LeavesDown+3 → !Break4Down+0` | 699470 | 8:39350, 9:660120 | True | `None` |
| 91 | `implication` | `!CarryStableW5+0 ∧ !Up+0 → !BreakW7Up+0` | 562896 | 7:2875, 8:37902, 9:522119 | False | `None` |
| 92 | `implication` | `!LeavesDown+2 ∧ CarryLen5W6+0 → !GapUp2+0` | 562412 | 6:276, 7:3454, 8:42184, 9:516498 | False | `None` |
| 93 | `implication` | `!CarryStableW4+0 ∧ !CarryStableW6+0 → !LeavesDown+3` | 554164 | 7:2388, 8:36816, 9:514960 | True | `None` |
| 94 | `implication` | `!CarryStableW4+0 ∧ !CarryStableW6+0 → ExtendsWith+3` | 554164 | 7:2388, 8:36816, 9:514960 | True | `None` |
| 95 | `implication` | `!CarryConfW7+0 ∧ !CarryStableW6+0 → !Break4Down+0` | 541240 | 7:3194, 8:36960, 9:501086 | True | `None` |
| 96 | `implication` | `!CarryHasW7+0 ∧ !ExtRunGe8+0 → !LeavesDown+3` | 529502 | 8:33530, 9:495972 | True | `None` |
| 97 | `implication` | `!CarryHasW7+0 ∧ !ExtRunGe8+0 → ExtendsWith+3` | 529502 | 8:33530, 9:495972 | True | `None` |
| 98 | `implication` | `!Break5Down+0 ∧ CarryLen5W6+0 → !ExpansionDown+0` | 494358 | 6:251, 7:2984, 8:37129, 9:453994 | True | `None` |
| 99 | `implication` | `!Break4Down+0 ∧ !CarryStableW4+0 → !ExpansionDown+0` | 399718 | 6:148, 7:2284, 8:29022, 9:368264 | True | `None` |
| 100 | `implication` | `!CarryStableW7+0 ∧ ExtendsWith+3 → !NoCapHasW5+0` | 384676 | 8:21352, 9:363324 | True | `None` |
| 101 | `implication` | `!ExtendsWith+3 ∧ CarryLen5W6+0 → !ExpansionDown+0` | 360552 | 7:1160, 8:23100, 9:336292 | True | `None` |
| 102 | `implication` | `!ExtendsWith+3 ∧ CarryLen5W6+0 → !ExtendsWith+2` | 360552 | 7:1160, 8:23100, 9:336292 | True | `None` |
| 103 | `implication` | `!CarryStableW7+0 ∧ !Contains1+0 → !LeavesDown+1` | 357650 | 8:21962, 9:335688 | False | `None` |
| 104 | `implication` | `!CarryConfW8+0 ∧ !CarryStableW7+0 → !Break4Down+0` | 341694 | 8:21830, 9:319864 | True | `None` |
| 105 | `implication` | `!CarryHasW7+0 ∧ !CoresOverlap+0 → !LeavesDown+3` | 336632 | 7:1814, 8:23288, 9:311530 | True | `None` |
| 106 | `implication` | `!CarryHasW7+0 ∧ !CoresOverlap+0 → ExtendsWith+3` | 336632 | 7:1814, 8:23288, 9:311530 | True | `None` |
| 107 | `implication` | `!Break5Down+0 ∧ BreakW7Down+0 → !CarryLen5W6+0` | 313956 | 7:1025, 8:20186, 9:292745 | True | `None` |
| 108 | `implication` | `!CarryStableW4+0 ∧ CarryEqNoCapW6+0 → !GapDown2+0` | 289196 | 6:148, 7:1758, 8:21736, 9:265554 | False | `None` |
| 109 | `implication` | `!Break4Down+0 ∧ CarryEqNoCapW6+0 → !LeavesDown+1` | 247994 | 6:78, 7:1348, 8:17732, 9:228836 | True | `None` |
| 110 | `implication` | `!CarryStableW7+0 ∧ !ExtendsWith+2 → !Contains2+3` | 244376 | 8:12244, 9:232132 | False | `None` |
| 111 | `implication` | `!CarryStableW7+0 ∧ !ExtendsWith+2 → !ExtendsWith+3` | 244376 | 8:12244, 9:232132 | True | `None` |
| 112 | `implication` | `!CarryStableW6+0 ∧ GapDown2+0 → !NoCapStableW6+0` | 222248 | 7:1131, 8:15192, 9:205925 | False | `None` |
| 113 | `implication` | `!CarryEqSame0W6+0 ∧ ExtendsWith+2 → !GapDown2+0` | 220642 | 6:109, 7:1380, 8:16567, 9:202586 | False | `None` |
| 114 | `implication` | `!ExpansionDown+0 ∧ CarryHasW4+0 → !LeavesUp+3` | 188348 | 7:598, 8:12018, 9:175732 | True | `None` |
| 115 | `implication` | `!CarryConfW8+0 ∧ ExtendsWith+1 → !NoCapHasW5+0` | 147840 | 8:9440, 9:138400 | True | `None` |
| 116 | `implication` | `!CarryStableW6+0 ∧ LeavesDown+3 → !NoCapStableW6+0` | 128476 | 7:576, 8:8684, 9:119216 | True | `None` |
| 117 | `implication` | `!LeavesDown+2 ∧ CarryConfW8+0 → !GapUp2+0` | 31550 | 8:1884, 9:29666 | False | `None` |
| 118 | `implication` | `!CarryConfW8+0 ∧ !CarryStableW4+0 → !Contains1+2` | 27398 | 8:1618, 9:25780 | False | `None` |
| 119 | `implication` | `!CarryConfW8+0 ∧ !CarryStableW4+0 → !ExtendsWith+1` | 27398 | 8:1618, 9:25780 | True | `None` |
| 120 | `implication` | `!CarryStableW4+0 ∧ !ExtendsWith+0 → !Contains1+2` | 22162 | 5:2, 6:12, 7:158, 8:1664, 9:20326 | False | `None` |
| 121 | `implication` | `!CarryStableW4+0 ∧ !ExtendsWith+0 → !ExtendsWith+1` | 22162 | 5:2, 6:12, 7:158, 8:1664, 9:20326 | True | `None` |
| 122 | `implication` | `!Break4Down+0 ∧ CarryConfW8+0 → !LeavesDown+3` | 4232 | 8:196, 9:4036 | True | `None` |

### 更宽的稳定条件（后件为 `*Stable*`、前件不含 `*Conf*`）

按两种口径分别统计 `basis.jsonl` 中后件为「加长一段不变」且前件不含「已确认」的规则：

- **直接形式**（基规则后件字面即为正文字 `*Stable*` 且前件不含 `*Conf*`）：共 **12 条**。
- **含逆否与等价还原**（包含基规则以 `!Stable → !A`、`(!Stable ∧ B) → !A` 或等价式形式写出、逻辑等价于 `前件 ⇒ *Stable*` 且还原后前件不含 `*Conf*` 的规则）：合计 **64 条**。

需要区分两类本质不同的稳定条件：

1. **无块保持无块型**（如 `!CarryHasW7+0 ⇒ CarryStableW6+0`、`ExtRunGe8+0 ⇒ CarryStableW7+0`、`CoresOverlap+0 ⇒ CarryStableW5+0`）：因为中枢全程同核延伸，在 `w` 与 `w + 1` 两段窗口上均未脱核，两边都为 `none`，按 `.head? = .head?` 记为不变。
2. **已有第一块（或已有结构信号）但未确认、延拓一段仍不被改写型**（真正比现行 `confirmed` 更宽的稳定候选）：
   - `!CarryStableW6+0 ⇒ CarryStableW7+0`（直接形式，支持 `652,178`，覆盖 8、9 段，`backed: true`）：6→7 发生过变化（新成 6 段块或 7 段升级确认）则 7→8 必不变，支持数比 `CarryConfW7+0`（`367,612`）多出近一倍。
   - `!CarryStableW5+0 ⇒ CarryStableW6+0`（等价于 `CarryLen5W6+0 ⇒ CarryStableW6+0`，直接形式，支持 `1,095,404`，覆盖 7..9 段，`backed: true`）：6 段窗口刚截出长 5 脱核块时，第 7 段绝不可能改写它（后枢至少需 3 段，最早要到 9 段窗口才可能构成波动扩展）。
   - `!CarryEqNoCapW6+0 ⇒ CarryStableW7+0`（直接形式，支持 `248,692`，覆盖 8、9 段，`backed: true`）：6 段窗口上九段与无上限首块不同时，九段在 7→8 窗口上必不变。
   - `!Seed+1 ⇒ CarryStableW7+0`（逆否还原自 `!CarryStableW7+0 → Seed+1`，等价于 `CarryHasW4+0 ⇒ CarryStableW7+0`，支持 `703,702`，覆盖 8、9 段，`backed: true`）：4 段窗口已截出长 3 脱核块时，7→8 窗口必不变。
   - `CarryEqSame0W6+0 ∧ CarryHasW7+0 ⇒ CarryStableW7+0`（逆否还原，支持 `250,594`，覆盖 8、9 段，`backed: true`）：6 段上九段与 0 级同级别一致且 7 段已有块时，7→8 必不变。
   - `ExtendsWith+3 ∧ NoCapHasW5+0 ⇒ CarryStableW7+0`、`!Break4Down+0 ∧ LeavesDown+1 ⇒ CarryStableW6+0 / CarryStableW7+0`、`!ExtendsWith+2 ∧ ExtendsWith+3 ⇒ CarryStableW7+0` 等结合中枢延伸与离开位置的双前件条件（详见下表）。

关于 #2681 验收者提出的「后继中枢已成核、与前枢彻底分离且已停延、此前无升级」构型：当前 `w ≤ 8` 窗口能看到「当前未确认但在一步延拓 `w → w + 1` 上仍不变」的局部更宽条件（例如长 5 块在 6→7 不改写、长 3 块在 7→8 不改写），但还看不到「两个彻底分离且后枢已停延的中枢」完整构型。粗估其所需最小窗口：前枢至少 3 段 + 离开与回试至分离后枢起点至少 2 段（连续离开需 2 段使后枢核与前枢波动区间分离）+ 后继中枢成核至少 3 段 + 后枢脱核停延至少 1 至 2 段，合计至少需要 **10 至 11 段**窗口（若含前导段则需 11 至 12 段），且需在全长度而非单步 `w → w + 1` 上验证「任意延拓永不改写」。

| 序号 | 形式 | 还原后规则 | 基中原写法 | 支持数 | 段数覆盖 | 背书 |
|---:|---|---|---|---:|---|---|
| 1 | 否定等价 | `!CarryLen5W6+0 ⇒ CarryStableW5+0` | `CarryLen5W6+0 ↔ !CarryStableW5+0` | 851608 | 6:424, 7:5212, 8:63920, 9:782052 | True |
| 2 | 否定等价 | `!CarryLen5W6+0 ⇒ NoCapStableW5+0` | `CarryLen5W6+0 ↔ !NoCapStableW5+0` | 851608 | 6:424, 7:5212, 8:63920, 9:782052 | True |
| 3 | 直接 | `CarryStableW5+0 ⇒ NoCapStableW5+0` | `CarryStableW5+0 ↔ NoCapStableW5+0` | 7939320 | 6:3194, 7:47960, 8:595474, 9:7292692 | True |
| 4 | 等价 | `!CarryLen5W7+0 ⇒ CarryStableW5+0` | `CarryStableW5+0 ↔ !CarryLen5W7+0` | 5989496 | 7:24914, 8:405488, 9:5559094 | True |
| 5 | 等价 | `!NoCapLen5W6+0 ⇒ CarryStableW5+0` | `CarryStableW5+0 ↔ !NoCapLen5W6+0` | 7939320 | 6:3194, 7:47960, 8:595474, 9:7292692 | True |
| 6 | 逆否 | `ExtRunGe5+0 ⇒ CarryStableW4+0` | `!CarryStableW4+0 → !ExtRunGe5+0` | 8611726 | 5:422, 6:5740, 7:62654, 8:688832, 9:7854078 | True |
| 7 | 逆否 | `!NoCapHasW6+0 ⇒ CarryStableW5+0` | `!CarryStableW5+0 → NoCapHasW6+0` | 7170116 | 6:2910, 7:43568, 8:539562, 9:6584076 | True |
| 8 | 直接 | `!CarryHasW6+0 ⇒ CarryStableW4+0` | `!CarryHasW6+0 → CarryStableW4+0` | 6643896 | 6:2742, 7:40696, 8:501966, 9:6098492 | True |
| 9 | 直接 | `!CarryHasW6+0 ⇒ CarryStableW5+0` | `!CarryHasW6+0 → CarryStableW5+0` | 6643896 | 6:2742, 7:40696, 8:501966, 9:6098492 | True |
| 10 | 逆否 | `CoresOverlap+0 ⇒ CarryStableW4+0` | `!CarryStableW4+0 → !CoresOverlap+0` | 6202612 | 6:2524, 7:37936, 8:468832, 9:5693320 | True |
| 11 | 逆否 | `CoresOverlap+0 ⇒ CarryStableW5+0` | `!CarryStableW5+0 → !CoresOverlap+0` | 6202612 | 6:2524, 7:37936, 8:468832, 9:5693320 | True |
| 12 | 逆否 | `CarryStableW6+0 ⇒ NoCapStableW6+0` | `!NoCapStableW6+0 → !CarryStableW6+0` | 5426836 | 7:21004, 8:365820, 9:5040012 | True |
| 13 | 逆否 | `!NoCapHasW7+0 ⇒ CarryStableW5+0` | `!CarryStableW5+0 → NoCapHasW7+0` | 4844056 | 7:19000, 8:328492, 9:4496564 | True |
| 14 | 直接 | `!NoCapHasW7+0 ⇒ NoCapStableW6+0` | `!NoCapHasW7+0 → NoCapStableW6+0` | 4844056 | 7:19000, 8:328492, 9:4496564 | True |
| 15 | 直接 | `!CarryHasW7+0 ⇒ CarryStableW4+0` | `!CarryHasW7+0 → CarryStableW4+0` | 4462736 | 7:17752, 8:304092, 9:4140892 | True |
| 16 | 直接 | `!CarryHasW7+0 ⇒ CarryStableW5+0` | `!CarryHasW7+0 → CarryStableW5+0` | 4462736 | 7:17752, 8:304092, 9:4140892 | True |
| 17 | 直接 | `!CarryHasW7+0 ⇒ CarryStableW6+0` | `!CarryHasW7+0 → CarryStableW6+0` | 4462736 | 7:17752, 8:304092, 9:4140892 | True |
| 18 | 逆否 | `ExtRunGe7+0 ⇒ CarryStableW4+0` | `!CarryStableW4+0 → !ExtRunGe7+0` | 4126104 | 7:15938, 8:280804, 9:3829362 | True |
| 19 | 逆否 | `ExtRunGe7+0 ⇒ CarryStableW5+0` | `!CarryStableW5+0 → !ExtRunGe7+0` | 4126104 | 7:15938, 8:280804, 9:3829362 | True |
| 20 | 逆否 | `ExtRunGe7+0 ⇒ CarryStableW6+0` | `!CarryStableW6+0 → !ExtRunGe7+0` | 4126104 | 7:15938, 8:280804, 9:3829362 | True |
| 21 | 逆否 | `ExtRunGe8+0 ⇒ CarryStableW4+0` | `!CarryStableW4+0 → !ExtRunGe8+0` | 2432042 | 8:120990, 9:2311052 | True |
| 22 | 逆否 | `ExtRunGe8+0 ⇒ CarryStableW5+0` | `!CarryStableW5+0 → !ExtRunGe8+0` | 2432042 | 8:120990, 9:2311052 | True |
| 23 | 逆否 | `ExtRunGe8+0 ⇒ CarryStableW6+0` | `!CarryStableW6+0 → !ExtRunGe8+0` | 2432042 | 8:120990, 9:2311052 | True |
| 24 | 逆否 | `ExtRunGe8+0 ⇒ CarryStableW7+0` | `!CarryStableW7+0 → !ExtRunGe8+0` | 2432042 | 8:120990, 9:2311052 | True |
| 25 | 逆否 | `CarryHasW6+0 ⇒ NoCapStableW6+0` | `!NoCapStableW6+0 → !CarryHasW6+0` | 1518264 | 7:5640, 8:98544, 9:1414080 | True |
| 26 | 逆否 | `!Contains1+3 ⇒ CarryStableW4+0` | `!CarryStableW4+0 → Contains1+3` | 1110306 | 5:78, 6:720, 7:8090, 8:87388, 9:1014030 | False |
| 27 | 逆否 | `!Seed+1 ⇒ CarryStableW4+0` | `!CarryStableW4+0 → Seed+1` | 1110306 | 5:78, 6:720, 7:8090, 8:87388, 9:1014030 | True |
| 28 | 直接 | `!CarryStableW5+0 ⇒ CarryStableW6+0` | `!CarryStableW5+0 → CarryStableW6+0` | 1095404 | 7:5582, 8:73776, 9:1016046 | True |
| 29 | 逆否 | `!NoCapHasW7+0 ⇒ CarryStableW6+0` | `!CarryStableW6+0 → NoCapHasW7+0` | 1095404 | 7:5582, 8:73776, 9:1016046 | True |
| 30 | 逆否 | `!Seed+3 ⇒ CarryStableW6+0` | `!CarryStableW6+0 → Seed+3` | 1095404 | 7:5582, 8:73776, 9:1016046 | True |
| 31 | 逆否 | `!ExtendsWith+1 ⇒ CarryStableW5+0` | `!CarryStableW5+0 → ExtendsWith+1` | 1022208 | 6:324, 7:5568, 8:73060, 9:943256 | True |
| 32 | 逆否 | `CarryEqSame0W6+0 ⇒ CarryStableW4+0` | `!CarryStableW4+0 → !CarryEqSame0W6+0` | 952388 | 6:380, 7:5544, 8:69664, 9:876800 | True |
| 33 | 逆否 | `CarryEqSame0W6+0 ⇒ CarryStableW5+0` | `!CarryStableW5+0 → !CarryEqSame0W6+0` | 952388 | 6:380, 7:5544, 8:69664, 9:876800 | True |
| 34 | 逆否 | `CarryLen5W6+0 ⇒ CarryStableW4+0` | `!CarryStableW4+0 → !CarryLen5W6+0` | 851608 | 6:424, 7:5212, 8:63920, 9:782052 | True |
| 35 | 直接 | `!CarryStableW7+0 ⇒ NoCapStableW6+0` | `!CarryStableW7+0 → NoCapStableW6+0` | 703702 | 8:39546, 9:664156 | True |
| 36 | 逆否 | `!Seed+1 ⇒ CarryStableW7+0` | `!CarryStableW7+0 → Seed+1` | 703702 | 8:39546, 9:664156 | True |
| 37 | 直接 | `!CarryStableW6+0 ⇒ CarryStableW7+0` | `!CarryStableW6+0 → CarryStableW7+0` | 652178 | 8:34430, 9:617748 | True |
| 38 | 直接 | `!CarryEqNoCapW6+0 ⇒ CarryStableW7+0` | `!CarryEqNoCapW6+0 → CarryStableW7+0` | 248692 | 8:11204, 9:237488 | True |
| 39 | 逆否 | `Contains1+0 ∧ Seed+2 ⇒ CarryStableW4+0` | `!CarryStableW4+0 ∧ Contains1+0 → !Seed+2` | 5463888 | 5:256, 6:3680, 7:40048, 8:438496, 9:4981408 | False |
| 40 | 逆否 | `CarryStableW4+0 ∧ NoCapStableW6+0 ⇒ CarryStableW6+0` | `!CarryStableW6+0 ∧ CarryStableW4+0 → !NoCapStableW6+0` | 5364104 | 7:20602, 8:361768, 9:4981734 | True |
| 41 | 逆否 | `Contains1+1 ∧ Seed+3 ⇒ CarryStableW5+0` | `!CarryStableW5+0 ∧ Contains1+1 → !Seed+3` | 4474816 | 6:1968, 7:28080, 8:340896, 9:4103872 | False |
| 42 | 逆否 | `!CarryEqSame0W6+0 ∧ GapDown2+0 ⇒ CarryStableW6+0` | `!CarryEqSame0W6+0 ∧ !CarryStableW6+0 → !GapDown2+0` | 1075756 | 7:5418, 8:72584, 9:997754 | False |
| 43 | 逆否 | `!Break4Down+0 ∧ ExpansionDown+0 ⇒ CarryStableW6+0` | `!Break4Down+0 ∧ !CarryStableW6+0 → !ExpansionDown+0` | 818322 | 7:4388, 8:55368, 9:758566 | True |
| 44 | 逆否 | `!Break4Down+0 ∧ LeavesDown+1 ⇒ CarryStableW6+0` | `!Break4Down+0 ∧ !CarryStableW6+0 → !LeavesDown+1` | 818322 | 7:4388, 8:55368, 9:758566 | True |
| 45 | 直接 | `!Contains1+1 ∧ !CoresOverlap+0 ⇒ NoCapStableW6+0` | `!Contains1+1 ∧ !CoresOverlap+0 → NoCapStableW6+0` | 795068 | 7:2640, 8:50612, 9:741816 | False |
| 46 | 逆否 | `!Contains1+1 ∧ !ExtRunGe5+0 ⇒ CarryStableW5+0` | `!CarryStableW5+0 ∧ !Contains1+1 → ExtRunGe5+0` | 788196 | 6:244, 7:4212, 8:55872, 9:727868 | False |
| 47 | 逆否 | `!LeavesDown+1 ∧ GapDown2+0 ⇒ CarryStableW4+0` | `!CarryStableW4+0 ∧ !LeavesDown+1 → !GapDown2+0` | 742289 | 5:55, 6:488, 7:5485, 8:58638, 9:677623 | False |
| 48 | 逆否 | `!Break4Down+0 ∧ LeavesDown+1 ⇒ CarryStableW7+0` | `!Break4Down+0 ∧ !CarryStableW7+0 → !LeavesDown+1` | 699470 | 8:39350, 9:660120 | True |
| 49 | 逆否 | `!Break4Down+0 ∧ LeavesDown+3 ⇒ CarryStableW7+0` | `!Break4Down+0 ∧ !CarryStableW7+0 → !LeavesDown+3` | 699470 | 8:39350, 9:660120 | True |
| 50 | 逆否 | `!LeavesDown+3 ∧ Break4Down+0 ⇒ CarryStableW7+0` | `!CarryStableW7+0 ∧ !LeavesDown+3 → !Break4Down+0` | 699470 | 8:39350, 9:660120 | True |
| 51 | 逆否 | `!Up+0 ∧ BreakW7Up+0 ⇒ CarryStableW5+0` | `!CarryStableW5+0 ∧ !Up+0 → !BreakW7Up+0` | 562896 | 7:2875, 8:37902, 9:522119 | False |
| 52 | 逆否 | `!CarryStableW6+0 ∧ LeavesDown+3 ⇒ CarryStableW4+0` | `!CarryStableW4+0 ∧ !CarryStableW6+0 → !LeavesDown+3` | 554164 | 7:2388, 8:36816, 9:514960 | True |
| 53 | 逆否 | `!CarryStableW6+0 ∧ !ExtendsWith+3 ⇒ CarryStableW4+0` | `!CarryStableW4+0 ∧ !CarryStableW6+0 → ExtendsWith+3` | 554164 | 7:2388, 8:36816, 9:514960 | True |
| 54 | 逆否 | `!Break4Down+0 ∧ ExpansionDown+0 ⇒ CarryStableW4+0` | `!Break4Down+0 ∧ !CarryStableW4+0 → !ExpansionDown+0` | 399718 | 6:148, 7:2284, 8:29022, 9:368264 | True |
| 55 | 逆否 | `ExtendsWith+3 ∧ NoCapHasW5+0 ⇒ CarryStableW7+0` | `!CarryStableW7+0 ∧ ExtendsWith+3 → !NoCapHasW5+0` | 384676 | 8:21352, 9:363324 | True |
| 56 | 逆否 | `!Contains1+0 ∧ LeavesDown+1 ⇒ CarryStableW7+0` | `!CarryStableW7+0 ∧ !Contains1+0 → !LeavesDown+1` | 357650 | 8:21962, 9:335688 | False |
| 57 | 逆否 | `CarryEqNoCapW6+0 ∧ GapDown2+0 ⇒ CarryStableW4+0` | `!CarryStableW4+0 ∧ CarryEqNoCapW6+0 → !GapDown2+0` | 289196 | 6:148, 7:1758, 8:21736, 9:265554 | False |
| 58 | 逆否 | `CarryEqSame0W6+0 ∧ CarryHasW7+0 ⇒ CarryStableW7+0` | `!CarryStableW7+0 ∧ CarryEqSame0W6+0 → !CarryHasW7+0` | 250594 | 8:11218, 9:239376 | True |
| 59 | 逆否 | `!ExtendsWith+2 ∧ Contains2+3 ⇒ CarryStableW7+0` | `!CarryStableW7+0 ∧ !ExtendsWith+2 → !Contains2+3` | 244376 | 8:12244, 9:232132 | False |
| 60 | 逆否 | `!ExtendsWith+2 ∧ ExtendsWith+3 ⇒ CarryStableW7+0` | `!CarryStableW7+0 ∧ !ExtendsWith+2 → !ExtendsWith+3` | 244376 | 8:12244, 9:232132 | True |
| 61 | 逆否 | `GapDown2+0 ∧ NoCapStableW6+0 ⇒ CarryStableW6+0` | `!CarryStableW6+0 ∧ GapDown2+0 → !NoCapStableW6+0` | 222248 | 7:1131, 8:15192, 9:205925 | False |
| 62 | 逆否 | `LeavesDown+3 ∧ NoCapStableW6+0 ⇒ CarryStableW6+0` | `!CarryStableW6+0 ∧ LeavesDown+3 → !NoCapStableW6+0` | 128476 | 7:576, 8:8684, 9:119216 | True |
| 63 | 逆否 | `!ExtendsWith+0 ∧ Contains1+2 ⇒ CarryStableW4+0` | `!CarryStableW4+0 ∧ !ExtendsWith+0 → !Contains1+2` | 22162 | 5:2, 6:12, 7:158, 8:1664, 9:20326 | False |
| 64 | 逆否 | `!ExtendsWith+0 ∧ ExtendsWith+1 ⇒ CarryStableW4+0` | `!CarryStableW4+0 ∧ !ExtendsWith+0 → !ExtendsWith+1` | 22162 | 5:2, 6:12, 7:158, 8:1664, 9:20326 | True |

## 自查命令与结果

| 序号 | 命令 | 结果摘要 | 退出码 |
|---:|---|---|---:|
| 1 | `cd formal_lab && lake build --wfail ChanLab ChanLabTools` | `Build completed successfully (1934 jobs).` | 0 |
| 2 | `python3 -I formal_lab/tools/lab.py admit --check` | `LAB GREEN OK 283`（原 271 + 新增 12） | 0 |
| 3 | `python3 -I formal_lab/tools/lab.py selftest` | `LAB SELFTEST GREEN 45/45` | 0 |
| 4 | `python3 -I formal_lab/tools/sm.py selftest` | `{"selftest":"通过"}`（53/53，含全部原有项与新增项） | 0 |
| 5 | `python3 -I formal_math/verification/precheck/precheck.py "$PWD" 85116cdac6f24c2e9e1516e1834097f9758e5dbf a1abaa8656015849de3217e84c4693fb64334ed3 lab/tower-mine` | `PRECHECK GREEN OK a1abaa8656015849de3217e84c4693fb64334ed3 role=-` | 0 |
| 6 | `cd formal_math && lake build --wfail` | `Build completed successfully (3966 jobs).`（零重编，仅回放 `Chan.Smoke`） | 0 |
| 7 | `#print axioms`（12 条新入账定理） | 仅依赖 `propext`、`Classical.choice`、`Quot.sound` | 0 |
| 8 | 不传新选项与基线 `85116cdac6f24c2e9e1516e1834097f9758e5dbf` 在 `3..5` 上逐字节回归对比 | `objects.tsv`、`always.json`、`classes.json`、`Candidates.lean`、`candidates.jsonl` 逐字节一致，`basis.jsonl` 去 `probe_ms` 一致 | 0 |
| 9 | `cd formal_lab && lake env lean /var/tmp/fm-pre-2634-tower-mine/mine39/Candidates.lean` | 278 条基陈述全部类型检查通过 | 0 |

## 观察与说明

1. **宇宙统一处理**：`noCapRule` 在主线 `NoCap.lean` 中固定为 `BlockRule.{0}`，无法在 `∀ {P : Type u}` 下统一类型检查。通过给属性表增加可选字段 `"universe": 0` 并在 `MineProbe.lean` 按声明实际 `levelParams` 实例化，使 `noCapRule` 相关候选自动渲染为 `∀ {P : Type}`，其余规则与旧属性表继续保持宇宙多态 `∀ {P : Type u}`，对现有用法零破坏。
2. **9 段对象表性能剖析与记忆化**：在 7 段 4 核剖析中，纯 `local.json`（86 列）仅需 8.9 秒，而 `tower.json`（24 列）需 40.6 秒（其中默认九段规则占 33.6 秒，主因是 `walkRow` 经 `winners` / `preferred` 重复遍历 `ends` 与 `carryScore` 且 `lean --run` 为解释执行）。加入 4 进程首价位分片与对已证保序不变三条规则的 `denseSliceCode` 稠密序型记忆化（在 3..7 段 7.2 MiB 对象表上逐字节对拍零差异）后，`--len 3..9` 得以在 41 分 49 秒内跑完全部 2,269,374 种序型。`n9_1`（首价位 2、3、4）因序型数最多（约 89.7 万）成为尾延迟瓶颈，后续若需进一步提速可将 9 段首价位按均衡行数切分。
3. **极短预算自测抖动**：在 `sm.py selftest` 的 100 ms 极短预算下，`basis.jsonl` 中的探针耗时与超时标志会在相邻两次运行间受 CPU 调度抖动；自测改为对五个确定性文件逐字节比对、对 `basis.jsonl` 剔除探针耗时抖动字段后逐行比对，另在独立回归校验中以默认预算（20s / 20s / 20s / 60s）与基线提交做全字段（除 `probe_ms` 外）逐条对拍通过。
4. **共端折线上的 `NoCap` 块长下界**：`!NoCapLen3W6+0` 成为 6..9 段 `8,790,928` 个对象上的恒真常值，直观揭示了在共端折线上相邻段永无跳空，无上限规则第一块长度必至少为 4 段（而在允许跳空的一般段表上才可能出现长度 3 的块）。
5. **后续可证候选**：`CarryHasW4+0 → CarryStableW7+0`（等价于 `!Seed+1 → CarryStableW7+0`）、`!CarryStableW6+0 → CarryStableW7+0` 与 `CarryLen5W6+0 → CarryStableW6+0` 均已通过 3..9 段全量零反例检验且全列有保序不变背书，可直接送证明工位做一般长度证明。
6. **未解决项**：无阻断性未解决项；若需直接挖掘 #2681 验收者所指「两分离中枢且后枢停延」的长期确认条件，后续需在更大窗口（10 至 11 段）及跨多步延拓语义下专门设计针对性搜索或直接开展 Lean 定理证明。
