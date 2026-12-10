# #2738 研究库 `lab.py impact` 实现报告

## 基本信息

- 仓库：`Newchanlun/NewChanlun`
- 关联票：`#2738`
- 分支：`lab/impact`（已推送至 `origin`，未开 PR）
- 基线 SHA（`origin/main`）：`be33c71054fd4473c18ef4f9968ebc760bcebbd5`
- 新头 SHA：`60e2dfa8f8f14c85a213a10c1d3ae33e28334ec0`
- 构建与运行环境：OrbStack Ubuntu（arm64），工具链 `Lean (version 4.36.0, aarch64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`，`LEAN_NUM_THREADS=4`，独占依赖副本建于 OrbStack 原生文件系统 `/var/tmp/fm-pre-2738-impact/packages`（收尾已清理），共享主检出 `/Users/silencehan/Projects/NewChanlun` 全程未改动。

### 磁盘余量（`df -h`）

Mac 宿主机起始检查：

```text
Filesystem            Size    Used   Avail Capacity Mounted on
/dev/disk3s5         926Gi   849Gi    32Gi    97%   /System/Volumes/Data
/dev/disk7s1         931Gi   913Gi    19Gi    98%   /Volumes/AgentStorage
OrbStack:/OrbStack   112Gi    81Gi    31Gi    73%   /Users/silencehan/OrbStack
```

OrbStack Ubuntu 起始检查（金源大小 `7.2G`，余量充足）：

```text
Filesystem      Size  Used Avail Use% Mounted on
/dev/vdb1       112G   81G   31G  73% /
```

## 做法

### 1. `formal_lab/tools/Audit.lean` 新增 `impact` 模式

新增命令行入口 `["impact", entriesPath, modsPath, lockPath, targetStr, proofsFlag]`：

- 环境加载：沿用 `environment` 模式的 `Lean.importModules ... (loadExts := false) (level := .private)` 与 `.setExporting false`，先完成导入再读取随机输出前缀 `LABREC:<token>:`，隔离意外标准输出。
- 名称解析：扫描 `env.constants` 构建 `Std.HashMap String Name` 按全名字符串精确查找目标常量与台账条目名，避免 `String.toName` 无法解析 `_private.<mod>.0.<name>` 中数字段（`Name.num`）的问题。
- 存在性校验：若目标常量不在已导入环境中，进一步检查受信副本 `formal_math/statement-lock.json`；若在锁中说明该常量是主线真实定义但未被任何研究库模块导入，按全未命中返回；若两者均不存在，输出红行 `IMPACT_UNKNOWN` 使 `lab.py` 报错并退出非 0。
- 陈述与证明体口径：独立定理取 `t.type`，命题定义（`d.type == Prop`）取 `d.value`，与现有 `statement_hash` 口径一致。开启 `--proofs` 时，独立定理追加 `t.value`，成对条目（`proved` 与 `refuted`）追加同模块配对定理 `*_proved` 或 `*_refuted` 的证明体。
- 常量提取与结构投影：编写带 `Std.HashSet Expr` 去重的 `collectExprsConsts`，同时收集 `Expr.const` 与 `Expr.proj`（不依赖 `EnvExtension`，直接从单构造子归纳类型 `ctorInfo.type` 解析字段名，还原结构投影常量名）。
- 穿透范围与记忆化：定义 `inImpactScope`，放行命名空间根或所属模块根（`owner env n`）位于 `Chan`、`ChanDyn`、`ChanLab`、`ChanLabTools` 的声明（同时覆盖研究库模块中声明在 `namespace ChanExplore.*` 下的局部定义及 `_private.*` 辅助声明），不下钻 Mathlib、`Init`、`Std`、`Lean`。按 `ConstantInfo` 种类展开：`defnInfo` 与 `opaqueInfo` 展开类型与定义体；`thmInfo` 默认仅展开类型，开启 `--proofs` 时才展开证明体；`inductInfo`、`ctorInfo`、`recInfo` 展开类型与构造子或归纳类型关联。
- 无环缺陷的线性时间闭包判定：对所有入选条目的直接引用（编译器辅助常量按现有 `isCompilerAux` 透明穿透，避免在 `via` 中暴露内部辅助名）做一次带 `expanded : NameHashSet` 记忆化的正向遍历，每个作用域内常量至多展开一次，同步构建反向邻接表 `revAdj`；随后从目标常量沿 `revAdj` 做一次反向 BFS 得到精确可达集 `reaches`（天然免疫 `inductInfo` 与 `ctorInfo` 等环结构）。对每条条目过滤 `via = directRefs.filter reaches.contains`，逐条输出 `["impact", name, hit, via]` 与末尾 `["done", count]`。

### 2. `formal_lab/tools/lab.py` 新增 `impact` 子命令

- 命令接口：`python3 -I formal_lab/tools/lab.py impact <常量全名> [--json] [--proofs] [--topic T]`。
- 受信副本与封存：新增 `Project.impact` 与 `Project.impact_sealed`，完整沿用 `admit` 与 `stale` 的做法：构建前通过 `seal(vault)` 复制 `tools/`、台账、主线 `statement-lock.json` 与包配置至工作树外并记录 SHA-256；运行源码门与 `headers` 审计；执行 `lake build --wfail ChanLab ChanLabTools` 并在构建后核对 `tampered(digests)`；从受信副本运行 `Audit.lean impact`，审计后再核对一次 `tampered(digests)`。
- 输出格式：文本模式按 `status` 列序输出 `name\ttopic\tkind\tstate\tmodule\tvia`（`via` 以逗号连接）并附 `共 N 条`；`--json` 输出 JSON 数组，每条在台账原对象基础上附加 `via` 字符串数组。

### 3. `selftest` 夹具与文档

- 新增夹具 `formal_lab/tools/selftest/impact_indirect.lean.txt`：定义研究库局部函数 `ChanLab.Selftest.localCanSeed` 调用主线 `Chan.Defs.Center.CanSeedCenter`（其内部调用 `Chan.Defs.Center.seedBounds`），构造两层间接依赖陈述 `ImpactIndirect` 以及仅在证明体依赖的 `ImpactProofOnly`。
- 在 `lab.py selftest` 新增 4 项断言：`impact/indirect`（命中 `ImpactIndirect` 且 `via = ["ChanLab.Selftest.localCanSeed"]`，无关样本 `Locked`、`Refuted`、`Open`、`MatchPure`、`LocalImpure` 及 `ImpactProofOnly` 均不命中）、`impact/proofs`（开启 `--proofs` 后同时命中 `ImpactProofOnly`）、`impact/topic`（主题筛选正确）、`impact/unknown`（不存在常量报 `IMPACT_UNKNOWN`）。
- 在 `formal_lab/README.md` 命令说明处补充 `impact` 的用法、陈述口径、穿透范围、`--proofs` 开关及输出列说明。

## 改动文件

- `formal_lab/tools/Audit.lean`（+216）
- `formal_lab/tools/lab.py`（+123）
- `formal_lab/tools/selftest/impact_indirect.lean.txt`（新增，+29）
- `formal_lab/README.md`（+8）

未修改 `formal_lab/ledger.jsonl`、`formal_lab/ChanLab/`、`formal_math/`、`.github/`、`scripts/`。

## 自查命令与退出码

| 命令 | 退出码 | 结果摘要 |
| :--- | ---: | :--- |
| `python3 -I formal_lab/tools/lab.py selftest` | `0` | `LAB SELFTEST GREEN 49/49`（含 `impact/indirect`、`impact/proofs`、`impact/topic`、`impact/unknown` 全过） |
| `python3 -I formal_lab/tools/lab.py admit --check` | `0` | `LAB GREEN OK 691` |
| `python3 -I formal_lab/tools/sm.py selftest` | `0` | `{"selftest":"通过"}` |
| `cd formal_lab && lake build --wfail ChanLab ChanLabTools` | `0` | `Build completed successfully (2226 jobs).` |
| `python3 -I formal_math/verification/precheck/precheck.py "$PWD" be33c71054fd4473c18ef4f9968ebc760bcebbd5 60e2dfa8f8f14c85a213a10c1d3ae33e28334ec0 lab/impact` | `0` | `PRECHECK GREEN OK 60e2dfa8f8f14c85a213a10c1d3ae33e28334ec0 role=-` |

注：预检前先用 `git cat-file -t HEAD:.github/workflows/formal-math.yml` 补取该 blob 对象入本地对象库，未检出 `.github/`。

## 验收读数与抽样核对

在新头 `60e2dfa8f8f14c85a213a10c1d3ae33e28334ec0`（台账总计 691 条）上运行结果：

| 查询常量 | 退出码 | 陈述命中数 | `--proofs` 命中数 | 旧 `status --decl` 命中数 | 说明 |
| :--- | ---: | ---: | ---: | ---: | :--- |
| `Chan.Defs.Level.hasExpansionAfter` | `0` | `43` | `43` | `0` | 全部经由间接定义命中 |
| `Chan.Defs.Center.Center.zZone` | `1` | 报错 | 未运行 | `0` | 报 `LAB RED IMPACT_UNKNOWN`，主线真实全名为 `Chan.Defs.Center.zZone` |
| `Chan.Defs.Center.zZone` | `0` | `357` | `387` | `99` | 真实主线常量，多查出 258 条间接依赖 |
| `Chan.Defs.Signal.firstPoint` | `0` | `11` | `11` | `6` | 多查出 5 条经由 `ChanLab.Signal.hasSignalAt` 间接依赖 |

另验证 `lab.py impact Chan.Defs.Signal.firstPoint --topic Tower` 退出 `0`，输出 `共 0 条`。

### 抽样核对 1：`Chan.Defs.Level.hasExpansionAfter`（命中 43 / 未命中 648）

**5 条命中（全部核对确为依赖）**：

1. `ChanExplore.Units2493.firstBreakLeave?_bounds`（`ChanLab.Proved.Units2493.Interface`，`via: ChanExplore.Units2493.firstBreakLeave?`）：陈述使用研究库局部定义 `firstBreakLeave?`（同文件第 1684 至 1700 行），其定义体第 1698 行直接调用 `hasExpansionAfter xs z k`。确为依赖。
2. `ChanExplore.Units2493.firstOnlineBreakLeave?_bounds`（`ChanLab.Proved.Units2493.Interface`，`via: ChanExplore.Units2493.firstOnlineBreakLeave?`）：陈述使用 `firstOnlineBreakLeave?`（第 1703 至 1705 行），后者调用 `firstBreakLeave?`，进而调用 `hasExpansionAfter`。确为两层间接依赖。
3. `ChanExplore.Units2493.firstBreakOrExpand?_lt_len`（`ChanLab.Proved.Units2493.Interface`，`via: Chan.Defs.Level.firstBreakOrExpand?`）：陈述直接出现 `firstBreakOrExpand?`（`CarryNine.lean` 第 85 至 105 行），其第 101、103 行调用 `hasExpansionAfter`。确为依赖。
4. `ChanLab.Tower.NoCapBlockWaitBound`（`ChanLab.Refuted.Tower.NoCapBlockWaitBound`，`via: Chan.Defs.Level.noCapRule`）：陈述出现 `walkRow noCapRule`，展开链为 `noCapRule` -> `completesUncapped` -> `firstOnlineBreakOrExpand?` -> `firstBreakOrExpand?` -> `hasExpansionAfter`。确为多层间接依赖。
5. `ChanLab.Signal.noCap_firstPoint_false_main`（`ChanLab.Proved.Signal.FirstPointReachability`，`via: Chan.Defs.Level.noCapRule`）：前提 `d.rule = noCapRule`，同样经 `noCapRule` 传递依赖 `hasExpansionAfter`。确为依赖。

**5 条未命中（均选近邻规则条目，全部核对确不依赖）**：

1. `ChanLab.Tower.NeverRewrittenOrderTypeExact`（`ChanLab.Open.Tower.NeverRewrittenOrderType`）：陈述使用 `carryNineRule CarryNineParams.default` 与 `neverRewrittenOrderType`。读 `CarryNine.lean` 可知 `carryNineRule` -> `carryScore` -> `carryClass` -> `earlyTimingPullback` 调用 `expandsWith`，不调用 `hasExpansionAfter`。确不依赖。
2. `ChanLab.Tower.CleanSplitDelayBoundNine`（`ChanLab.Refuted.Tower.CleanSplitDelayBoundNine`）：陈述使用 `cleanSplitRule`，读 `CleanSplit.lean` 第 93 至 160 行可知 `cleanSplitClass` 只调用 `earlyTimingPullback`，不调用 `hasExpansionAfter`。确不依赖。
3. `ChanLab.Tower.adjacent_ord_ge4_no_expansion`（`ChanLab.Proved.Tower.AdjacentCenterRelPos`）：陈述出现 `carryNineRule`、`expandsWith`、`zZone`、`departureIndex?` 与 `firstSeedFrom`，均不调用 `hasExpansionAfter`（`hasExpansionAfter` 是 `expandsWith` 的调用者而非被调用者）。确不依赖。
4. `ChanLab.Tower.case_osc8_same0`（`ChanLab.Proved.Tower.Cases`）：陈述使用 `sameLevelRule 0 (carryNineRule CarryNineParams.default)` 与 `canonicalCuts`，二者均不引用 `hasExpansionAfter`。确不依赖。
5. `ChanLab.Mined2634.sm_iff_pSeed_p0_to_pWindow3_p0`（`ChanLab.Proved.Mined2634.Seeding`）：陈述仅涉及 `CanSeedCenter` 与 `Center.window?`，位于底层中枢成核定义，不依赖 `hasExpansionAfter`。确不依赖。

### 抽样核对 2：`Chan.Defs.Center.zZone`（命中 357 / 未命中 334）

**5 条命中（全部核对确为依赖）**：

1. `ChanLab.Mined2634.sm_implies_pExpansionDown_p0_to_nExpansionUp_p0`（`ChanLab.Proved.Mined2634.AdjacentCenters`，`via: Chan.Defs.Center.zZone`）：陈述直接写 `relPos a.zZone b.zZone = .expansionDown`。确为直接依赖。
2. `ChanLab.Tower.NeverRewrittenOrderTypeExact`（`ChanLab.Open.Tower.NeverRewrittenOrderType`，`via: Chan.Defs.Level.carryNineRule, ChanLab.Tower.neverRewrittenOrderType`）：`carryNineRule` -> `carryScore` -> `carryClass` -> `earlyTimingPullback` -> `expandsWith` -> `zZone`，且 `neverRewrittenOrderType` 内部同样调用 `carryNineRule`。确为依赖。
3. `ChanLab.Tower.CleanSplitDelayBoundNine`（`ChanLab.Refuted.Tower.CleanSplitDelayBoundNine`，`via: Chan.Defs.Level.cleanSplitRule`）：`cleanSplitRule` -> `cleanSplitScore` -> `cleanSplitClass` -> `earlyTimingPullback` -> `expandsWith` -> `zZone`。确为依赖。
4. `ChanLab.Signal.OneTwoThreeRisingFromStrengthOnly`（`ChanLab.Refuted.Signal.OneTwoThreeRisingFromStrengthOnly`，`via: Chan.Defs.Level.carryNineRule, ChanLab.Signal.crossBlockSecondStrength?`）：同时经由 `carryNineRule` 以及 `crossBlockSecondStrength?` -> `crossBlockFirstBuyDetail?`（第 42 行直接读 `z1.zZone.hull` 与 `z2.zZone.hull`）两条路径依赖 `zZone`。确为依赖。
5. `ChanLab.Tower.zigzag_isSettledOrdinary_len_mem`（`ChanLab.Proved.Tower.SettledParity`，`via: ChanLab.Tower.isSettledOrdinary`）：陈述使用 `isSettledOrdinary`（`SettledConfirm.lean`），其内部检查前枢与后枢无扩张调用 `expandsWith` -> `zZone`。确为依赖。

**5 条未命中（均选含 `Center`、`BlockRule` 或 `Decomposition` 的近邻条目，全部核对确不依赖）**：

1. `ChanLab.Tower.walkRow_head?_of_winners`（`ChanLab.Proved.Tower.StructuralStopLoss`）：对任意参数化 `r : BlockRule` 成立，陈述只引用 `winners`、`walkRow` 与 `BlockRule`，不绑定具体规则，不依赖 `zZone`。确不依赖。
2. `ChanLab.Tower.thirdShapeAt_prefix_true`（`ChanLab.Proved.Tower.ThirdDeparturePersist`）：陈述仅使用 `Center.thirdShapeAt`，后者只读 `z.core`、`z.cover` 与段区间，不引用 `zZone`。确不依赖。
3. `ChanLab.Mined2634.sm_iff_pSeed_p0_to_pWindow3_p0`（`ChanLab.Proved.Mined2634.Seeding`）：陈述仅使用 `CanSeedCenter` 与 `Center.window?`，`Center` 结构体字段本身不含 `zZone`。确不依赖。
4. `ChanExplore.Units2493.coarsenUnit_singleton`（`ChanLab.Proved.Units2493.Interface`）：陈述仅使用 `coarsenUnit` -> `BlockRule.coarsen`，只读段区间和方向策略，不引用 `zZone`。确不依赖。
5. `ChanLab.Signal.altSeq_center_seed_confirmedOsc`（`ChanLab.Proved.Signal.SignalGapBound`）：陈述使用 `isConfirmedOscillationBuy` 与 `isConfirmedOscillationSell`，读 `Points.lean` 第 223 至 257 行与 `Phase.lean` 第 138 至 152 行可知其只读 `phaseAt`、`Decomposition.recent` 与 `z.core`，不引用 `zZone`。确不依赖。

### 抽样核对 3：`Chan.Defs.Signal.firstPoint`（命中 11 / 未命中 680）

**5 条命中（全部核对确为依赖）**：

1. `ChanLab.Signal.CarryFirstPointAlwaysFalse`（`ChanLab.Refuted.Signal.CarryFirstPointAlwaysFalse`，`via: Chan.Defs.Signal.firstPoint`）：陈述第 32 行直接写 `firstPoint d ampStrengthNat .up cut = false`。确为直接依赖。
2. `ChanLab.Signal.carry_maxExt_depth0_firstPoint_false`（`ChanLab.Proved.Signal.FirstPointReachability`，`via: Chan.Defs.Signal.firstPoint`）：陈述第 590 行直接写 `firstPoint d judge side cut = false`。确为直接依赖。
3. `ChanLab.Signal.SignalGapBoundSix`（`ChanLab.Refuted.Signal.SignalGapBoundSix`，`via: ChanLab.Signal.hasSignalAt`）：陈述第 33 行调用研究库汇总谓词 `hasSignalAt`（`SignalGapBound.lean` 第 545 至 550 行），其内部调用 `isFirstBuy`、`isFirstSell`、`isSecondBuy`、`isSecondSell`，四者均调用 `firstPoint`。确为两层间接依赖。
4. `ChanLab.Signal.UnconditionalSignalGapBound`（`ChanLab.Refuted.Signal.SignalGapBoundSix`，`via: ChanLab.Signal.hasSignalAt`）：陈述第 44 行调用 `hasSignalAt`，经同一路径依赖 `firstPoint`。确为依赖。
5. `ChanLab.Signal.carry_maxExt_signal_gap_bound_seven`（`ChanLab.Proved.Signal.SignalGapBound`，`via: ChanLab.Signal.hasSignalAt`）：陈述第 734 行调用 `hasSignalAt`，经同一路径依赖 `firstPoint`。确为依赖。

**5 条未命中（均选 `Signal` 与 `Tower` 易混淆近邻，全部核对确不依赖）**：

1. `ChanLab.Signal.OneTwoThreeRisingFromStrengthOnly`（`ChanLab.Refuted.Signal.OneTwoThreeRisingFromStrengthOnly`）：陈述使用研究库自写跨块代理 `crossBlockSecondStrength?`（内部调用 `crossBlockFirstBuyDetail?`，`CrossBlockFirstBuy.lean` 第 32 至 80 行）与 `isPseudoThirdBuy`，未调用主线 `firstPoint`。确不依赖。
2. `ChanLab.Signal.crossBlockSecondStrength_price_iff`（`ChanLab.Proved.Signal.OneTwoThreeRising`）：陈述仅使用 `crossBlockSecondStrength?` 与 `Decomposition.prices?`，未调用主线 `firstPoint`。确不依赖。
3. `ChanLab.Signal.altSeq_center_seed_confirmedOsc`（`ChanLab.Proved.Signal.SignalGapBound`）：陈述仅使用 `isConfirmedOscillationBuy` 与 `isConfirmedOscillationSell`，不依赖 `firstPoint`。确不依赖。
4. `ChanLab.Signal.decompAtDepth0?_nocap_isSome`（`ChanLab.Proved.Signal.Certifier`）：陈述仅检验 `decompAtDepth0?` 构造 `Decomposition` 成功，不涉及任何买卖点谓词。确不依赖。
5. `ChanLab.Tower.case_osc8_carry`（`ChanLab.Proved.Tower.Cases`）：陈述仅计算 `canonicalCuts`，属于级别塔模块，不依赖信号模块。确不依赖。

## 观察

1. **常量全名勘误（`Chan.Defs.Center.Center.zZone` vs `Chan.Defs.Center.zZone`）**：任务书与票面 `#2738` 将 `zZone` 写作 `Chan.Defs.Center.Center.zZone`，但 `formal_math/Chan/Defs/Center/Center.lean` 中 `structure Center` 定义在 `namespace Chan.Defs` 下、`def zZone` 定义在 `namespace Chan.Defs.Center` 下，`statement-lock.json` 与 Lean 环境中的真实全名是 `Chan.Defs.Center.zZone`。实测对 `Chan.Defs.Center.Center.zZone` 调用 `lab.py impact` 准确报 `LAB RED IMPACT_UNKNOWN` 并退出 1，同时对真实全名 `Chan.Defs.Center.zZone` 完成 357 条命中读数与 5 命中加 5 未命中核对。
2. **`hasExpansionAfter` 的真实依赖面与直觉差异**：票面举例时曾猜测 `hasExpansionAfter` 藏在 `carryNineRule` 里，但实测源码与闭包分析表明：`carryNineRule` 与 `cleanSplitRule` 的途径二走的是 `earlyTimingPullback` -> `expandsWith` -> `zZone`，并不调用 `hasExpansionAfter`；真正依赖 `hasExpansionAfter` 的是 `firstBreakOrExpand?`、`firstOnlineBreakOrExpand?`、`noCapRule` 以及 `Units2493` 中的 `firstBreakLeave?`、`firstOnlineBreakLeave?`（共 43 条）。这正印证了靠内核闭包查询而非人工猜测的必要性。
3. **研究库内的跨命名空间与私有常量**：当前 `ledger.jsonl` 的 691 条中，有 7 条 `_private.*` 条目（含数字段 `0`）以及 `ChanLab.Proved.Units2493.Interface` 中声明在 `namespace ChanExplore.Units2493` 下的条目与局部定义。实现中通过全名字符串哈希表 `byName` 解析常量、通过 `owner env n` 判定模块归属，使 `firstBreakLeave?_bounds` 等 7 条 `Units2493` 条目都能被准确穿透并命中，无一漏检。
4. **`--proofs` 开关的实际差异**：三个真实常量中，`Chan.Defs.Center.zZone` 在默认陈述口径下命中 357 条，加上 `--proofs` 后增至 387 条（多出 30 条陈述不涉及 `zZone` 但证明过程经由引理间接用到的条目），说明陈述口径与证明体口径确实存在实质区分。
5. **推送凭证环境**：OrbStack 容器内未配置 GitHub 凭证，推送 `lab/impact` 通过 Mac 宿主侧 `git -C` 对同一仓库完成，未修改共享主检出。
