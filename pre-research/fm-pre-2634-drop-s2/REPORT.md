# #2634 第二段：去前提报告

基线 `origin/main`：`7506cfb45214bad9f934ad536ef555303d2ba845`。交付分支 `infra/fm-lab-drop`，头 `2a6d9fdb356567b7161385564765be159e77c08f`。

**结果**：甲步从 7,971 个命题前提中找到 5 个未用前提；乙步完整纳入 `AltBasics`，另对其他模块公开定理做形状筛查，在可搜索的前提中得到 54 个经内核复核的必要前提、2 个未决候选。

## 甲：实际导入的全部证明项

Lean 私有级导入后，用内核已核验的声明体打开原定理证明。一共 5,155 条定理：公开 1,649、私有 3,506，含 Lean 自动生成的辅助定理。无命题前提的定理 2,183 条。命题前提共 7,971 条，公开 1,285、私有 6,686。读不到证明体的定理 0 条；后续绑定类型或结论依赖前提证明而不能直接删的前提 617 条。甲步的其余未决行没有运行搜索，`searched` 为 `null`。

### 多余清单与逐条人工核对

- `Chan.Proofs.DivergenceLimitsExtremeRef.window_exit_implies_firstExit_of_extreme_at_end`，`_hlast`（绑定 5）：`Eq (List.instGetElem?NatLtLength.getElem? h c.last) (Option.some lastPrice)`。[原定理](https://github.com/Newchanlun/NewChanlun/blob/7506cfb45214bad9f934ad536ef555303d2ba845/formal_math/Chan/Proofs/DivergenceLimitsExtremeRef.lean#L750)。证明只按 `bounds?` 分支，使用 `hext` 把极值换成 `lastPrice`，再用 `hwin`。不读取 `h[c.last]?`。
- `Chan.Proofs.PenInvariantsUniqueness.item5_tu12_unique_decomp`，`_hdisj`（绑定 4）：`Eq r.requireDisjointFractal Bool.false`。[原定理](https://github.com/Newchanlun/NewChanlun/blob/7506cfb45214bad9f934ad536ef555303d2ba845/formal_math/Chan/Proofs/PenInvariantsUniqueness.lean#L1116)。调用适用于任意规则的 `tu12_r10_unique_decomp_any_rule r bars hfree hch`，只取返回项；不用开关为假的前提。
- `Chan.Proofs.PenInvariantsUniqueness.item6_r10_unique_decomp_disjoint`，`_hdisj`（绑定 4）：`Eq r.requireDisjointFractal Bool.true`。[原定理](https://github.com/Newchanlun/NewChanlun/blob/7506cfb45214bad9f934ad536ef555303d2ba845/formal_math/Chan/Proofs/PenInvariantsUniqueness.lean#L1132)。同样调用任意规则引理，取旧版唯一性、强化版唯一性和全表有效性；不用开关为真的前提。
- `_private.Chan.Proofs.DivergenceLimitsExtremeRef.0.Chan.Proofs.DivergenceLimitsExtremeRef.mem_samples_iff`，`_hw`（绑定 2）：`instLTNat.lt w.last h.length`。[原定理](https://github.com/Newchanlun/NewChanlun/blob/7506cfb45214bad9f934ad536ef555303d2ba845/formal_math/Chan/Proofs/DivergenceLimitsExtremeRef.lean#L116)。两向均用 `List.getElem?` 自身处理越界，索引移位由 `w` 和局部不等式给出，不需要 `w.last < h.length`。
- `_private.Chan.Proofs.PenStateMachine.0.Chan.Proofs.PenStateMachine.rewindPivots_spec`，`hw_scan`（绑定 5）：`List.instMembership.mem (Chan.Defs.Base.scanLocalFractals bars) w`。[原定理](https://github.com/Newchanlun/NewChanlun/blob/7506cfb45214bad9f934ad536ef555303d2ba845/formal_math/Chan/Proofs/PenStateMachine.lean#L1411)。按栈、优极与连接分支证明；`hmem` 管的是栈内已有成员，`hrew` 管的是回卷结果。推导只用这些局部条件，不要求入参 `w` 来自扫描表。

## 乙：折线空间内的必要性反例

筛查 92 条定理及 92 个前提。50 条定理、90 个被证明使用且可直接删的候选前提进入形状筛查。33 条定理、56 个前提完成形状与实例准备，各获独立见证、完成穷举或遇到超时。实际启动了 46 个定理搜索进程，其中 1 个撞到时间上限。首轮结果：多余 0、必要 54、未决 2、不支持 36。

`Chan.Proofs.AltBasics`：38 个命题前提，多余 0、必要 32、未决 0、不支持 6。同一条定理一次枚举检查所有待测前提。参数下标范围是 `0..n`；段参数取同一折线中的段，中枢取主线计算出的窗口。表中 `instances` 计参数组合，不只计价位序型。先比段数，再比价位序型的字典序，最后比参数下标。

首轮共涉及 16 个有前提结果的模块：`Chan.Proofs.AltBasics`、`Chan.Proofs.CanonicalTowerBase`、`Chan.Proofs.CleanSplitBase`、`Chan.Proofs.CleanSplitRelations`、`Chan.Proofs.CleanSplitUpper`、`Chan.Proofs.DirectionReadersReachability`、`Chan.Proofs.DivergenceCloseout`、`Chan.Proofs.InterfaceLaws`、`Chan.Proofs.PenInvariantsBase`、`Chan.Proofs.PenInvariantsPolarity`、`Chan.Proofs.RealEndpoints`、`Chan.Proofs.SameLevelSearchLead`、`Chan.Proofs.SecondPointCandidatesCausality`、`Chan.Proofs.SegLandBase`、`Chan.Proofs.SegLandMain`、`Chan.Proofs.SegLandModel`。其他模块纳入了通过预筛的全部公开定理；`AltBasics` 纳入私有定理和自动生成引理。全仓预筛得到 321 条形状候选，其中公开 41 条。本轮实际启动其中 46 条，占 14.3%；最终完成实例准备的有 33 条。未纳入的私有项没有被算作乙步不支持。

| 不支持原因 | 前提数 |
| :--- | ---: |
| 其余输入不是自然数下标、段表里的段或可求出的中枢（`shape_input`） | 26 |
| 后续绑定类型或结论依赖命题证明，不能直接删除（`dependent_premise`） | 6 |
| 不能合成可用于计算的 Decidable 实例（`decidable`） | 2 |
| 含多份独立的主输入（`shape_multiple_primary`） | 1 |
| 缺少单一有线性序的价格类型与主折线输入（`shape_primary`） | 1 |

### 未决候选全文

只在有限 `zigzag` 空间内无反例；不存在一般段表上的结论。超时只计已完整扫描的最大长度。

- `Chan.Proofs.CanonicalTower.before_longer`，`hv`（绑定 12）：`Eq (List.instGetElem?NatLtLength.getElem? xs j) (Option.some v)`。已完整扫描 1 至 4 段，共 414,840 组参数；120 秒超时；已计完 4 段，正在处理 5 段。
- `Chan.Proofs.CleanSplit.earlyTimingPullback_false_of_window9`，`hlt`（绑定 6）：`instLTNat.lt t (instHAdd.hAdd seed 9)`。已完整扫描 1 至 7 段，共 1,901,982 组参数。

下一段先区分两条候选的读数。`before_longer.hv` 因超时未扫完 5 段，应先检查 5 段及以上。`earlyTimingPullback_false_of_window9.hlt` 在 7 段内属于空前提：保留的 `hw9` 要求一个九段窗口，而 `Center.window?` 在右端大于段表长度时直接返回 `none`。先从可满足 `hw9` 的 9 段起另作搜索。

## 耗时和下一轮预算

甲步墙钟 **7.872 秒**；乙步首轮墙钟 **139.978 秒**，包含准备、进程启动、穷举及独立见证复核。实际启动的单定理搜索：最短 2.411 秒、中位 2.530 秒、90 分位 2.850 秒、最长 120.151 秒。二者运行于同一 OrbStack aarch64 环境，乙步最多 4 个并行工位。
每条定理的墙钟秒数、前提绑定编号及每个已完成长度的实例数与毫秒数见 `beta-timing.json`。同一定理的前提共用扫描；必要前提可按见证长度截取耗时序列，未决前提用搜索截止前的时长。形状筛查直接排除的行未启动搜索进程。

全铺预算：预筛 321 条，4 工位、每条至多 120 秒，搜索时间上界约 160.5 分钟，另计构建和内核见证复核。全模块试跑 8.6 分钟后主动停止：后续负载主要是 CleanSplit / SameLevelSearchLead 等模块的自动生成辅助引理。观察到全量任务列表约三分之一处已花近 9 分钟，按该段吞吐初估全铺 25 至 40 分钟；未测完整，后续私有项相似度有限。该试跑已有 144 份核验过的独立见证，但没有完整 JSONL，未混入首轮计数。

## 自查、入库样本与证据路径

| 命令 | 读数及退出码 |
| :--- | :--- |
| `python3 -I formal_lab/tools/lab.py admit --check` | admit --check 退出 0 |
| `python3 -I formal_lab/tools/lab.py selftest` | LAB SELFTEST GREEN 29/29；lab.py selftest 退出 0 |
| `python3 -I formal_lab/tools/sm.py selftest` | sm.py selftest 退出 0；全部新增夹具通过，详见同名日志 |
| `python3 -I formal_math/verification/precheck/precheck.py "$PWD" 7506cfb45214bad9f934ad536ef555303d2ba845 2a6d9fdb356567b7161385564765be159e77c08f infra/fm-lab-drop` | precheck 退出 0 |
| `cd formal_math && lake build --wfail` | lake build --wfail 退出 0；无重编以同名日志为准 |

甲步 JSON Lines：`alpha-01.txt`, `alpha-02.txt`, `alpha-03.txt`, `alpha-04.txt`。乙步 JSON Lines：`beta-01.txt`。各组按文件名顺序拼接，第一片含表头。由于镜像脚本不收 `.jsonl`，分片保留逐行字节并采用 `.txt` 扩展名。`DropWitnesses/` 是首轮乙步的独立见证。`FullPilotWitnesses/` 只存同首轮不重叠的试跑见证，不参加首轮计数。`emit/` 保存隔离包产生的源码、登记条目和输出。独立的全模块预筛与试跑记录不代替首轮闭合的结果表。未改交付分支的研究库台账。

## 不一致之处与观察

- `OrderIntervals` 只做了候选形状判别，没有纳入首轮乙步，也未新增区间端点空间。该空间的独立覆盖留给后续，不把区间参数塞进段表搜索。
- 结论只解释为参数落在当前取值域时的读数。零段不在第一段生成器与本轮默认 `1..7` 的约定内；对任意段表没有保序归约主张。
- 私有级导入读到了全部本轮定理证明。多余判断按实际证明项中自由变量出现与否，而不是按源码变量拼写；抽查了全部五条。
- 预编译 Mathlib 只复制一份至 Orb 原生独占目录；研究包复用该副本，未从源码重编 Mathlib。磁盘开工读数见 `disk-macos.log`、`disk-orb.log`。没有运行七步闸门。
- 研究库环境审计也检查工具库宣告。将求值需要的非安全元程序放在 `formal_lab/tools/DropRun.lean`，库内模块只放安全的扫描和计划组装。已否证条目优先用 `ULift Nat` 保留原价格宇宙。对 `earlyTimingPullback_false_of_window9.hw9`，提升版无法经内核求值，单独登记精确的宇宙 0 加强陈述及其否定证明，名称带 `_u0`。该反例否证原命题族，未改变正式扫描的必要性读数。
- 公开与私有定理计数包含模块拥有的自动生成引理；判断不等于原文件 `theorem` 字样数。`--theorem` 对私有项可用输出的内核全名。

## 隔离包入库读回

- 主线多余前提：LAB GREEN OK 70。见 `emit-redundant.log`。
- 主线必要前提：LAB GREEN OK 72。见 `emit-necessary.log`。
- 主线未决前提：LAB GREEN OK 74。见 `emit-open.log`。

从独占检出准备到生成本报告约 **36.1 分钟**。
