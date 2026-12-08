# FM-50（#2669）修订与追加陈述复核及合稿报告

3 条修订与追加陈述：可冻结 3 条，须改 0 条，须删 0 条；合稿共 26 条陈述、13 条见证。

复核工位：Claude 家族独立进程（Opus 5.5）。起草与反例先行均为 `gemini-4-neon`；本报告不沿用它们的结论，第 20、25、26 条的证明、逐前提反例与穷举均另写另跑，反例先行的两份内核脚本只作为待核对象重跑并逐条读陈述。

## 一、输入核验与环境

| 对象 | 来源 | SHA-256 | 核对 |
|---|---|---|---|
| 任务书 `REV-FM-50.md` | `19371f99669a2a6beba1ce87baccd7eb6aa10e49` | `6629557e16dc44c698701782b5ec91c6ce217b9b764ad27997d0aaa832d82360` | 一致 |
| 起草稿 `Fm50Stmts.lean` | `71d887fd413e…` | `471885c7748ec95c202bd2d360e9806054bd822a179f5a1ed51332ee855a13fd` | 一致 |
| 起草见证 `Fm50Witnesses.lean` | `71d887fd413e…` | `6184a763653a6260c2044726c84ab01d77afbb82e62a9035491dd50e4646fd67` | 一致 |
| 修订件 `Fm50Stmts.revised.lean` | `5508dda7ba0c…` | `6e27ef176c7d39dfc886e562a044145b0e6b9603e6ee747fcb2b6bf6448709f6` | 一致 |
| 反例先行 `REPORT.md` | `0d9ec0528ce3…` | `d24a194c54674c618fdd1f8c5fed9f12339d625b5dba16bfd527b32e4045b2dd` | 已读 |
| `cex_kernel_proofs.lean` | `0d9ec0528ce3…` | `f178a91688cfc6485e01b1a71596b5e5c6f5e48088e728f3c00c12ca7307be99` | 已重跑 |
| `cex_kernel_extra.lean` | `0d9ec0528ce3…` | `3bc2383827065353f4e96a4493834aea01eb2126768694bb85f58a88899fddda` | 已重跑 |
| 起草报告 `REPORT.md` | `eb557ae63a45…` | `7e4094ba0b578fd0f76a4b5699120d0030f137281d8a63b2c535030391d965e5` | 已读 |

输入原件存于 `inputs/`。环境按 `LOCAL-ENV.md`：SafeCode 本机 Linux；Lean 工作副本 `rev-src/formal_math`（与主干 `93e86d558563463f1765b880ae1eb91b454ee6b6` 逐文件相同，含已编 `.lake/build`）；全部 Lean 调用经 `lk.sh`（断网、只读依赖、取全机 Lean 锁），只用 `lake env lean` 单文件检查，未起 `lake build`，未在 `.lake/build` 留产物；未改副本既有文件。类型检查一律带 `-D autoImplicit=false -D relaxedAutoImplicit=false -D linter.unusedVariables=true`（交付两文件）。

## 二、第一件：三条修订与追加陈述的非作者反例先行

### 逐条表

| # | 定理名 | 穷举界与实例数 | 内核核验 | 6 个平凡探针 | 前提可满足 | 前提必要性 | 与票面 | 定性 |
|---|---|---|---|---|---|---|---|---|
| 20 | `weakSafety_of_unbounded_of_immediate_registration` | 价序 `Fin 2`（路径长 6，64 条）、`Fin 3`（长 5，243 条）、`Nat` 前 4 值（长 4，256 条），三者都有最小元；手给开关读层器 22080 组（即时、延迟 1 至 4 步、单开关与两开关之并，各配 4 种买点开关）；满足 `hreg ∧ Unbounded` 而 `¬Weak` 的 0 组 | `RevFm50.rev20` 独立证出，公理仅 `[propext, Quot.sound]` | 6/6 失败 | 是（穷举 5337 组；见证 `wit_immediate_registration_premises`） | `hreg` 必要（穷举 1629 组 `¬hreg ∧ Unbounded ∧ ¬Weak`；内核 `wit_unboundedWeakSafety_without_weakSafety`） | 相符 | 可冻结 |
| 25 | `not_uniform_boundedTermination_of_minThree_tower` | 内核逐前提删除（见下） | `RevFm50.rev25` 由第 26 条推出，公理 `[propext, Classical.choice, Quot.sound]` | 6/6 失败 | 是（主干规则 `carryDefault`，见证 `wit_minThree_tower_premises`） | `hmin`、`hvalid`、`hcomp`、`hprom`、`hpend` 删后均有内核反例；`hlen` 删后反例为纸面构造（未入内核） | 相符 | 可冻结 |
| 26 | `three_pow_le_add_perLayer_of_minThree_tower` | 内核逐前提删除（见下） | `RevFm50.rev26`，公理 `[propext, Classical.choice, Quot.sound]` | 6/6 失败 | 是（主干规则 `carryDefault`，见证 `wit_perLayer_tower_premises`） | `hmin`、`hvalid`、`hlen`、`hcomp`、`hprom`、`hpend` 删后均有内核反例；`hbt` 显然必要；**`hdep` 不必要**（`RevFm50.rev26_noHdep` 证出不带它的版本） | 相符 | 可冻结（`hdep` 冗余记入观察，不构成阻断） |

阻断清单（反例、前提不可满足、与票面不符、类型检查不过）对三条均未命中。无替换签名。

### 1. 新第 20 条

- **去掉 `hnoBot` 后的证明。** 自写证明 `RevFm50.rev20`（`lean/RevCheck.lean`）：在 `m = z.c.source.last` 处二分，`x buy ≤ x m` 时取 `exitTime = m`；否则把路径截在 `m` 之后恒取 `x m`，截断路径与原路径前 `m + 1` 项相同，经 `hreg` 把中枢搬到前缀 `m + 1`，对截断路径以 `t := m` 套 `UnboundedWeakSafetySpec`，得到的出场时刻若大于 `m` 则价为 `x m < x buy`，矛盾。只用线序，不需要无最小元，也不用选择公理。反例先行的同题证明 `CexAuditFm50.weakSafety_of_unbounded_of_immediate_registration_noBot` 重跑通过，公理相同。
- **小模型穷举**（`scripts/exhaust_stmt20.py`，日志 `logs/exhaust_stmt20.log`）：路径域对「截在 `m` 后恒取末值」封闭，证明中的截断路径留在域内。

  | 价序 | 路径 | 读层器×买点组合 | `hreg` 真 | `Unbounded` 真 | 第 20 条反例 | `hreg` 必要性见证 | 前提全真 |
  |---|---|---|---|---|---|---|---|
  | `Fin 2` | 64 | 14280 | 4896 | 7443 | 0 | 1083 | 2958 |
  | `Fin 3` | 243 | 5940 | 2736 | 3195 | 0 | 435 | 1605 |
  | `Nat` 前 4 值 | 256 | 1860 | 1224 | 1167 | 0 | 111 | 774 |
  | 合计 | | 22080 | 8856 | 11805 | **0** | **1629** | 5337 |

  典型 `hreg` 必要性见证：买点只在长度 1，`last = 1` 的中枢要到长度 3 才在 `h[0] ≤ h[2]` 时登记（延迟 1 步）。路径 `[1, 0, 1, …]` 在 `(0, 1]` 内不回买价，`Weak` 失败；而登记条件本身保证时刻 2 回到买价，`Unbounded` 成立。内核侧 `wit_unboundedWeakSafety_without_weakSafety`（`Int`，延迟 1 步）照旧成立。
- **与票面第 3 项。** 票面第 3 项要两读法 `WeakSafetySpec` 与 `UnboundedWeakSafetySpec` 的关系；主干已有正方向 `weakSafety_imp_unbounded`。新第 20 条给反方向在「即时登记」下成立，配合分离见证（缺即时登记时反方向失败），刻画完整。去掉 `hnoBot` 后对任意 `[LinearOrder P]` 成立，与票面「两读法」不限价序的口径一致。分节标题写「反方向等价」，实为反方向蕴含，与主干正方向合起来才是等价；属措辞，不改。

### 2. 新第 25 条

- **量词次序。** `BoundedTerminationSpec … bound …`（`Liveness.lean:65-71`）：`bound` 是外部参数，`∀ x, live x → ∀ n depth id, pending … (prefixOf x n) → ∃ m, n < m ∧ m ≤ n + bound ∧ (complete … ∨ ∃ higher > depth, promoted …)`。第 25 条结论是 `∀ B, ¬ BoundedTerminationSpec … B …`。
- **死前提是否消除。** 新签名下逐个删前提（`lean/CexCheck.lean`，日志 `logs/cexcheck.log`；反例先行脚本重跑日志 `logs/rerun_cex_kernel_*.log`）：

  | 删去 | 删后结论 | 依据 |
  |---|---|---|
  | `hmin` | 失败：`badNoLawsRule` 与 `Nat` 上其余前提全满足，`BoundedTerminationSpec … 1` 成立 | `CexAuditFm50Extra.cex_revised_25_without_minThree` 重跑通过，逐字读过陈述：`hcomp`、`hprom`、`hpend` 形状与新签名一致 |
  | `hvalid` | 失败：主干九段规则 `carryDefault`（满足 `MinThree`）上重复 `[0, 1]` 的 `k` 行塔满足 `LevelTower` 但不合法，`BoundedTerminationSpec … 1` 成立 | 自写 `RevFm50Cex.cex25_no_hvalid`（另证 `ValidDecomp (towerK [1]) = false`） |
  | `hcomp` | 失败：完成谓词恒真，共用界 1 成立 | `RevFm50Cex.cex25_no_hcomp` |
  | `hprom` | 失败：升级谓词恒真，共用界 1 成立 | `RevFm50Cex.cex25_no_hprom` |
  | `hpend` | 失败：无待决对象，共用界 0 空真 | `RevFm50Cex.cex25_no_hpend` |
  | `hlen` | 失败（纸面，未入内核）：规则取「恰三段成块」（`rank k xs past i j = some 0` 当且仅当 `j = i + 3 ∧ j ≤ xs.length`，满足 `MinThree`）；首值为 `c` 的历史抽取 `3 ^ c` 段基底，塔取 `c` 行满三叉塔（第 `r` 行切点为 `3 ^ (r + 1)` 的倍数），合法；读层器照 `cex25_no_hvalid` 的 `RK`，则 `BoundedTerminationSpec … 1` 成立而 `hlen` 不成立。一般 `c` 的合法性须归纳证明，本工位未做 | 纸面论证 |

  所以 `hmin`、`hvalid` 在新签名下实质必要，原陈述的死前提问题已消除。起点用 `prefixOf x 0` 时死前提问题与量词次序无关：`RevFm50Cex.prefix0_forall_exists_iff` 证明「`∀ k, ∃ x …` 于 `prefixOf x 0`」与「存在活路径且 `∃ x, ∀ k …` 于 `prefixOf x 0`」等价，而后者正是反例先行 `not_uniform_boundedTermination_without_minThree_hlen_hvalid`（重跑通过）去掉 `hmin`、`hlen`、`hvalid` 仍可证的形状。
- **前提可满足。** 见证 `wit_minThree_tower_premises`（合稿已改为新签名）：主干规则 `carryDefault`（`carry_minThree`）、真实合法单行塔 `bPosCarryTower`，配手给抽取器、手给开关读层器 `towerBackedReader`，`hpend` 对每个 `k` 取常零路径、层深 `k`、待决谓词恒真。满足全部前提，且在长度 6 历史上发生层 1 非空完成。规则是主干实例；读层器与塔族是手给的，已在文档串写明。
- **`prefixOf x 1` 而非 `prefixOf x 0`。** 恰当。`prefixOf x 0 = []` 与路径无关，任意常数界下考察域坍缩为一条路径上的有限个前缀，塔高自然有上界，三段下界不起作用（上表末段）。`prefixOf x 1` 是让被读历史依赖路径的最小起点：价序无穷时长度不超过 `B + 1` 的历史有无穷多个，无三段下界时塔高可无界（`cex_revised_25_without_minThree`）。价序有限时这一层面上 `hmin` 仍可被绕开，但定理是全称陈述，前提必要性按全称判断，不构成问题。另：起点换成任意固定 `n₀` 的推广 `RevFm50.rev25_anyStart` 同样由第 26 条推出（见观察 2）。

### 3. 新第 26 条

- **证明与前提必要性。** 自写 `RevFm50.rev26`。逐前提删除，反例统一取起点 `n = 0`、层深 1、按层界 `fun _ => 1`，结论 `3 ^ 1 ≤ 0 + 1` 失败：

  | 删去 | 反例（`lean/CexCheck.lean`） | 被删前提确实不成立 |
  |---|---|---|
  | `hmin` | `cex26_no_hmin`：`badNoLawsRule`，单段基底单行合法塔 | 证 `¬ MinThree badNoLawsRule` |
  | `hvalid` | `cex26_no_hvalid`：`carryDefault`，同一单行塔 | 证 `ValidDecomp … = false` |
  | `hlen` | `cex26_no_hlen`：`carryDefault`，常值抽取 `bPos`（6 段）与合法单行塔 `[0, 5]` | 证空历史上 `6 ≤ 0` 不成立 |
  | `hcomp` | `cex26_no_hcomp`：完成恒真，空塔 | 证 `hcomp` 的否定 |
  | `hprom` | `cex26_no_hprom`：层 2 升级恒真，空塔 | 证 `hprom` 的否定 |
  | `hpend` | `cex26_no_hpend`：无待决对象，按层界 0 空真 | 不适用 |
  | `hdep` | **无反例**：`RevFm50.rev26_noHdep` 证出删去 `hdep` 的版本。层深 0 时按层有界终结本身给出 `n < m ≤ n + boundFn 0`，故 `3 ^ 0 = 1 ≤ n + boundFn 0` 恒成立 | |

  反例先行的 `CexAuditFm50.cex_three_pow_without_minThree` 重跑通过，但它的陈述是旧形（起点 0、`hcomp` 带 `blocksOf row ≠ []`、结论无 `n +`）；它蕴含新形的同一反例，结论正确。反例先行称「缺任一条均有反例」，只对 `hmin`、`hlen`、`hvalid` 给了出处，且只有 `hmin` 一条有内核脚本；本工位把其余各条补齐，并查出 `hdep` 不必要。
- **前提可满足。** 新增见证 `wit_perLayer_tower_premises`：主干规则 `carryDefault`、真实合法单行塔、手给开关读层器 `towerBackedReader`，待决谓词取「层深为 1」，按层界 `fun _ => 6`，全部前提（含 `BoundedTerminationPerLayer`、`0 < 1`、起点 0 层深 1 的待决实例）成立，该实例结论 `3 ^ 1 ≤ 0 + 6` 成立。
- **与第 25 条的关系。** 第 26 条推出第 25 条：设共用界 `B` 成立，经主干 `t1_implies_t2` 得按层界 `fun _ => B`，取 `k = B + 1` 的待决实例代入第 26 条（`n = 1`）得 `3 ^ depth ≤ 1 + B < 3 ^ (B + 1) ≤ 3 ^ depth`，矛盾（`RevFm50.rev25`）。反向不成立，第 26 条是单层定量刻画，强于第 25 条。
- **与主干 `threeFold_depth_bound` 的关系。** `threeFold_depth_bound` 是纯切点族层面的块数界（`ThreeFold`、首行宽下界、所考察行块列表非空，推出 `3 ^ (r + 1) ≤ n`）。第 26 条是它在有界终结规格上的推论：完成或升级经 `hcomp`、`hprom` 落到塔的第 `depth - 1`（或更高）行，`valid_tower_threefold_and_base_width` 供 `ThreeFold` 与首行宽，行非空由下一点补上，再用 `hlen` 把底层段数压到前缀长度 `m ≤ n + boundFn depth`。
- **「已实现塔每个切点行块列表非空」。** 属实。`LevelTower.realized` 要求 `realize` 对全部切点行返回 `some`，而 `Stage.ascend` 在 `raw.length < 2` 时返回 `none`，故每行至少两个切点，`blocksOf row` 非空。自写独立证明 `RevFm50.levelTower_row_blocks_ne_nil`（经 `realize_rows_two_le`，公理 `[propext, Classical.choice, Quot.sound]`）；反例先行的 `CexAuditFm50Extra.levelTower_row_blocksOf_ne_nil` 重跑通过（`[propext, Quot.sound]`）。由此接成 FM-21 第 4 项未决的成文陈述 `RevFm50.three_pow_rows_le`：`ValidDecomp t = true`、`MinThree r` 且 **`0 < t.partition.rows.length`** 时 `3 ^ t.partition.rows.length ≤ base.items.length`。附加条件不能省：零行塔在空基底上 `3 ^ 0 = 1 > 0`，#2649 对账评论里那句「切点行数 `L` 满足 `3 ^ L ≤` 底层段数」照字面在 `L = 0` 时为假（见观察 3）。

### 4. 平凡战术探针

`lean/Probes.lean`（由 `scripts/gen_probes.py` 从修订件生成，每个探针是独立声明），日志 `logs/tactic_probes.log`：18 次全部失败。

| 定理 | `rfl` | `decide` | `simp` | `omega` | `grind` | `aesop` |
|---|---|---|---|---|---|---|
| 第 20 条 | 失败（目标非二元关系） | 失败（含自由变量） | 失败（无进展） | 失败 | 失败 | 失败（穷尽搜索未证） |
| 第 25 条 | 失败 | 失败 | 失败 | 失败 | 失败 | 失败 |
| 第 26 条 | 失败（左右不定义相等） | 失败 | 失败 | 失败 | 失败 | 失败 |

### 5. 阻断与替换签名

无阻断，无替换签名。三条按修订件签名冻结。

## 三、第二件：合稿

### `Fm50Stmts.lean`（命名空间 `Chan.Proofs.LivenessBasics`，26 条 `theorem … := by sorry`）

- 以修订件为准；第 20、25、26 条签名与修订件逐字一致。
- 其余 23 条（含文档串与证明体 `sorry`）与起草稿、修订件逐字一致（`scripts/check_merge.py`，日志 `logs/check_merge.log`：不一致 0 条）。起草稿无辅助定义，合稿也无。
- 修订件相对起草稿只动了第 20、25、26 条，另动了模块文档串与第 3、4 两节分节标题，未动其余 23 条。
- 合稿相对修订件的改动（`logs/stmts_vs_revised.diff`，均不触及签名）：
  1. 模块文档串去掉「反例先行修订版」「建议追加」等过程用语，改述为合稿状态。
  2. 第 3 节分节标题删去「（修订：删去多余前提 `hnoBot`）」。
  3. 第 26 条文档串开头「建议追加（定量逐层指数下界）：」改为「定量逐层指数下界：」。
- 类型检查：0 错误，恰 26 条 `declaration uses 'sorry'` 警告，无其他输出（`logs/typecheck_stmts.log`）。

### `Fm50Witnesses.lean`（命名空间 `ChanTest.LivenessWitnesses`，13 条公开见证，无 `sorry`）

相对起草见证的改动（`logs/witnesses_vs_draft.diff`）：

1. **事实性文档错（自算核对）。** `bPos = ⟨prices [0, 2, 0, 1, 0, 3, 2], …⟩`，7 个价位、6 段（主干 `CanonicalTowerExistence.lean` 文档串亦写 6 段；见证内 `hbPosLen : bPos.items.length = 6` 内核核过）。
   - `bPosCarryRow`：「在 `bPos`（长度 5）上」改为「在 `bPos`（6 段）上」，并注明切点 `[0, 5]` 覆盖前 5 段。
   - `bPosNatDecomp`：「单段分解」改为「6 段分解（以 `bPos.items` 的 6 段作段表）」。
   - **反例先行未报的第三处**：`emptyNatAlt`「用于历史长度不足 5 时」改为「不足 6 时」（抽取器开关是 `6 ≤ h.length`）。
2. **手给对象写明。** 模块文档串加总说明；`delayedWsReader`、`immediateWsReader`、`carryGeomClock`、`carryClockOne`、`towerBackedReader` 文档串写明是手给开关读层器或抽象时钟，只在类型上绑定 `carryDefault`，段表与中枢是手给常量，不是由该规则切分算得；`carryGeomClock` 及其见证沿用主干 `Fm2556NestedAndLimitsWitnesses` 的口径，写明「此为抽象读数器规格见证，并非由九段规则导出」。路径、基底、切点行、塔、分解、谓词各定义的文档串加「手给」。用到这些对象的见证（`wit_prefixOf_basic`、`wit_decompExistsSpec_badNoLawsRule`、`wit_unboundedWeakSafety_without_weakSafety`、`wit_immediate_registration_premises`、`wit_carryNine_perLayer_true_uniform_false`、`wit_carryNine_uniform_bound_one`）把「在真实主干规则 … 上」改为如实措辞。
3. **`wit_immediate_registration_premises`** 陈述不变；文档串改为只列合稿第 20 条的前提，并说明首个合取项（`Int` 无最小元）是起草稿 `hnoBot` 的遗留记录、合稿已不要求。
4. **`wit_minThree_tower_premises` 改为新第 25 条全部前提的实例**：`hcomp`、`hprom` 去掉 `∧ blocksOf row ≠ []`；`hpend` 改为 `∀ k, ∃ x depth id, True ∧ k ≤ depth ∧ … (prefixOf x 1)`。三个公共步骤抽成私有引理 `extractBPosOrEmpty_len`、`towerBPosOrEmpty_valid`、`towerBackedReader_hcomp`。全部前提可同时满足。
5. **新增 `wit_perLayer_tower_premises`**（新第 26 条全部前提的实例）与辅助定义 `pendDepthOneNat`。
6. 其余见证的陈述与证明体照留。

核验：类型检查零输出（无错误、无警告，`logs/typecheck_witnesses.log`）；13 条公开见证 `#print axioms` 全无 `sorryAx`（`logs/witness_axioms.log`：1 条无公理，1 条 `[propext]`，6 条 `[propext, Quot.sound]`，5 条 `[propext, Classical.choice, Quot.sound]`）。`#print axioms` 只放在临时副本 `lean/WitAxioms.lean` 里跑，交付文件不含。两份交付文件扫描 `native_decide`、`axiom`、`unsafe`、`implemented_by`、`set_option`、`#eval`、`#print`、`admit`：0 命中；见证文件 `sorry` 0 次。

## 四、观察

1. **第 26 条的 `hdep : 0 < depth` 是冗余前提**（`RevFm50.rev26_noHdep` 内核证出）。它只排除层深 0，而那时结论 `1 ≤ n + boundFn 0` 由按层有界终结本身给出，不扭曲意思，故不判阻断，签名照修订件冻结。主控若愿意，可在冻结前删去 `hdep`（删后定理更强，证明不变难）；冻结后照「证不出不改陈述」，证明者可直接不用它。
2. **第 25 条可推广到任意固定起点 `n₀`**（`RevFm50.rev25_anyStart`，同样由第 26 条推出）。`n₀ = 1` 是特例，判为恰当；推广版在 `n₀ = 0` 的实例上前提会退化，但作为全称陈述没有死前提。本工位不改签名，只记作可选的加强方向。
3. **给 #2649「留给后续」的事实。** 「已实现塔每个切点行块列表非空」属实，由 `LevelTower.realized` 经 `Stage.ascend` 的 `raw.length < 2` 检查自动推出，无需额外前提（本工位 `RevFm50.levelTower_row_blocks_ne_nil` 与反例先行 `CexAuditFm50Extra.levelTower_row_blocksOf_ne_nil` 两个独立证明都过了内核）。接上后，「`ValidDecomp` 塔切点行数 `L` 满足 `3 ^ L ≤` 底层段数」要附 `L ≥ 1`（或基底非空）：零行塔在空基底上 `3 ^ 0 = 1 > 0`，照字面为假。带该条件的版本 `RevFm50.three_pow_rows_le` 已在内核证出，公理 `[propext, Classical.choice, Quot.sound]`。
4. **第 25 条删 `hlen` 的反例只有纸面构造**（「恰三段」规则上的满三叉塔），一般层数的合法性归纳未入内核。必要性的其余五条均有内核反例，不影响「死前提已消除」的结论，因为那个问题的核心是 `hmin` 与 `hvalid`。
5. **反例先行报告的两处偏差**：（一）称第 26 条「缺 `hmin`、`hlen`、`hvalid` 任一条均有内核反例」，实际只有 `hmin` 一条有脚本，且是旧形陈述；（二）漏报 `emptyNatAlt` 文档串的「不足 5」笔误。两处都不改变它对三条陈述的结论。
6. **见证仍偏弱处**：第 20 条前提实例仍只在 `Int` 上；`Nat`、`Fin 2`、`Fin 3` 等有最小元价序上的前提可满足性由本工位穷举给出（5337 组），未写成内核见证。第 26 条见证的按层界取 6，不是紧界；紧界是否可达（如层深 1 取界 3）未核。
7. **分节标题「反方向等价」** 实为反方向蕴含（与主干 `weakSafety_imp_unbounded` 合起来才等价），措辞问题，未改。

## 五、文件与 SHA-256

交付文件：

| 文件 | SHA-256 |
|---|---|
| `Fm50Stmts.lean` | `8a8a9ab1d548b03879cf0c071b3a83133488de7939cc2ea3937b5031f66a7197` |
| `Fm50Witnesses.lean` | `27fcd515b7bcddcff9d72418698c1c1687285ce93d345b073d9f78fdf21c0b3a` |

脚本、核验 Lean 与日志见目录内 `SHA256SUMS`（不含本报告自身）。

- `scripts/exhaust_stmt20.py`：第 20 条小模型穷举。
- `scripts/gen_probes.py`：生成探针文件。
- `scripts/check_merge.py`：合稿逐条比对与禁用构造扫描。
- `lean/RevCheck.lean`：第 20、25、26 条独立证明，行非空引理，`3 ^ L` 界。
- `lean/CexCheck.lean`：第 25、26 条逐前提反例，`prefixOf x 0` 量词等价。
- `lean/Probes.lean`：18 个平凡战术探针。
- `lean/WitAxioms.lean`：见证文件加 `#print axioms` 的临时副本。
- `logs/`：`exhaust_stmt20.log`、`revcheck.log`、`cexcheck.log`、`tactic_probes.log`、`rerun_cex_kernel_proofs.log`、`rerun_cex_kernel_extra.log`、`typecheck_stmts.log`、`typecheck_witnesses.log`、`witness_axioms.log`、`check_merge.log`、`stmts_vs_revised.diff`、`witnesses_vs_draft.diff`。
- `inputs/`：输入原件。
