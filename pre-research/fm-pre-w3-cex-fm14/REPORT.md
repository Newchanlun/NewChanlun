# FM-14 陈述核验

## 1. 环境

基线 `e9407b8b70974cb5e9b40e0d1be002ce0ba07cb4`，票 #2592，评论 7481575487。对重取的代码块保留单个末尾换行，SHA-256 为 `dd05a540ce41603b65ab6ca245c9fead0fe8a0570a33763ae93682fe4b1bb89a`，相符。中断留下的压缩包未通过 `gzip -t`，重取后通过；只解出指定目录和脚本。Orb 内 Lean 4.36.0，aarch64 Linux，提交 611c117b。开工时 Orb /var/tmp 可用 10,920,720 KiB，Mac 根卷 11,209,120 KiB，后者不足 12 GiB。按任务例外使用只读链接，Orb 内已核对 packages/mathlib 的真实路径及不可写，未复制依赖。直接用 Lean 读取现成依赖，只在任务目录编译所需的 Chan 模块。草稿 29 条均通过类型检查，原证明体均为占位。

## 2. 逐条表

价格用 Fin k，k 从 0 到 4。多类型独立取值，列齐每对格子间的全部严格保序函数，复合时两张映射也独立枚举。区间只取 lo ≤ hi。探针在原草稿的导入环境中单独执行，以无剩余目标为成功，六项全部尝试。说明栏开头是票面待证清单的项号。

| 名字 | 穷举 | 探针 | 判断 | 一句说明 |
|:---|:---|:---|:---|:---|
| `dualBar_injective` | 无反例；格 0 至 4；146 | 都不行 | 可冻结 | 1 辅助。对偶保留确定原区间所需的两个端点。 |
| `dualBar_dualBar` | 无反例；格 0 至 4；20 | rfl、aesop | 可冻结 | 1 正项。双对偶的端点还原，故反身性可闭合。 |
| `dualBar_contains` | 无反例；格 0 至 4；146 | aesop | 可冻结 | 1 辅助。包含方向不变；已有私有同题 C。 |
| `dualBar_gapUp` | 无反例；格 0 至 4；146 | rfl、aesop | 可冻结 | 1 辅助。旧向下缺口成为新向上缺口；已有私有同题 U。 |
| `dualBar_gapDown` | 无反例；格 0 至 4；146 | rfl、aesop | 可冻结 | 1 辅助。旧向上缺口成为新向下缺口；已有私有同题 D。 |
| `dualBar_strictUp` | 无反例；格 0 至 4；146 | aesop | 可冻结 | 1 辅助。两端同向升降互换；已有私有同题 S。 |
| `dualBar_strictDown` | 无反例；格 0 至 4；146 | aesop | 可冻结 | 1 辅助。由 S 交换实参即得，降不是带缺口的升。 |
| `emb_injective` | 无反例；格 0 至 4；111 | 都不行 | 可冻结 | 2 辅助。相等像的两向弱序可反射回原价。 |
| `emb_strictMono` | 无反例；格 0 至 4；111 | 都不行 | 可冻结 | 2 辅助。严格升价不会被嵌入合并；不是在测试常值函数。 |
| `mapBarEmb_injective` | 无反例；格 0 至 4；380 | 都不行 | 可冻结 | 2 辅助。相等像区间的两个端点分别可反推。 |
| `mapBarEmb_id` | 无反例；格 0 至 4；20 | rfl、aesop | 可冻结 | 2 辅助。恒等映射保持两个端点。 |
| `mapBarEmb_comp` | 无反例；格 0 至 4；206 | rfl、aesop | 可冻结 | 2 辅助。先 f 后 g，等式两侧以相同次序作用到两端。 |
| `mapBarEmb_dualBar` | 无反例；格 0 至 4；80 | rfl、aesop | 可冻结 | 1、2 辅助。换价与交换高低端点可交换。 |
| `mapBarEmb_eq_mapBar` | 无反例；格 0 至 4；80 | rfl、aesop | 可冻结 | 2 辅助。只把给定嵌入当成量化器，不主张任意量化器都反射序。 |
| `mapBarEmb_contains` | 无反例；格 0 至 4；380 | 都不行 | 须改 | 2 正项。有限实例方向正确；签名只接同宇宙嵌入，漏掉锁定 OrderEmb 的跨层实例。 |
| `mapBarEmb_gapUp` | 无反例；格 0 至 4；380 | 都不行 | 须改 | 2 正项。有限实例方向正确；签名只接同宇宙嵌入，漏掉锁定 OrderEmb 的跨层实例。 |
| `mapBarEmb_gapDown` | 无反例；格 0 至 4；380 | 都不行 | 须改 | 2 正项。有限实例方向正确；签名只接同宇宙嵌入，漏掉锁定 OrderEmb 的跨层实例。 |
| `mapBarEmb_strictUp` | 无反例；格 0 至 4；380 | 都不行 | 须改 | 2 正项。有限实例方向正确；签名只接同宇宙嵌入，漏掉锁定 OrderEmb 的跨层实例。 |
| `mapBarEmb_strictDown` | 无反例；格 0 至 4；380 | 都不行 | 须改 | 2 正项。有限实例方向正确；签名只接同宇宙嵌入，漏掉锁定 OrderEmb 的跨层实例。 |
| `mapBarEmb_strictAbove` | 无反例；格 0 至 4；200 | 都不行 | 可冻结 | 2 辅助。阈值也随区间取像。 |
| `mapBarEmb_strictBelow` | 无反例；格 0 至 4；200 | 都不行 | 可冻结 | 2 辅助。比较的是区间高点和同一换价后的阈值。 |
| `sameOrderType_refl` | 无反例；格 0 至 4，长 0 至 3；1415 | 都不行 | 可冻结 | 3 辅助。同一表的全部端点比较与自身相等。 |
| `sameOrderType_symm` | 无反例；格 0 至 4，长 0 至 3；2002225 对，真前件 7675 | 都不行 | 可冻结 | 3 辅助。等长与四种比较都可反向读取。 |
| `sameOrderType_trans` | 无反例；格 0 至 4，长 0 至 3；2833148375 个三元组，实查双真前件 55175 | 都不行 | 可冻结 | 3 辅助。中间表的同一下标联结前后两次比较。 |
| `sameOrderType_map_emb` | 无反例；格 0 至 4，长 0 至 3；2851 | 都不行 | 可冻结 | 3 辅助。逐项映射不改变等长条件或比较矩阵。 |
| `compress_sameOrderType` | 无反例；格 0 至 4，长 0 至 3；1415 | 都不行 | 可冻结 | 3 压缩关键。实算锁定 compress，含空表、相等价和相触。 |
| `sameOrderType_overlaps` | 无反例；格 0 至 4；21316 对，固定长 2，真前件 1106 | 都不行 | 可冻结 | 3 应用。两段共同相交只取决于四个端点的顺序。 |
| `sameOrderType_overlapsList?` | 无反例；格 0 至 4，长 0 至 3；2002225 对，真前件 7675 | 都不行 | 可冻结 | 3 应用。空表为假，非空表逐步取最大低点与最小高点。 |
| `small_model_reduction` | 无反例；格 0 至 4，长 0 至 3；1415 个原输入，另查 22184 个小格表；高阶谓词按序型覆盖精确消去 | 都不行 | 须改 | 3 正项。原式只量化零层价格类型，不能覆盖任意宇宙上的原表。 |

**原草稿合计：可冻结 23，须改 6，须删 0。** 六个修改都属 (c) 范围没有覆盖票面对象；不是 (a) 在原命题的量词内找到反例。所有 29 个原签名均可精化。六战术共跑 174 次，17 次独立闭合，分布在 10 条上。没有前提矛盾或量词颠倒。

### 前提见证与同题核对

以下按表中出现顺序编号，共用的实例一次写全。设价格域为 Fin 4，A=[0,1]，B=[2,3]，C=[0,3]。单元素端点和这些有序区间都能构造。具体核验证据为 Witnesses.lean、checks.log、witnesses.log。

* 1、2：取原区间 A。单射命题的两个输入均取 A，等像前件成立；双对偶无额外前件。
* 3 至 7：包含取 (C,A)，向上对偶缺口及对偶严格升取 (B,A)，对应的向下两项取 (A,B)。这些选择令等价式两侧均真；交换非相等实参可检验方向。Iff 没有隐藏的几何前提。
* 8、9：可取严格嵌入 f : Fin 3 → Fin 4，f(i)=i+1。同像前件取 (1,1)，严格升前件取 (0,1)。
* 10 至 14：10 取同一个源区间 [0,1] 两次；11 取 A；12 取 f 如上、g 为 Fin 4 的恒等、源区间 [0,1]；13、14 取同一 f 和 [0,1]。证明相等是按两端展开，并非没有可取的 bar。
* 15 至 19：嵌入取 Fin 4 的恒等，包含取 (C,A)，向上缺口与严格升取 (A,B)，向下两项取 (B,A)。穷举还覆盖非恒等换价。20、21 分别取 (B,1) 和 (A,2)，阈值改为 B.lo 或 A.hi 后结论两边都变假。
* 22 至 24：三张表都取 [A,B]，自反、对称及传递的全部前件同时成立；按真前件连接的穷举还包括不同价格域、不同列表。25 取 f(i)=i+1、表取 Fin 3 上的 [[0,1],[1,2]]。26 取 [A,B]，四个不同端点；取 [A,A] 见重复价，空表也已覆盖。
* 27、28：两表都取 [A,C] 时，序型一致且交非空；都取 [A,B] 时，序型仍一致但交为空。两区间测试用 overlapsList? 的长 2 分支，已用 Iff.rfl 核对与 overlaps 完全相同。
* 29：n=1，Φ(T,xs) 取 xs.length=1，hΦ 由序型的等长分量给出，hsmall 即其长度前件；原表取 [A]。这是跨域的可满足实例。新签名另以非恒真的 overlapsList? 在 Type 1 的单区间表上实例化。 

标号 C、U、D、S 对应以下基线同题，均已对全限定名执行 #check。C = `Chan.Proofs.PenInvariantsDual.dualBar_contains_iff`；U = `Chan.Proofs.DirectionReadersStructure.gapUp_dualBar`；D = `Chan.Proofs.DirectionReadersStructure.gapDown_dualBar`；S = `Chan.Proofs.PenInvariantsDual.dualBar_strictUp_iff`。第四个的右侧 b.strictUp a 与 a.strictDown b 按定义相同，交换 a、b 又给出 strictDown 一条。四个都是 private，在检查文件用 import all 读取，并非普通公共导入已暴露的四个名字。选用现有证明或公开接口是实施安排，不据此判删。

其余行未在指定基线找到相同陈述。已 #check 的邻近引理：`Chan.Proofs.InterfaceLaws.emb_lt_iff` 专门化到高低端点直接给出两个缺口及 strictAbove、strictBelow，严格升降各需两个比较；`Chan.Proofs.InterfaceLaws.mapBarEmb_overlapsList` 的前提是同一嵌入和非空表，而非任意两张同序型表；`Chan.Proofs.InterfaceLaws.seg_mapEmb_inj`、`Chan.Proofs.InterfaceLaws.dualSeg_inj` 的对象是 Seg，不是 Bar。以上未混算成相同声明。

## 3. 须改与须删

票面第 2 项明列六个保持当且仅当，参照的是主干实际接受的 OrderEmb。草稿共用同一个 u。取 liftFin4 : OrderEmb (Fin 4) (ULift.{1} (Fin 4))，已有重叠定理可以直接应用；其余五条原式均被 Lean 拒绝，新式五条全部通过。票面第 3 项还要求任意线序价格域：旧 small_model_reduction 对 Fin 4 可用，对 ULift.{1} (Fin 4) 明确报 Type 1 与 Type 不匹配。这里都是在原类型的适用范围外暴露了漏项，不是把预期的类型错误计为草稿自身无法精化。Witnesses.lean 用 #check_failure 验证两种边界，并有新定理成功的正对照。

五个换价替换如下；第六个替换沿用相同的 P 与实例。右侧是经过精化的任务草稿证明。

```lean
import Applications
namespace FM14Replacement
open Chan.Defs.Order Chan.Defs.Path Chan.Proofs.InterfaceLaws Chan.Proofs.SymmetryBasics
universe u v
variable {P : Type u} {Q : Type v} [LinearOrder P] [LinearOrder Q]

theorem mapBarEmb_contains (f : OrderEmb P Q) (a b : Bar P) :
    (mapBarEmb f a).contains (mapBarEmb f b) ↔ a.contains b :=
  and_congr (f.le_iff _ _) (f.le_iff _ _)

theorem mapBarEmb_gapUp (f : OrderEmb P Q) (a b : Bar P) :
    gapUp (mapBarEmb f a) (mapBarEmb f b) ↔ gapUp a b := emb_lt_iff f _ _

theorem mapBarEmb_gapDown (f : OrderEmb P Q) (a b : Bar P) :
    gapDown (mapBarEmb f a) (mapBarEmb f b) ↔ gapDown a b := emb_lt_iff f _ _

theorem mapBarEmb_strictUp (f : OrderEmb P Q) (a b : Bar P) :
    (mapBarEmb f a).strictUp (mapBarEmb f b) ↔ a.strictUp b :=
  and_congr (emb_lt_iff f _ _) (emb_lt_iff f _ _)

theorem mapBarEmb_strictDown (f : OrderEmb P Q) (a b : Bar P) :
    (mapBarEmb f a).strictDown (mapBarEmb f b) ↔ a.strictDown b :=
  and_congr (emb_lt_iff f _ _) (emb_lt_iff f _ _)

theorem small_model_reduction {n : Nat}
    (Φ : List (Bar P) → Prop) (φ : List (Bar (Fin (2*n+1))) → Prop)
    (hΦ : ∀ xs ys, xs.length = n → SameOrderType xs ys → (Φ xs ↔ φ ys))
    (hsmall : ∀ ys, ys.length = n → φ ys) :
    ∀ xs, xs.length = n → Φ xs :=
  Fm14Review.small_model_reduction Φ φ hΦ hsmall
end FM14Replacement
```

须删：无。仅有相同宇宙的额外辅助命题可按原范围冻结，因为票面没有单独索取这些辅助接口；不能将它们登记为已覆盖跨宇宙的生产接口。若后来要把 embComp、embDual、embQuantizer 等辅助定义公开给跨层调用者，应一并分离其宇宙参数。

## 4. 遗漏

1. 第 1 项已覆盖。第 2 项的 overlaps 没有在 29 条里重写，已有公共的 `Chan.Proofs.InterfaceLaws.mapBarEmb_overlaps`，已 #check；本项只须列入引用清单。
2. 第 3 项缺少「m ≤ 2n，原表是小表的逐项嵌入像」的存在证书。compress_sameOrderType 只比较序型，不交出能回嵌原域的映射。新 common_bar_model 取 xs=ys 即给该证书；用两张不同表可把已有嵌入自然性传到序型。原归约对任意宇宙的缺口见第 3 节。
3. 第 4 项的反面见证完全缺失。推荐 HasBelow：原表 [[2,2]] 为真，压缩为 [[0,0]] 后为假。见 SMALL-MODEL.md 的可执行 decide 见证。段表扩展是本次新增设计要求，不另算原票遗漏。

## 5. 观察

* 枚举的 31 张保序映射来自 0 ≤ k,l ≤ 4 的全部函数逐个过滤。Fin 0 的空函数和无输入情形都保留；对 0 ≤ n ≤ 3 的列表只量化真实下标，越界的 some 前件必假。本次没有用 Fin 4 的唯一自嵌入代替全映射枚举。
* 端点按每项 lo、hi 展平。矩阵 (i端 ≤ j端) 恰是 SameOrderType 的四项比较逐一排开，另查长度。Lean 调用锁定的 compress 计算实际 cells、映射后的表和 overlapsList?；join_cases.py 从实际端点独立重算矩阵，再检查反向边和传递的第三条边。2,833,148,375 是三元组总域大小，实际逐个检查的双真前件为 55,175，不是执行了二十八亿次谓词计算。
* 对原归约的高阶参数没有枚举若干代表性 Φ 来冒充全称。固定 n 后 hΦ 使每个序型类的真值唯一。若某个原域类没有小格代表，令它为假、其他类为真即为反例；若每个原域类均有代表，hsmall 强制它们全真。这是对界内所有二值赋值的精确消去。n=0,1,2,3 时，原域类数分别为 1、2、26、458，小格代表类数为 1、2、26、818；检查的是逐类包含，不是只比较数量。界外结论另外由 Lean 归约给出。
* 受锁 SmallModel 本身只存 cells 与 length_eq，任意 SmallModel 值未必是某个指定原表的有效压缩。锁定的 compress 确实保序：对已出现且 a<b 的价格，a 本身在去重端点表里，是 b 的低价计数比 a 严格多出的见证。Compression.lean 给出内核通过的草稿，无须改锁。
* 固定价格格与回嵌源域用的 Fin m 不能混用。Fin 1 上的单个点区间长 1，允许 Fin 3 作为搜索格，却不存在 Fin 3 到 Fin 1 的严格嵌入。段表另须处理无界来源跨度，详见 SMALL-MODEL.md。

复核入口：Enumeration.lean、enum.log、join_cases.py、joins.log 对应枚举；Probes.lean、probes.log 对应 174 个战术结果；Checks.lean、checks.log 对应基线名字；Freeze.lean 和 EmbTargets.lean 给出完整替换接口，design-app.log 与 witnesses.log 对应设计证明和跨层对照。
