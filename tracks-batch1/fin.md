# Fin 轨最终稿：期权代替正股（序层与截断）、006 权证底线、期权重的成本（batch1，2026-12-10）

**范围与依据。** 本稿是 Fin 轨第一批陈述按两路反方意见修订后的定稿。对应总计划 v3.1 草案（`/home/workspace/fm/FM-MASTER-PLAN-v3-draft.md`）的以下部分：§3.1 (c)「期权代替正股与多重赋格敞口」；§4.2 的 T-O1（序层证书）、T-O4（下行截断）与「006 到期收益定理」三行；§4.4 的 OF3（零成本不吸收）与 OF6（原典实例）；决策 D2（扩展层防火墙、拆开 T-O1）、D4（成本主状态 C = I − R）、D5（定价核只做看涨，看跌单列，006 底线写成带命名假设的到期收益定理）。§4.2 的虚实度相变、T-O2 度量层、Vega 假背驰、Θ 错位、监视器与三买映射不在本批。

起草稿共 29 条，经两路反方审查：甲路查数学正确性（17 条异议，其中 1 条阻断、5 条重大），乙路查原典、词汇与防火墙（12 条异议，其中 7 条重大）。29 条异议全部成立，逐条照改；没有驳回的异议。处置总表见 §0.2，各条另附「反方意见的处置」。

**约定。**
- 原典只用 `docs/chanlun/text/blog/`。引文写「课号:行号[字符区间]」，逐字照录，标作者归属（缠师正文 / 缠师答疑回复 / 课间解盘 / 网友提问 / 编者注娇注，后两类不作原文）与证据层级：[T1] = 所引片段落在 `formal_math/sources/admit/candidate/tier1_candidate.jsonl` 该行的 author_spans 内；[增补] = 落在 `formal_math/sources/admit-supplement/candidate/supplement_candidate.jsonl` 的 author_spans 内；其余为 [二级]，正文行而未准入的写 [二级·正文未准入]。字符区间按 Python `str.find` 对原行逐一重算过（§9）。保留「基本」「一般来说」「几乎」等限定词。
- 词汇以 `CONTEXT.md` 为准：「重」= ⟨一个标的 S，一个操作级别 ℓ，一份专属筹码 Q⟩（`CONTEXT.md:24`）；无专属筹码的短差属主重仓位（`:26`）；重内单向不穿零（`:29`）；规模 = 该级别容量（`:30`）；Q_amount / Q_units（`:36`）；增长权益 G（`:40`）。
- 标签 U / R(rule) / M(model) / N 同总计划 §3。R 默认指 `R := carryNineRule CarryNineParams.default`（`formal_math/Chan/Defs/Level/CarryNine.lean:181`）。
- 防火墙（D2）：Fin 结论一律不引作原典依据；只依赖比较结果的纯结构件放非 Fin 主题（Tower / Fund）。非 Fin 条目不引用任何 Fin 条目或期权件模块；它们依赖的 #2744、#2746、#2747 纯结构件先经 §1 的 P0 拆出。
- 基线：`origin/main` `3e405c318c`（#2746 已合入）。在途：#2744（head `cbddf5db8d`）、#2747（head `43de74e473`），二者引名一律标「在途」。
- **核验状态**：只读仓库，没有运行 lake、lean、cargo。文中所有「手算」数值都待 `decide +kernel` 或 `norm_num` 核验，清单见 §10。

---

## 0. 统计与处置总表

### 0.1 条目一览（共 31 条：原 29 条全部保留并修订，新增 2 条，删除 0 条）

| 编号 | 题目 | 标签 | 落位 | 预期 | 本轮改动 |
|---|---|---|---|---|---|
| TO1-S1 | 比较程序的自适应证书元引理 | N | Tower | 可证 | 引文补全 |
| TO1-S2 | Zigzag 上默认九段规则第 0 层的带宽证书 | R | Tower | 可证（预期）；w* ∈ [6, 19] 精确值未决 | **限定 Zigzag**；重写下界机理 |
| TO1-S2b | 一般段列上默认九段规则无统一带宽证书 | R | Tower（Refuted） | 可否证（反方手算骨架，待构造与核验） | **新增** |
| TO1-S3 | 折线上整塔切点的比较程序与分层证书 | R | Tower | 存在性可证；规模界未决 | 载体重写 |
| TO1-S4 | 未封顶的中枢延伸判定无带宽证书 | N（walkRow 部分 R） | Tower（Refuted） | 可否证 | 补 033:16 限定；收窄结论 |
| TO1-S4b | 延伸限数（033:16）下中枢判定的带宽局部性 | R（待定义票） | Tower（Open） | 平凡部分可证；主问题未决 | **新增** |
| TO1-S5 | U 层没有统一带宽证书 | U（否定命题） | Tower（Refuted） | 可否证 | 措辞收窄 |
| TO1-S6 | 顶点层证书稳定半径与并列 | N | Tower | 可证 | 改到顶点层 |
| TO1-S7 | 带宽一致不是结构相同的必要条件 | R | Tower（Refuted） | 可否证 | 换非退化见证 iso4 |
| TO1-F1 | 证书传递引理（顶点层） | N | Fin | 可证 | 改到顶点层 |
| TO1-F2 | 带内希腊值中值裕度 ⇒ 保住带宽证书 | N（推论 R） | Fin | 可证；推论随 TO1-S2 | 顶点索引；推论加 Zigzag |
| TO1-F3 | 严格时间衰减拆开跨时刻并列 | N | Fin | 可证 | 加对称前提 |
| TO1-F4 | 结构相同推不出 V 保住全序型证书 | R | Fin（Refuted） | 可否证（手算，待核） | **换非退化见证** |
| TO1-F5 | 正确的等价形式（口径定理） | U | 核心 Tower，实例 Fin | 可证 | 加序型不变前提 |
| TO1-F6 | 保住带内比较的时间衰减仍可改变中枢延伸 | N（walkRow 部分 R） | Fin（Refuted） | 可否证 | 补 033:16 限定；推广到一般 w |
| TO4-1 | 价位止损单的正股损失界（执行层模型） | N + H | Fund | 可证（定义展开） | **撤「原典内生」** |
| TO4-2 | TO4-1 两个市场假设各自不可去 | N | Fund（Refuted） | 可否证 | 背景引文补全 |
| TO4-3 | 结构确认退出不受「入场 − GG」约束 | R | Fund（Refuted 候选） | 未决（倾向可否证） | 预期降级；引文移入 |
| TO4-4 | 期权多头损失 ≤ 权利金 | N | Fin | 可证 | 去冗余前提 |
| TO4-5 | 跳空分支上的风险不对称（最坏情形 ⇔） | N | Fin | 可证；无条件版可否证 | 加 0 < GG |
| E006-1 | 006 权证到期底线定理 | N | Fin | 可证 | ρ、同到期标扩展假设 |
| E006-2 | 例外前件不可去 | N | Fin（Refuted） | 可否证 | 无实质改动 |
| E006-3 | 到期前底线：贴现版可证，未贴现版可失效，经验断言不升格 | M(CRR) + 经验 | Fin | (a)(a′) 可证；(b) 可否证；(c) 不立定理 | **补 (a′) 贴现底线** |
| E006-4 | 006 数值照登 | N | Fin | 可证（算术） | 不裁定一致与否 |
| OF3-1 | 期权重的成本精确分解恒等式 | N | Fin | 可证 | **动作集补全；重的命名选择登记** |
| OF3-2 | 零成本的末态与全程判据 | N | Fin | 可证 | 分末态与逐前缀两版 |
| OF3-3 | 第二相处方照搬到期权重时零成本态不封闭 | N | Fin（对照归 Fund） | 可证 | **按两相重写** |
| OF3-4 | 「零成本后持有并挣筹码」的期限与张数代价 | N | Fin | 可证 | **按两相重写** |
| OF3-5 | 时间价值正性的模型条件 | M(CRR) | Fin | 可证；R = 1 反例可否证 | 无实质改动 |
| OF3-6 | 看跌换月成本方向与看涨不同（单列登记） | M(CRR) | Fin | 欧式反例可否证；美式已有 | 015:976 移出 |
| OF3-7 | 「投入以后就不能再增加」在期权重上的两种读法 | N | Fin | 未决（命名选择） | 改用 Q_units / Q_amount；补加仓张力 |

按预期结论计：可证 18 条（含 TO1-S2 预期可证、TO4-5 与 OF3-5 主体可证）；可否证 9 条（TO1-S2b、S4、S5、S7、F4、F6、TO4-2、E006-2、OF3-6）；未决 4 条（TO1-S3 规模界、TO1-S4b、TO4-3、OF3-7）。E006-3 为混合（两条可证、一条可否证、一条经验断言），计入可证。按落位计：非 Fin 12 条（Tower 9、Fund 3），Fin 19 条（TO1-F5 核心引理在 Tower，计入 Fin）。

### 0.2 反方意见处置总表

甲 = 数学正确性反方；乙 = 原典、词汇与防火墙反方。全部「照改」，没有驳回。两处在照改之外略有偏离，已注明。

| 号 | 条目 | 级别 | 处置 |
|---|---|---|---|
| 甲-1 | TO1-S2 | 阻断 | 照改：限定 Zigzag；一般段列版另立 TO1-S2b；下界机理按 w = 5 时 [7] 对 [9] 改写；引 `BlockLengthBounds.lean`。偏离：反方估上界「约 20」，本稿按读数范围记 ≤ 19 |
| 甲-2 | TO1-F3 | 重大 | 照改：加 `Q v u`（Band 对称时自动满足）；改到顶点层 |
| 甲-3 | TO1-F5 | 重大 | 照改：加序型不变前提 `hOut`；约束集含长度、方向、来源；核心引理移非 Fin |
| 甲-4 | TO1-S6 | 重大 | 照改：半径定义在折线顶点上，并列只算不同顶点；`WithTop ℚ`；`tie_sharp` 的扰动保持折线合法 |
| 甲-5 | TO1-F4 | 重大 | 照改：Q 改为全序型证书；旧 2 段见证撤回。偏离：反方建议「smallmodel 搜索、核实前标未决」，本稿手算出 4 段有切点有中枢的见证，标「可否证（手算，待核）」 |
| 甲-6 | TO1-S3 | 重大 | 照改：比较树在折线顶点下标上查询，叶子只输出纯数据；`hrow` 按层深与下层切点量化；「平凡」改为「由 `towerStructIso_of_sameSegOrderType` 推出」，并注明须双向查询 ≤ 才能识别并列 |
| 甲-7 | E006-3 | 小 | 照改：补 (a′)；(b) 改述为「只差一个贴现因子」；(a) 注明是 `euroCall_ge_intrinsic` 的推论 |
| 甲-8 | TO1-S5 | 小 | 照改：结论收窄为「U 层没有统一带宽证书」；「全序型最强」不再主张 |
| 甲-9 | TO1-S7 | 小 | 照改：主见证换 iso4A/iso4B；iso2 版保留并注明退化 |
| 甲-10 | TO1-S4 | 小 | 照改：删「买卖点各项不能用带宽证书」；离核位置改 j ∈ {w+2, w+3}；改用 `segsOfPricesNat` |
| 甲-11 | TO1-F1/F2 | 小 | 照改：τ、st 改顶点索引；状态类型泛化；期权像用 `segsOfPts` 按 min/max 构造，另要求相邻对保持；F2 推论加「期权像是 Zigzag」 |
| 甲-12 | OF3-7 | 小 | 照改：(乙) 改为「外部资金不增」（Q_amount），短差回补由卖出所得支付，不计；寿命引理加 π′ > 0 |
| 甲-13 | OF3-2 | 小 | 照改：分末态版与逐前缀版 |
| 甲-14 | TO4-5 | 小 | 照改：加 0 < GG，取 X_S = 0；自洽性说明写明 C(9)、C(10) 是较晚时刻的价格 |
| 甲-15 | TO4-4 | 小 | 照改：去掉 hX；费用统一按每张；有限责任写进定义（放弃权） |
| 甲-16 | TO4-3 | 小 | 照改：预期改「未决（倾向可否证）」 |
| 甲-17 | OF3-1 | 小 | 照改：K、N 取逐步状态；短差加 m ≤ N；容量 cap 进结构 |
| 乙-1 | TO1-S4（连带 F6） | 重大 | 照改：引 033:16 [T1]；结论限于未封顶的代码 `window?`；另立 TO1-S4b；F6 同步加限定 |
| 乙-2 | TO4-1 | 重大 | 照改：改标「执行层命名选择 + H 层命名假设」；018:64、033:48 移到 TO4-3；022:636 引全 |
| 乙-3 | 防火墙 | 重大 | 照改：新增 §1 P0 拆出任务；非 Fin 条目只依赖拆出后的模块；TO1-S6 删去对 Fin 条目的引用 |
| 乙-4 | OF3-1 | 重大 | 照改：补 `partialExit`、先买后卖短差、第二相 `earn`；031:28 引全 |
| 乙-5 | OF3-2/3/4 | 重大 | 照改：按两相重写；正股对照改为「零成本 + 挣股票」，引 Fund 轨 G4a/G4b；OF3-4 改为「持有并挣筹码」 |
| 乙-6 | OF3-1/7 | 重大 | 照改：OF3-1 登记期权重的四项命名选择（品种续接、声部、容量口径、G 记账）；OF3-7 改用 Q_units / Q_amount |
| 乙-7 | OF3-7（连带 OF3-6） | 重大 | 照改：补 015:976 加仓句与 031:24 后半句；「原典沉默」改为「对换月沉默，对权证加仓有张力」；026:34 引全 |
| 乙-8 | 引文区间 | 小 | 照改：全部按实际引文重算（§9）；对 D5 的转述改正 |
| 乙-9 | 072:40 | 小 | 照改：引全行；「形态学只经比较读价」标为推论，适用范围排除背驰 |
| 乙-10 | 068:38 | 小 | 照改：补「还可以取负值」；有限责任与价格下界 0 写成命名的制度假设 |
| 乙-11 | TO4-2 | 小 | 照改：074:50 补条件句；补 074:46；031:16 注明透资强平语境，只作旁证 |
| 乙-12 | E006 | 小 | 照改：ρ 与同到期标为扩展假设；E006-4 不裁定；E006-3(b) 写明不构成对 006:42 的反证 |

---

## 1. 前置任务 P0：纯结构件拆出（防火墙，非陈述）

按 D2，#2744、#2746、#2747 放在 Tower、Signal、Base、Option 下的期权件将在第三批合入后统一迁入 `Fin`。下列名字只依赖比较结果，本稿的非 Fin 条目要用，迁移票里须列为「不迁 Fin」，并先拆到非 Fin 的 Tower 模块（建议 `formal_lab/ChanLab/Proved/Tower/OrderType.lean` 与 `…/Tower/OrderTypeWitnesses.lean`，命名空间 `ChanLab.Tower`）：

| 来源 | 名字 | 现位置 |
|---|---|---|
| #2746（main） | `segEnd`、`SameSegOrderType`、`StructIso`、`TowerStructIso`、`common_seg_model`、`structIso_of_mapEmb`、`structIso_symm`、`structIso_trans`、`structIso_of_sameSegOrderType`、`towerStructIso_of_sameSegOrderType` | `Proved/Option/RatioStructIso.lean:88/97/108/169/1192/1311/1328`，命名空间 `ChanLab.Option.Ratio` |
| #2746（main） | `mkSegNat`、`segsOfPricesNat`、`iso2A`…`iso5B`、`iso2A_iso2B_structIso`、`iso2A_iso2B_towerStructIso`、`iso3A_iso3B_nontrivial_witness`、`iso4A_iso4B_cut_witness`、`iso5A_iso5B_thirdBuy_witness` | `Proved/Option/RatioWitnesses.lean:26/34/55–84/358/395/414/434/456`。该文件导入 `RatioMonotone` 与 `RatioHomogeneityParity`（期权内容），所以纯见证须拆成单独文件 |
| #2746（main） | `StructIsoImpliesOrderType_refuted` | `Refuted/Option/StructIsoImpliesOrderType.lean` → `Refuted/Tower/` |
| #2747（在途） | `segsOfPts`（多态价格折线构造） | `Signal/…`（diff 约 3569 行） |
| #2744（在途） | `o2_first_rewrite_prefix_exact`、`o2_first_rewrite_touches_GG_seg`、`r2EqGGRewriteWit7`、`r2_eq_GG_rewrite_witness` | `Proved/Tower/OptionCallReplacement.lean`；同文件含 `callIntrinsic` 等期权件，须拆开 |

P0 完成前，非 Fin 条目只写「依赖拆出后的 Tower 模块」，不直接 import `ChanLab.Option.*` 或期权件文件。主线 `formal_math/Chan/Proofs/SymmetryBasics.lean:54` 的 `SameOrderType` 与 `common_bar_model` 在 K 线表层，本来就是非 Fin，可以直接用。

---

## 2. 共用载体

```lean
-- (1) 段层：一般段列上的端点下标与带内一致
abbrev EIdx := Nat × Fin 4                    -- (段号, 端点类)；端点类同 segEnd：0 lo / 1 hi / 2 entry / 3 exit
def Band (w : Nat) (a b : EIdx) : Prop := a.1 ≤ b.1 + w ∧ b.1 ≤ a.1 + w
def AgreeOn (Q : EIdx → EIdx → Prop) (xs : List (Seg A)) (ys : List (Seg B)) : Prop :=
  xs.length = ys.length ∧
  (∀ i x y, xs[i]? = some x → ys[i]? = some y → x.dir = y.dir ∧ x.source = y.source) ∧
  ∀ a b, Q a b → ∀ x x' y y', xs[a.1]? = some x → xs[b.1]? = some x' →
    ys[a.1]? = some y → ys[b.1]? = some y' →
    (segEnd x a.2 ≤ segEnd x' b.2 ↔ segEnd y a.2 ≤ segEnd y' b.2)
-- AgreeOn (fun _ _ => True) xs ys ↔ SameSegOrderType xs ys          （定义展开）
def IsZigzagList (ys : List (Seg B)) : Prop :=
  ys.IsChain (fun a b => a.dir ≠ b.dir) ∧ ∀ p ∈ ys.zip ys.tail, p.1.zigEnd = p.2.zigStart   -- 同 Zigzag（Alt/Zigzag.lean:24）

-- (2) 顶点层：价格折线（相邻严格、方向逐段交替）
structure Poly (P : Type) [LinearOrder P] (n : Nat) where
  e   : Fin (n+1) → P
  alt : ∀ t : Fin n, e t.castSucc ≠ e t.succ ∧ (相邻两段方向相反)
def Poly.segs (p : Poly P n) : List (Seg P) := segsOfPts (List.ofFn p.e)   -- #2747 segsOfPts（在途，P0 拆出）
-- 折线的每个 segEnd 都是某个顶点：段 i 的四类端点落在顶点 i 或 i+1
def VBand (w : Nat) (u v : Fin (n+1)) : Prop := u.val ≤ v.val + w ∧ v.val ≤ u.val + w
def VAgree (Q : Fin (n+1) → Fin (n+1) → Prop) (e : Fin (n+1) → P) (e' : Fin (n+1) → P') : Prop :=
  ∀ u v, Q u v → (e u ≤ e v ↔ e' u ≤ e' v)
lemma agreeOn_of_vagree (p : Poly P n) (p' : Poly P' n) :
  VAgree (VBand (w+1)) p.e p'.e → AgreeOn (Band w) p.segs p'.segs     -- 段号差 ≤ w 的两段，顶点距 ≤ w+1
lemma poly_isZigzag (p : Poly P n) : IsZigzagList p.segs

-- (3) Fin 侧：逐顶点定价像（τ 按顶点取值，同一顶点只有一个时间状态）
def optPoly {T} (V : T → ℝ → ℝ) (τ : Fin (n+1) → T) (e : Fin (n+1) → ℝ) : Fin (n+1) → ℝ := fun t => V (τ t) (e t)
def VPreserves (Q) {T} (V : T → ℝ → ℝ) (τ : Fin (n+1) → T) (e : Fin (n+1) → ℝ) : Prop := VAgree Q e (optPoly V τ e)
```

顶点层是对甲-4、甲-11 的统一处理：在 `EIdx` 上，上升段 lo = entry、相邻段共端这类结构等式会被误算为「并列」，时间状态也会在同一顶点的不同端点类上取不同值。折线的端点类都映到顶点，这两个问题同时消失。一般段列（entry/exit 不必是顶点）只在 TO1-S2、S2b、S3、S5 中出现，那里仍用 `EIdx`。

---

## 3. T-O1 非 Fin 条目（topic Tower）

### TO1-S1 比较程序的自适应证书元引理

**落位**：`formal_lab/ChanLab/Proved/Tower/QueryCert.lean`，非 Fin。

**载体与命题草图**
```lean
inductive CmpTree (ι α : Type) where
  | leaf : α → CmpTree ι α
  | ask  : ι → ι → (Bool → CmpTree ι α) → CmpTree ι α      -- 查询 x a ≤ x b，按结果分支
def CmpTree.eval  [LinearOrder P] : CmpTree ι α → (ι → P) → α
def CmpTree.trace [LinearOrder P] : CmpTree ι α → (ι → P) → List (ι × ι)
def AgreeOnPairs (L : List (ι × ι)) (x : ι → P) (y : ι → Q) : Prop :=
  ∀ p ∈ L, (x p.1 ≤ x p.2 ↔ y p.1 ≤ y p.2)
theorem CmpTree.eval_trace_eq_of_agree (T : CmpTree ι α) (x : ι → P) (y : ι → Q)
    (h : AgreeOnPairs (T.trace x) x y) : T.eval y = T.eval x ∧ T.trace y = T.trace x
```

**精确中文**：只通过两两比较读取输入的程序，若另一输入在本次运行实际查询过的每一次比较上结果相同，则两次运行走同一路径，输出相同，查询序列也相同。这个证书是运行轨迹，依赖程序写法（短路、求值次序不同则轨迹不同），所以「实际查询的比较」必须相对一个指定的比较程序来说。TO1-S2 的带宽证书是非自适应的（查询集不依赖输入），本条是一般的自适应版本。

**标签**：N｜非 Fin。**预期**：可证。

**原典依据**（只用于说明「形态学对象由价位比较判定」这一推论的出处；该推论不是原文）
- 072:40[0–98]（缠师正文）[T1]：「所谓形态学、动力学，其实很好分辨，任何涉及背驰的，都是动力学的范围，背驰是动力学的基本点之一。另外，中枢、走势的能量结构之类的东西，也属于动力学。而形态学，就是中枢、走势类型、笔、线段之类的东西。」
- 018:24[115–171]（缠师正文）[T1]：「则，中枢的区间就是（max（a2,b2,c2），min（a1,b1,c1））而实际上用目测就可以，不用这么复杂。」
- **推论（标明非原文）**：072:40 列为形态学的对象（中枢、走势类型、笔、线段）只需价位之间的比较即可判定，018:24 的中枢区间公式也只用 max 与 min。同行明说背驰以及中枢、走势的能量结构属动力学，不在「只经比较」的范围内。所以 StructIso 中依赖背驰与力度的分量（一、二类买卖点）不在本组适用范围内，除非另加力度保序前提。

**证明思路**：对 T 归纳。leaf 平凡。`ask a b k` 时 `trace x` 以 (a, b) 开头，h 给出 `x a ≤ x b ↔ y a ≤ y b`，两侧进入同一分支 `k (decide …)`；把 h 限制到轨迹尾部，对子树用归纳假设。约十行，不需要 mathlib 重型引理。

**反方意见的处置**：乙-9 照改，072:40 引全行，「只经比较读价」标为推论并排除背驰。甲路对本条无异议。

---

### TO1-S2 Zigzag 上默认九段规则第 0 层的带宽证书

**落位**：`Proved/Tower/QueryCert.lean`（或 `BandCert.lean`），非 Fin；依赖 P0 拆出的 `segEnd`。

**载体与命题草图**
```lean
abbrev R := carryNineRule CarryNineParams.default
-- 引理 A：带宽 1 的一致把共端交替性传过去（共端 = range 端点相等，方向逐段相同）
theorem isZigzag_of_agree_band1 (xs : Zigzag A) (h : AgreeOn (Band 1) xs.toAltSeq.items ys) : IsZigzagList ys
-- 引理 B：rank 局部性（Zigzag 上）
theorem carryScore_local_zigzag (xs : Zigzag A) (ys) (hZ : IsZigzagList ys) (h : AgreeOn (Band 19) xs.toAltSeq.items ys) :
  ∀ past i j, carryScore CarryNineParams.default xs.toAltSeq.items past i j = carryScore CarryNineParams.default ys past i j
-- 引理 C：去掉 map 形式的行走不变（推广 Invariance.lean:51 walkRow_map_invariant 与 RowInvariance.lean:25）
theorem walkRow_eq_of_rank_eq (hlen : xs.length = ys.length)
    (hrank : ∀ past i j, r.rank k xs past i j = r.rank k ys past i j) : walkRow r k xs past i = walkRow r k ys past i
-- 主命题
theorem carryNine_row_bandCert_zigzag : ∃ w : Nat, 1 ≤ w ∧
    ∀ {A B : Type u} [LinearOrder A] [LinearOrder B] (xs : Zigzag A) (ys : List (Seg B)),
    AgreeOn (Band w) xs.toAltSeq.items ys →
      (∀ k past i, walkRow R k xs.toAltSeq.items past i = walkRow R k ys past i) ∧
      ∀ k, confirmedRow R k xs.toAltSeq.items = confirmedRow R k ys
-- w* := 最小这样的 w；预期 6 ≤ w* ≤ 19
```

**精确中文**：在共端交替段列（Zigzag）上，默认九段规则第 0 层的切点行与已确认行，只依赖段号相差不超过 w 的端点之间的比较，w 与序列长度无关；另一侧只需是带宽 w 内比较一致的任意段列（由引理 A，它自动是 Zigzag）。这是比全序型（`SameSegOrderType`）严格弱的证书，来源是 Zigzag 上的块长上界。在一般段列上不成立，见 TO1-S2b。

**标签**：R(carryNine default)｜非 Fin。

**预期**：可证（预期，待 Lean）。w* 的精确值未决：下界 w* ≥ 6 由 TO1-S4 族在 w = 5 时给出（手算）；上界按读数范围估计 w* ≤ 18，保守记 19。精确值先用 smallmodel 穷举。

**原典依据**：072:40[0–98]（缠师正文）[T1]、018:24[115–171]（缠师正文）[T1]，用法同 TO1-S1（推论，非原文）。下界 6 与 033:16[113–196]（缠师正文）[T1] 的延伸封顶同数：「一般来说，中枢的延伸不能超过5段，也就是一旦出现6段的延伸，加上形成中枢本身那三段，就构成更大级别的中枢了。」代码的九段封顶（3 + 6）是这一条的实现；本条只引作数值对照，不据此推出定理。

**代码依据**（均在 main）：
- `formal_lab/ChanLab/Proved/Tower/BlockLengthBounds.lean`：`zigzag_firstSeedFrom_le_succ`（:154，Zigzag 上 seed ∈ {i, i+1}）、`nineAt_of_window_nine_joined`（:225，共端九段必升级，Zigzag 上没有普通九段封顶块）、`zigzag_ordinary_block_length_le_nine`（:375，普通块 3 ≤ j − i ≤ 9）、`zigzag_upgrade_block_length_le_19`（:451，升级块 3 ≤ j − i ≤ 19，紧）。
- `CarryNine.lean`：`carryClass`（:144）、`earlyTimingPullback`（:115）、`carryScore`（:168）；rank 不读 `past`（`_past` 未用）。
- `Invariance.lean:51` `walkRow_map_invariant`、`RowInvariance.lean:25` `confirmedWalk_map_invariant`（要求 ys = xs.map ϕ 形式，引理 C 去掉这一形式）。

**证明思路**
1. 引理 A：共端是相邻两段的 range 端点相等（段号差 1、端点类 0/1），相等 ⇔ 两向 ≤ 同真，AgreeOn (Band 1) 把它传过去；方向由 AgreeOn 的第二项逐段相同，交替性随之传递。
2. 引理 B：固定起点 i。
   - `carrySeed?` = `firstSeedFrom xs i`，在 Zigzag 上取值只由 `window? i (i+3)` 与 `window? (i+1) (i+4)` 决定（`zigzag_firstSeedFrom_le_succ`），读 [i, i+4)。
   - j ≤ i+19 时，`carryClass` 各分支只读下标在 [i, i+19) 内的段：`window? seed cap` 与 `nineAt` 读 [seed, seed+9)；`earlyTimingPullback` 在 `xs.take j` 上读前枢窗口、离开段 k 与回抽段 k+1，再由 Zigzag 前缀上的 `firstSeedFrom (k+1) ∈ {k+1, k+2}` 读后枢窗口 [n, j)；`blockExtWithin` 读 `xs.extract i j`；coreBroken 分支读 `window? seed j` 与 `xs[j]`，此时 j < seed + 9 ≤ i + 10。`carryScore` 另扫描 t < j 的 `carryClass`，范围不变。
   - j > i+19 时，两侧 `carryClass` 都为 none：xs 侧由两条块长界，ys 侧先由引理 A 得 Zigzag 再用同两条界。这一步不需要任何比较。
   - 所以 rank 只依赖段号差 ≤ 18 的比较，Band 19 足够（保守）。
3. 引理 C：仿 `walkRow_map_invariant` 的证明，对 `ends`、`preferred`、`winners` 逐项改写；`confirmed` 同理（`carryScore` 与 `atCarryCap` 局部）。
4. 下界：TO1-S4 族在 w = 5 时（10 个顶点，9 段），xs = 100 + 37·[t 奇] + 6t 的首个离核段为 j = 7（coreBroken，j < 9），walkRow = [7]；ys = 70 + 37·[t 奇] + t 的 9 段全部触核，`window? 0 9` 存在，Zigzag 上 `nineAt` 必真，`carryClass ys 0 9 = some 1`，walkRow = [9]。两侧带宽 5 内比较一致（奇位减偶位：xs ≥ 37 − 36 = 1，ys ≥ 31），所以 w* ≥ 6。w ≤ 4 时同族给出 [j] 对 []（j ∈ {w+2, w+3}）；w = 6 时两侧都在 9 处升级截块，walkRow 相同，与 w* ≥ 6 相容。

**反方意见的处置**
- 甲-1（阻断）照改：对任意段列的原命题为假，现限定 Zigzag（xs 取 Zigzag，ys 经引理 A 自动为 Zigzag），反例另立 TO1-S2b。起草稿要补的「不成核段内同向段两两不交且单调」在一般段列上不成立、在 Zigzag 上用不着，已删。下界机理按反方核算改写：w = 5 时是 [7] 对 [9]，不是「一边为空」。上界按读数范围记 ≤ 19（反方估约 20）。
- 乙-3 照改：`segEnd` 等经 P0 拆出后引用。
- 乙-1 关联：下界与 033:16 同数，只作数值对照。

---

### TO1-S2b 一般段列上默认九段规则没有统一带宽证书（新增，Refuted）

**落位**：`Refuted/Tower/`，非 Fin。

**载体与命题草图**
```lean
theorem carryNine_no_bandCert_general : ∀ w : Nat, ∃ xs ys : List (Seg ℚ),
  AgreeOn (Band w) xs ys ∧ walkRow R 0 xs [] 0 ≠ walkRow R 0 ys [] 0
-- 族（反方甲手算骨架，方向从 ↑ 起逐段交替；上升段 entry = lo、exit = hi，下降段反之；两侧 source 逐位相同）：
--   s0 = [0,100]↑，s1 = [40,100]↓，s2 = [40,60]↑      首三段成核，核 [40,60]
--   s3 = [50,70]↓（触核），s4 = [61,80]↑（离核），s5 = [62,62.5]↓（回抽不回核：thirdAt .up 于 k = 4）
--   r_i（i = 1..L，下标 5+i，L := w+4）：互不相交、缓慢上升的小区间，全部 < 90，任意相邻三段不成核
--   p0, p1, p2（下标 n, n+1, n+2，n := 6+L）：三段互相重叠的后枢，xs 取 [91,96]、[91.5,95.5]、[92,95]
--   ys：下标 ≤ 5+w 的段与 xs 逐值相同；其后的 r_i 改用大步长上升（仍互不相交、全部 < 210），后枢整体平移到 [210,215] 附近
```

**精确中文**：不共端的交替段列上，默认九段规则的途径二（`earlyTimingPullback`）在离开点之后经 `firstSeedFrom` 越过任意长的不成核游程，再拿前枢与后枢比较 `expandsWith`，比较距离不受控。所以任意给定的带宽 w 都不足以确定第 0 层切点。这说明 TO1-S2 的 Zigzag 前提不可去掉，也说明上层（粗化后的段列一般不共端）的带宽证书不能由 TO1-S2 直接得到。

**标签**：R(carryNine default)｜非 Fin。**预期**：可否证（反方手算骨架；具体数值按上式取定后待 `decide +kernel` 核）。

**原典依据**：无（代码行为的否证，不涉原典主张）。

**最小反例（机理）**：
- xs 侧：前枢 z = `window? 0 4`（核 [40,60]），离开段 k = 4，回抽 s5 不回核；`firstSeedFrom xs 5 = n`（游程不成核）；后枢核 [92,95] 在前枢核之上、外缘与 z 的 zZone 外缘相交，判 expansionUp，`expandsWith` 真，cover = 3 ≤ 9。于是 `carryClass xs 0 (n+3) = some 1`，`carryScore` = 2；另有 j = 4 的 coreBroken 普通块（score 0）。winners = [n+3]。
- ys 侧：后枢外缘在 z 外缘之上，判 separatedUp，途径二不成立，只剩 (4, 0)，winners = [4]。
- 带内一致：下标 ≤ 5+w 的段两侧逐值相同；其余带内比较两侧都是「后段整体高于前段」；s0、s1 的上沿 100 与后枢、ys 的改步游程段号差都 > w。所以 `AgreeOn (Band w) xs ys` 成立，而 walkRow 一侧以 n+3 开头，另一侧以 4 开头。

**反方意见的处置**：本条按甲-1 的修法新立，构造照录甲路给出的骨架；zZone 外缘取值与 `blockExtWithin` 的判定按甲路手算，待 Lean 核。

---

### TO1-S3 折线上整塔切点的比较程序与分层证书

**落位**：`Proved/Tower/QueryCert.lean`，非 Fin。

**载体与命题草图**
```lean
-- 比较树在折线顶点下标上查询；叶子只输出纯数据，不携带 Seg 的区间证明，也不需要在下标类型上装序
-- (i) 存在性
theorem canonicalCuts_cmpTree_exists (n : Nat) (dir : CoarseDirPolicy) :
  ∃ T : CmpTree (Fin (n+1)) (List (List Nat)), ∀ p : Poly ℚ n, T.eval p.e = canonicalCuts R dir p.alt
-- (ii) 粗化的比较实现：块 [i, j) 的凸包 lo/hi 取自块内某顶点（argmin/argmax），每次取 min/max 是一次比较
theorem coarsen_cmpTree (i j : Nat) :
  ∃ T : CmpTree (Fin (n+1)) (Option (Fin (n+1) × Fin (n+1))),
    ∀ p : Poly ℚ n, T.eval p.e = blockHullVertices p i j ∧ ∀ q ∈ T.trace p.e, q.1 ∈ blockVerts i j ∧ q.2 ∈ blockVerts i j
-- (iii) 分层复合：每层行走树以下层切点为参数（上层段的端点是基底顶点）
theorem tower_cmpTree_layered
    (hrow : ∀ (k : Nat) (below : List (List Nat)), ∃ T : CmpTree (Fin (n+1)) (List Nat),
      ∀ p : Poly ℚ n, lowerCuts p k = below → T.eval p.e = walkRow R k (stageItems p k) [] 0) :
  ∃ T, ∀ p, T.eval p.e = canonicalCuts R dir p.alt ∧ T.trace p.e = 各层行走查询（经 argmin/argmax 拉回基底顶点）++ 凸包查询
-- 推论（由 TO1-S1）：AgreeOnPairs (T.trace p.e) p.e p'.e → canonicalCuts R dir p'.alt = canonicalCuts R dir p.alt
```

**精确中文**：在价格折线上，整塔切点可以写成一个在顶点下标上查询的比较程序。存在性由 #2746 的 `towerStructIso_of_sameSegOrderType` 推出：切点表只依赖端点序型，而全比较树（对每对顶点两个方向都查询 ≤，才能识别并列）能确定序型。有内容的是分层构造：凸包的 argmin/argmax 把上层段的端点拉回基底顶点，逐层用 CmpTree 的 bind 复合；整塔证书 = 各层行走的查询（拉回到基底顶点）∪ 凸包计算自身的查询。

**标签**：R(carryNine default)｜非 Fin。

**预期**：(i)(ii)(iii) 可证；查询集规模界未决。第 1 层起上层段列一般不共端，TO1-S2b 的机制可以出现，块长在基底段号上没有一致上界（总计划 T-O5(b)「第 1 层起无一致上界」）。预计只能得到分层证书：上层按上层段号计带宽，另加凸包 argmin 的证明。

**原典依据**：无（纯构造）。

**代码依据**：`Invariance.lean:90` `ascend_mapStageEmb`、`:136` `canonicalCutsGo_mapStageEmb`（OrderEmb 版逐层归纳骨架）；`Evaluator.lean:42` `canonicalCutsGo`；`Rule.lean` `BlockRule.coarsen`（`hullInterval` 由 min/max 折叠）；P0 拆出的 `common_seg_model`（`RatioStructIso.lean:1192`）与 `towerStructIso_of_sameSegOrderType`（`:1328`，需 AltSeq，折线满足）。

**证明思路**：CmpTree 是单子（bind = 在叶子处接续）。(ii) 把 `foldl min/max` 逐步写成 ask，输出下标。(iii) 按 `canonicalCutsGo` 的燃料归纳，每层先跑凸包树得到上层段的端点下标，再 bind 该层行走树；轨迹包含关系逐层累积。(i) 也可直接取全比较树加 `towerStructIso_of_sameSegOrderType`。

**反方意见的处置**：甲-6 照改。原写法要在 `EIdx` 上装一个由 x 诱导的序（x 有并列时还不是线性序），叶子又携带依赖 x 的区间证明，进不了 Lean。现改为在 `Fin (n+1)` 顶点下标上查询、叶子输出纯数据；`hrow` 按层深与下层切点量化；「对一切 InterfaceLaws 规则存在性平凡」改为「由 `towerStructIso_of_sameSegOrderType` 推出（需 AltSeq），比较树须双向查询以识别并列」。

---

### TO1-S4 未封顶的中枢延伸判定没有带宽证书（Refuted）

**落位**：`Refuted/Tower/`，非 Fin；见证用 P0 拆出的 `segsOfPricesNat`。

**载体与命题草图**
```lean
def sawNat (w δ B : Nat) : List Nat := (List.range (w+5)).map fun t => B + (6*(w+1)+1) * (t % 2) + δ * t
theorem window_no_bandCert (w : Nat) :
  let xs := segsOfPricesNat (sawNat w 6 100); let ys := segsOfPricesNat (sawNat w 1 70)
  AgreeOn (Band w) xs ys ∧ (Center.window? xs 0 (w+4)).isNone ∧ (Center.window? ys 0 (w+4)).isSome
-- w = 2：xs = segsOfPricesNat [100,125,112,137,124,149,136]，ys = segsOfPricesNat [70,90,72,92,74,94,76]
-- 同族的 walkRow R 0 · [] 0：w ≤ 4 时 xs 为 [j]（j ∈ {w+2, w+3}）、ys 为 []；w = 5 时 [7] 对 [9]；w ≥ 6 时两侧相同
```

**精确中文**：代码中的中枢延伸判定 `window?`（`Center.lean:82`）拿首三段的核逐段比较之后的每一段，不设延伸段数上限。带宽 w 内的比较全部一致时，累积漂移仍可使远处一段在一侧离核、在另一侧仍触核，所以 `window?` 没有任何带宽证书，只能用自适应轨迹证书（TO1-S1、S3）。这一结论只针对未封顶的 `window?`：族中 ys 的延伸段数为 w+1，w ≥ 5 时已越出 033:16 所说「一般来说」的延伸上限。原典口径下封顶的中枢判定另见 TO1-S4b。贪心中枢（`greedyCenters`）建立在 `window?` 之上，预期同样没有带宽证书，待核。买卖点各项是否带宽局部，本条不作结论。

**标签**：N（`window?` 是规则无关的主线定义）；walkRow 部分为 R(carryNine default)｜非 Fin。

**预期**：可否证（具体见证，手算，待 `decide +kernel`）。

**原典依据**
- 020:56[0–47]（缠师正文）[T1]：「缠中说禅走势中枢中心定理一：走势中枢的延伸等价于任意区间[dn，gn]与[ZD，ZG]有重叠。」原文没有讲延伸长度。
- 033:16[113–196]（缠师正文）[T1]：「这种情况，只要对中枢延伸的数量进行限制，就可以消除多义性，一般来说，中枢的延伸不能超过5段，也就是一旦出现6段的延伸，加上形成中枢本身那三段，就构成更大级别的中枢了。」
- 本条的结论是关于代码 `window?` 的：主线 `window?` 没有实现 033:16 的延伸限数。

**最小反例**（w = 2）
- xs 段：[100,125]、[112,125]、[112,137]、[124,137]、[124,149]、[136,149]。首三段核 [112,125]；第 3、4 段低点 124 ≤ 125 触核；第 5 段 [136,149] 离核。`window? xs 0 6 = none`，`window? xs 0 5 = some`。
- ys 段：[70,90]、[72,90]、[72,92]、[74,92]、[74,94]、[76,94]。核 [72,90]，各段低点 74、74、76 ≤ 90，全部触核，`window? ys 0 6 = some`。延伸 3 段，在 033:16 的上限内。
- 带宽 2（顶点距 ≤ 3）内比较一致：两侧奇位顶点都高于偶位顶点（xs 最小差 19 − 18 = 1，ys 最小差 16）；同奇偶的顶点都随 t 递增；方向逐段交替相同；source 都取 `segsOfPricesNat` 的同一常量。
- 一般 w：首三段核为 [B+2δ, B+A+δ]（A = 6(w+1)+1）；之后各段的低点是偶位顶点 B + δv。xs 侧（δ = 6）偶位顶点 v 满足 B + 6v > B + A + 6 即 v ≥ w+3 时离核，首个离核段 j = v − 1，v 取 ≥ w+3 的最小偶数，所以 j ∈ {w+2, w+3} ≤ w+3（最后一段）。ys 侧需 v > 6w+8，族内不离核。带内（顶点距 ≤ w+1）奇减偶 ≥ A − 6(w+1) = 1 > 0。
- walkRow：w ≤ 4 时 xs 在 j 处 coreBroken 截块（j < 9），ys 全部触核且不到 9 段，无块；w = 5 见 TO1-S2；w ≥ 6 时两侧都在 9 处升级截块。

**反方意见的处置**
- 甲-10 照改：删去「StructIso 的买卖点各项不能用带宽证书」（未证；Zigzag 上块长 ≤ 19，这些信号可能带宽局部）；离核位置改为 j ∈ {w+2, w+3}；不存在的 `segsOfPrices` 改为 `segsOfPricesNat`，命题对 ℕ 陈述。
- 乙-1 照改：删去「距离不受限」的原典表述，补引 033:16 [T1]；注明 w ≥ 5 的族越出原典延伸上限，结论只对未封顶的 `window?` 成立；另立 TO1-S4b。

---

### TO1-S4b 延伸限数（033:16）下中枢判定的带宽局部性（新增，Open）

**落位**：`Open/Tower/`，非 Fin。须等 D1 的中枢极大性定义票与 033:16 桥（总计划 D1 桥 2）给出封顶后的中枢定义，本条不另造定义。

**载体与命题草图**
```lean
-- 平凡部分：截断窗口只比较 [s, s+8) 内的段
def windowCapped? (xs : List (Seg P)) (s t : Nat) : Option (Center P) := if t ≤ s + 8 then Center.window? xs s t else none
theorem windowCapped_bandCert : AgreeOn (Band 7) xs ys → ∀ s t, (windowCapped? xs s t).isSome = (windowCapped? ys s t).isSome
-- 主问题（参数为定义票给出的封顶中枢序列 greedyCentersCapped，「第 6 段延伸」改记高一级中枢）
def CappedCentersBandLocal : Prop := ∃ w, ∀ (xs : Zigzag A) ys, AgreeOn (Band w) xs.toAltSeq.items ys →
  greedyCentersCapped xs.toAltSeq.items = greedyCentersCapped ys
```

**精确中文**：按 033:16，中枢延伸「一般来说」不超过 5 段，第 6 段延伸构成更大级别的中枢。只看单个窗口时，封顶后的判定只比较相距不超过 7 段的段，带宽 7 平凡足够。有内容的问题是：按这一规则逐个切出的中枢序列在 Zigzag 上是否带宽局部。

**标签**：R（封顶中枢规则，待定义票）｜非 Fin。**预期**：平凡部分可证；主问题未决，倾向可证，先用 smallmodel 搜反例。

**原典依据**：033:16[113–196]（缠师正文）[T1]，引文见 TO1-S4，「一般来说」保留。

**证明思路**：平凡部分直接展开 `windowCapped?`。主问题仿 TO1-S2 的局部读数论证；关键是封顶后下一个中枢的起点是否落在有界距离内（Zigzag 上 `zigzag_firstSeedFrom_le_succ` 给出 seed ∈ {i, i+1}）。

**反方意见的处置**：按乙-1 的修法新立。

---

### TO1-S5 U 层没有统一带宽证书（Refuted）

**落位**：`Refuted/Tower/`，非 Fin。

**载体与命题草图**
```lean
def headLastOverlap (xs : List (Seg P)) : Bool :=
  match xs.head?, xs.getLast? with | some a, some b => overlaps a.range b.range | _, _ => false
def rFar : BlockRule where
  rank _ xs _ i j := if i + 3 = j ∧ j ≤ xs.length ∧ CanSeedCenter xs i ∧ headLastOverlap xs then some 0 else none
  confirmed _ _ _ _ _ := false
theorem rFar_interfaceLaws : InterfaceLaws rFar
theorem no_uniform_bandCert_U : ¬ ∀ r : BlockRule, InterfaceLaws r → ∃ w, ∀ (xs ys : List (Seg ℕ)),
  IsZigzagList xs → AgreeOn (Band w) xs ys → walkRow r 0 xs [] 0 = walkRow r 0 ys [] 0
```

**精确中文**：`InterfaceLaws`（`Rule.lean:141`）只有合法边界、成核、序嵌入不变、镜像不变、已确认前缀稳定五项，没有局部性律；首段与末段是否重叠这种任意远的比较可以合法进入 rank。所以对一切满足接口律的规则，不存在统一的带宽证书，即使只考虑 Zigzag 输入也是如此。与 TO1-S2 对照：带宽证书是 R 层结论，要靠具体规则的局部性。本条不主张「U 层最强只能用全序型」：例如输入处处不成核时，`seeded` 律迫使一切规则的 walkRow 为空，平凡证书即可。

**标签**：U（否定命题）｜非 Fin。**预期**：可否证（构造性；`rFar` 满足接口律可证，见证取 TO1-S4 族，该族是 Zigzag）。

**原典依据**：无（关于接口律的元命题）。

**代码依据**：`Rule.lean:111` `checkStageInterfaceLaws`、`:141` `InterfaceLaws`。正面结果：P0 拆出的 `towerStructIso_of_sameSegOrderType`（`RatioStructIso.lean:1328`）。

**证明思路**：接口律逐项：contracts 由 `j ≤ length` 与 `i < j`；seeded 取 n = 0（`range (j−i−2) = [0]`）；`CanSeedCenter` 与 `overlaps` 在 OrderEmb 与 `dualSeg` 下不变（重叠关系自对偶）；confirmed 恒假，stable 平凡。给定 w，取 TO1-S4 的族（长度 w+4，A = 6w+7）：ys（δ = 1）首段 [70, 71+A] 与末段（低点 ≤ 70 + w + 4 < 71 + A）重叠，每三段都成核，walkRow rFar = [3, 6, …]；xs（δ = 6）首段 [100, 106+A]，末段低点 ≥ 100 + 6(w+3) = 106 + A + 5 > 106 + A，与首段不交，walkRow = []。带内比较一致见 TO1-S4。

**反方意见的处置**：甲-8 照改，结论收窄为「U 层没有统一带宽证书」，并补上「族在 Zigzag 上」。

---

### TO1-S6 顶点层证书稳定半径与并列

**落位**：`Proved/Tower/QueryCert.lean`，非 Fin。

**载体与命题草图**
```lean
def certRadius (Q : List (Fin (n+1) × Fin (n+1))) (e : Fin (n+1) → ℚ) : WithTop ℚ :=
  if ∃ q ∈ Q, q.1 ≠ q.2 ∧ e q.1 = e q.2 then 0
  else ((Q.filter (fun q => q.1 ≠ q.2)).map (fun q => ((|e q.1 − e q.2| / 2 : ℚ) : WithTop ℚ))).foldr min ⊤
theorem agree_of_lt_certRadius (h : ∀ t, ((|e' t − e t| : ℚ) : WithTop ℚ) < certRadius Q e) :
  ∀ q ∈ Q, (e q.1 ≤ e q.2 ↔ e' q.1 ≤ e' q.2)
theorem certRadius_tie_sharp (p : Poly ℚ n) (htie : ∃ q ∈ Q, q.1 ≠ q.2 ∧ p.e q.1 = p.e q.2) :
  ∀ ε > 0, ∃ p' : Poly ℚ n, (∀ t, |p'.e t − p.e t| < ε) ∧ ∃ q ∈ Q, ¬ (p.e q.1 ≤ p.e q.2 ↔ p'.e q.1 ≤ p'.e q.2)
```

**精确中文**：证书写成折线顶点对的列表。查询集内没有两个不同顶点等价时，逐顶点扰动小于「查询对最小价差的一半」就保住证书；查询集内只要有一对不同顶点等价，证书稳定半径即为 0，而且是紧的：任意小的扰动都能在保持折线合法的同时把这对并列拆成严格序。段内 lo = entry、相邻段共端是同一个顶点，不算并列。这是证书半径；输出的稳定半径可以更大（并列对未必决定输出）。

**标签**：N｜非 Fin。**预期**：可证。

**原典依据**：无（纯序论）。总计划 §4.2 T-O1「稳定半径遇并列即为 0」，本条给出精确定义。

**证明思路**：无并列时，对 q ∈ Q 且 e q.1 < e q.2，两端各动不到半个间距，严格序保持，两个方向的 ≤ 都保持。有并列 e u = e v（u ≠ v）时，取 δ = min(ε, 折线相邻最小间距)/2，把顶点 u 抬高 δ：u、v 都不相邻于自身，抬高不到相邻间距的一半，折线仍合法；此时 e u ≤ e v 为真而 e' u ≤ e' v 为假。

**反方意见的处置**
- 甲-4 照改：原定义在 `EIdx` 上把上升段 lo = entry、相邻段共端都算作并列，任何真实折线的半径都恒为 0，`tie_sharp` 的扰动也会拆坏段列；现改到顶点层，并列只算不同顶点，扰动保持折线合法；ℚ 没有 ⊤，改用 `WithTop ℚ`。
- 乙-3 照改：basis 删去对 Fin 条目 TO1-F3 与 #2747 `DriftPreservesStructure` 的引用；Fin 侧的实现关系只在 TO1-F3 中由 Fin 一侧单向指出。

---

### TO1-S7 带宽一致不是结构相同的必要条件（Refuted）

**落位**：`Refuted/Tower/`，非 Fin；见证经 P0 拆出。

**载体与命题草图**
```lean
theorem bandAgree_not_necessary : ∀ w ≥ 1,
  walkRow R 0 iso4A [] 0 = walkRow R 0 iso4B [] 0 ∧                      -- 两侧均为 [3]
  (greedyCenters .maxExt iso4A 0 3).map (fun z => (z.start, z.stop)) =
    (greedyCenters .maxExt iso4B 0 3).map (fun z => (z.start, z.stop)) ∧  -- 均为 [(0,3)]
  ¬ AgreeOn (Band w) iso4A iso4B
-- iso4A = segsOfPricesNat [0,1,0,3,2]，iso4B = segsOfPricesNat [0,2,1,4,3]（RatioWitnesses.lean:75/78）
-- 退化版（保留注记）：iso2A = [0,2,1]、iso2B = [1,2,0] 满足 StructIso 与 TowerStructIso，但两侧切点、窗口、中枢全空
```

**精确中文**：带宽证书只是充分条件。iso4A 与 iso4B 两条 4 段折线在第 0 层切点（都在 3 处切出首块）与贪心中枢（都是 [0,3)）上相同，但端点对（段 1 的 lo，段 0 的 lo）的比较相反：iso4A 上 0 ≤ 0 为真，iso4B 上 1 ≤ 0 为假。这一对段号差 1，落在任何 w ≥ 1 的带内，因此也落在 TO1-S2 预期的证书带宽 w* 之内。iso2 版结构全空，「结构相同」是空真，只作退化注记。

**标签**：R(carryNine default)｜非 Fin。**预期**：可否证（walkRow 与 greedyCenters 两项已由 `iso4A_iso4B_cut_witness`（`RatioWitnesses.lean:434`）在 main 上证出；只需补 AgreeOn 否定的 decide 证明。iso4 的完整 StructIso 未证，待 `decide +kernel`）。

**原典依据**：无。

**代码依据**：`RatioWitnesses.lean:434` `iso4A_iso4B_cut_witness`（其最后一项用的正是 (1, lo) 对 (0, lo)）；`:358` `iso2A_iso2B_structIso`（证明走 `*_of_length_two` 引理）；`Refuted/Option/StructIsoImpliesOrderType.lean`。

**证明思路**：前两项直接取 `iso4A_iso4B_cut_witness` 的 `.1/.2.1` 与 `.2.2.1/.2.2.2.1`；AgreeOn 否定取 a = (1, 0)、b = (0, 0)，iso4A 上 `segEnd · 0` 为 0 ≤ 0，iso4B 上为 1 ≤ 0，decide。

**反方意见的处置**：甲-9 照改，主见证换为非退化的 iso4；iso2 版保留并注明退化。

---

## 4. T-O1 Fin 条目（namespace `ChanLab.Fin`，只单向导入 Tower/QueryCert 与 P0 拆出的 Tower 模块）

### TO1-F1 证书传递引理（顶点层）

**落位**：`formal_lab/ChanLab/Proved/Fin/CertTransfer.lean`。

**载体与命题草图**
```lean
theorem optPoly_isPoly (p : Poly ℝ n) (hadj : ∀ t : Fin n, Q t.castSucc t.succ ∧ Q t.succ t.castSucc)
    (hV : VPreserves Q V τ p.e) : ∃ p' : Poly ℝ n, p'.e = optPoly V τ p.e
theorem cert_transfer {O : Type} (Out : List (Seg ℝ) → O) (p : Poly ℝ n)
    (hcert : ∀ p' : Poly ℝ n, VAgree Q p.e p'.e → Out p'.segs = Out p.segs)
    (hadj : …) (hV : VPreserves Q V τ p.e) :
    Out (optPoly_isPoly p hadj hV).choose.segs = Out p.segs
```

**精确中文**：时间状态 τ 按顶点取值（同一顶点只有一个时刻）。只要定价变换 V 在正股折线某个证书 Q 的每一对顶点上保住比较结果，且 Q 含全部相邻顶点对（两个方向），期权像仍是合法折线（方向模式与正股相同，因而也是 Zigzag），并且该输出（切点、已确认行等）与正股图相同。V 只作为把正股顶点价映到期权顶点价的函数出现，本条不含任何定价律；状态类型 T 任意。

**标签**：N｜Fin。**预期**：可证（`optPoly_isPoly` 由相邻对的严格性与交替性逐对传递；`cert_transfer` 一行组合）。

**原典依据**：无（扩展层）。总计划 D2「Fin 只负责定价变换 V 与证书传递」；§4.2 T-O1「保住 S 的某个比较证书 ⇒ 两图结构一致」。

**证明思路**：相邻对两个方向都在 Q 中，`e t < e (t+1)` ⇔ `¬ e (t+1) ≤ e t` ⇔ 像同样；交替性随之。期权像用 `segsOfPts` 按 min/max 构造，不需要额外证明。`hV` 即 `VAgree Q p.e (optPoly …)`，代入 `hcert`。

**反方意见的处置**：甲-11 照改：τ 改为顶点索引；`PreservesQ` 对状态类型泛化；期权像由 `segsOfPts` 构造，合法性用 `hadj` 与 `hV` 推出。

---

### TO1-F2 带内希腊值中值裕度 ⇒ 保住带宽证书

**载体与命题草图**
```lean
theorem preservesVBand_of_greeks (M : CallGreeksSurface) (p : Poly ℝ n) (st : Fin (n+1) → BarState) (w : Nat)
    (hgap : ∀ u v, VBand w u v → p.e u < p.e v →
      M.θHi * |(st v).τ − (st u).τ| + M.vHi * |(st v).σ − (st u).σ| < M.δLo * (p.e v − p.e u))
    (htie : ∀ u v, VBand w u v → u ≠ v → p.e u = p.e v →
      M.price (p.e u) (st u).τ (st u).σ = M.price (p.e v) (st v).τ (st v).σ) :
    VPreserves (VBand w) (fun s x => M.price x s.τ s.σ) st p.e
-- 推论（依赖 TO1-S2，w ≥ w* + 1）：期权像是 Zigzag，且第 0 层 walkRow、confirmedRow 与正股相同
```

**精确中文**：若带内（顶点距 ≤ w）每对严格有序顶点满足 θHi·|Δτ| + vHi·|Δσ| < δLo·价差，且带内并列顶点的期权像相等，则看涨像保住顶点带宽 w 的比较。配合 TO1-S2（取 w ≥ w* + 1，经 `agreeOn_of_vagree` 化为段层 Band w*），第 0 层切点一致。#2747 的 K4 条件要求全部顶点对都满足同一不等式，远对的 |Δτ| 随时间距线性增长而价差不增，长序列在 Θ ≠ 0 时几乎必然违反；本条的条件与序列长度无关。由 TO1-F3，严格时间衰减下 `htie` 实际要求带内没有跨时刻的并列顶点。

**标签**：N（变换层）；推论为 R(carryNine default)｜Fin。**预期**：本条可证；推论随 TO1-S2。

**原典依据**：无（扩展层）。D5「σ 只经 vega 界 |∂V/∂σ| ≤ vHi 进入」。

**代码依据**（#2747，在途）：`CallGreeksSurface`（参数次序 `price S τ σ`）、`greeks_mvt_pair_strict`（逐对中值不等式）、`greeks_mvt_sameOrderType` 与 `k4_greeks_mvt_kline_invariance`（全对条件；并列条件写成像相等，本条沿用）。

**证明思路**：对每个带内严格对用 `greeks_mvt_pair_strict` 得像的严格序，反向对同理；并列对由 `htie` 得像相等；合起来得 ↔。剩余障碍：量化价位格（Quantizer）下带内并列常见。前提「期权图基底 = 正股基底的逐顶点像」只在段层成立；K 线层的带宽证书预计没有（包含合并的链可以无界，#2744 `o1UnboundedRaw15/18`，在途），另列。

**反方意见的处置**：甲-11 照改：`st` 改为顶点索引，类型与 `VPreserves` 对齐（状态类型 `BarState`）；并列条件改为 K4 的「像相等」口径；推论加「期权像是 Zigzag」（由 TO1-F1 的 `optPoly_isPoly`）。

---

### TO1-F3 严格时间衰减拆开跨时刻并列

**载体与命题草图**
```lean
theorem tie_breaks_cert {T : Type} [LinearOrder T] (V : T → ℝ → ℝ) (hΘ : ∀ x, StrictAnti (fun t => V t x))
    (huv : Q u v) (hvu : Q v u) (htie : e u = e v) (ht : τ u ≠ τ v) : ¬ VPreserves Q V τ e
corollary : Q = VBand w（对称）时，带内任一对时刻不同的等价顶点都使证书失效
```

**精确中文**：证书中只要有一对等价而时刻不同的顶点，并且这对顶点两个方向都在证书中，严格时间衰减就使两者的期权像不再相等，≤ 的某一向翻转，证书破坏。这是 TO1-S6「并列即半径 0」在 Fin 侧的实现：期权图对正股图里跨时刻的等高点、等低点天然敏感。

**标签**：N｜Fin。**预期**：可证。

**原典依据**：无（扩展层）。

**代码依据**（#2747，在途）：`Refuted/Signal/DriftPreservesStructure` 的 `k4CenterStock` [0,1,0,1] 在 10·S − 4·t 下成为 [0,6,−8,−2]，中枢消失（`TimeDriftPreservesCenters_refuted`）；美式 CRR 版 `k4CRRCenterStock` [10,11,10,11]。

**证明思路**：若 τ u < τ v，则 V (τ v) p < V (τ u) p（p 为公共价），对 (u, v)：e u ≤ e v 为真，像的同向比较为假。若 τ v < τ u，对 (v, u) 同理。两种情形分别用 `huv` 与 `hvu`。

**反方意见的处置**：甲-2 照改：原命题没有对称前提，τ u > τ v 且 (v, u) ∉ Q 时比较不翻转，命题为假；现加 `hvu`（Band 与 VBand 对称，自动满足），改到顶点层。

---

### TO1-F4 结构相同推不出 V 保住全序型证书（Refuted）

**载体与命题草图**
```lean
def eStock : Fin 5 → ℚ := ![10, 11, 10, 13, 12]
def Vd (t : ℕ) (S : ℚ) : ℚ := (S − 9) + (5 − t) / 10       -- K = 9，到期 t = 5；t ≤ 4 上时间价值 (5 − t)/10
-- 期权像 eOpt = optPoly Vd id eStock = ![3/2, 12/5, 13/10, 21/5, 31/10]
theorem structSame_not_imp_fullCert :
  walkRow R 0 (segsOfPts eStock) [] 0 = [3] ∧ walkRow R 0 (segsOfPts eOpt) [] 0 = [3] ∧
  (greedyCenters .maxExt (segsOfPts eStock) 0 3).map startStop = [(0,3)] ∧
  (greedyCenters .maxExt (segsOfPts eOpt) 0 3).map startStop = [(0,3)] ∧
  ¬ VPreserves (fun _ _ => True) Vd id eStock
-- 目标形（待 decide +kernel）：StructIso R (segsOfPts eStock) (segsOfPts eOpt)
```

**精确中文**：「V 保住正股的证书 ⇔ 两图结构相同」只有 ⇒ 方向（TO1-F1）。反方向的反例：正股 [10,11,10,13,12] 经 Vd 成为 [1.5, 2.4, 1.3, 4.2, 3.1]，两图都在 3 处切出首块，中枢都是 [0,3)；但正股顶点 0 与顶点 2 等价（都是 10），时间衰减把它们拆成 1.5 > 1.3，「顶点 0 ≤ 顶点 2」由真变假。全序型（`fun _ _ => True`）是一切 InterfaceLaws 规则的输出证书（`structIso_of_sameSegOrderType`），翻转的这一对顶点距 2、段号差 1，也落在任何 Band w（w ≥ 1）之内，所以对全序型证书以及 TO1-S2 预期的带宽证书，⇐ 都不成立。Vd 在定义域 S ∈ [10,13]、t ∈ {0,…,4} 上满足 D5 的看涨律：对 S 严格增、凸（仿射）、max(S − 9, 0) ≤ Vd ≤ S、时间价值 (5 − t)/10 随剩余期限单调不降、到期等于内在价值；Δ = 1 是深度实值的边界情形。

**标签**：R(carryNine default)｜Fin。**预期**：可否证（walkRow、核与离核手算；完整 StructIso 待 `decide +kernel`）。

**原典依据**：无（扩展层）。总计划 §4.2 T-O1「⇔ 已被 #2746 以 [0,2,1] 与 [1,2,0] 否证」，本条给出定价像形式的非退化见证。

**最小反例（手算）**
- 正股段：[10,11]↑、[10,11]↓、[10,13]↑、[12,13]↓。首三段核 [10,11]；第 3 段低点 12 > 11，离核。`carryClass 0 3 = some 0`（coreBroken，3 < 9），其余 j 无 rank（j = 4 时 `window? 0 4` 不存在、途径二无后枢），walkRow = [3]。
- 期权段：[1.5,2.4]↑、[1.3,2.4]↓、[1.3,4.2]↑、[3.1,4.2]↓。核 [max(1.5,1.3,1.3), min(2.4,2.4,4.2)] = [1.5,2.4]；第 3 段低点 3.1 > 2.4，离核。walkRow = [3]。
- 序型：正股顶点序 v0 = v2 < v1 < v4 < v3；期权 v2 < v0 < v1 < v4 < v3。
- 对照 #2747 的 K4：同一机制（跨时刻并列被 Θ 拆开），θ 大时（10·S − 4·t）中枢消失，θ 小时中枢与切点都保住，只是序型变了。
- 开放子问题：是否存在没有并列的非退化见证，留 smallmodel 搜索。

**反方意见的处置**：甲-5 照改。旧见证 [10,12,11] ↦ [3,4,2] 只有 2 段，切点、窗口、中枢全空，「结构相同」是空真，对定价没有内容，已撤回；旧条用的 Band 1 不是默认九段规则的证书（w* ≥ 6），现改用全序型证书，并注明翻转对同时落在一切 w ≥ 1 的带内。反方建议「smallmodel 搜索，核实前标未决」，本稿手算给出上面的 4 段见证，故标「可否证（待核）」。

---

### TO1-F5 正确的等价形式（口径定理）

**落位**：核心引理（对任意段列 zs，不涉定价）是纯结构，放 `Proved/Tower/QueryCert.lean`；Fin 只保留 zs := 期权像的一行实例化。

**载体与命题草图**
```lean
structure Constraints where
  len : Nat
  ds  : Nat → Option (Dir × Span)                     -- 逐段方向与来源
  cmp : List ((EIdx × EIdx) × Bool)                   -- 端点对及其比较结果
def Satisfies (C : Constraints) (zs : List (Seg ℝ)) : Prop :=
  zs.length = C.len ∧ (∀ i, zs[i]?.map (fun s => (s.dir, s.source)) = C.ds i) ∧
  ∀ ((a, b), r) ∈ C.cmp, (segEnd zs[a.1] a.2 ≤ segEnd zs[b.1] b.2) = r
def CertOf (Out : List (Seg ℝ) → O) (o : O) : Set Constraints := {C | ∀ zs, Satisfies C zs → Out zs = o}
-- 核心（Tower）
theorem outEq_iff_satisfies_outputCert (hOut : ∀ zs zs', SameSegOrderType zs zs' → Out zs = Out zs') :
  Out zs = Out xs ↔ ∃ C ∈ CertOf Out (Out xs), Satisfies C zs
-- Fin 实例：zs := (optPoly V τ p.e) 的段列
```

**精确中文**：对序型不变的输出（例如满足 InterfaceLaws 的规则下 StructIso 的各分量，由 `structIso_of_sameSegOrderType` 保证），等价版只能写成「期权像满足正股输出的某个证书」，不能写成「V 保住正股的证书」（后者被 TO1-F4 否证）。约束集须带上长度与逐段的方向、来源。

**标签**：U（对满足 `hOut` 的输出）｜核心非 Fin，实例 Fin。**预期**：可证（内容低，作为口径定理防止误写 ⇔）。

**原典依据**：无。总计划 §4.2 T-O1「等价版只能写成『V(S) 满足输出 O(S) 的某个证书』」。

**证明思路**：⇒：取 C := zs 自身的长度、逐段方向与来源以及全部端点对的比较结果；任一满足 C 的 zs′ 与 zs 序型相同，由 `hOut` 得 Out zs′ = Out zs = Out xs。⇐：由 CertOf 的定义。

**反方意见的处置**：甲-3 照改：Out 为任意函数时 ⇒ 为假（取 Out = id，按正倍数缩放即可满足任何只含比较的约束），现加 `hOut`；约束集补上长度、方向、来源。按 D2 把纯结构核心移到非 Fin。

---

### TO1-F6 保住带内比较的时间衰减仍可改变中枢延伸（Refuted）

**载体与命题草图**
```lean
def Vθ (t : ℕ) (S : ℚ) : ℚ := S − 30 − 5 * t
-- 对族长 w+4 段：Vθ = (S − K_w) + 5((w+4) − t)，K_w := 5(w+4) + 30；到期 t = w+4 时等于内在价值
theorem vband_not_preserve_extension (w : ℕ) :
  let e := sawNat w 6 100                         -- TO1-S4 的 xs 顶点
  let e' := (List.range (w+5)).map (fun t => Vθ t e[t])   -- = sawNat w 1 70，即 TO1-S4 的 ys 顶点
  VPreserves (VBand (w+1)) Vθ id e ∧
  (Center.window? (segsOfPricesNat e) 0 (w+4)).isNone ∧ (Center.window? (segsOfPricesNat e') 0 (w+4)).isSome
-- w = 2 实例：[100,125,112,137,124,149,136] ↦ [70,90,72,92,74,94,76]（K = 60）
```

**精确中文**：时间衰减 Vθ 把 TO1-S4 的漂移锯齿 xs（δ = 6）逐顶点映成 ys（δ = 1），保住顶点距 ≤ w+1 的全部比较（因而保住段层 Band w），却改变中枢延伸判定：正股在离核位置向上离开核，期权图同一位置仍在核内延伸。机理是 Θ·Δt 沿「核对之后各段」的比较累积。w = 2 实例中期权侧延伸 3 段，在 033:16「一般来说」不超过 5 段的上限之内，所以对原典口径下的中枢延伸也成立；w ≥ 5 的族越出这一上限，只对代码 `window?` 有效。walkRow 层面：w ≤ 5 时两图 walkRow 不同（Band w 不是默认九段规则的证书，w* ≥ 6），w ≥ 6 时同族不再给出 walkRow 差异。Vθ 在族的定义域上满足 D5 看涨律：对 S 严格增、仿射、max(S − K_w, 0) ≤ Vθ ≤ S、对剩余期限单调。

**标签**：N（`window?`）；walkRow 部分为 R(carryNine default)｜Fin。**预期**：可否证（具体见证，手算，待 Lean）。

**原典依据**
- 020:56[0–47]（缠师正文）[T1]：「缠中说禅走势中枢中心定理一：走势中枢的延伸等价于任意区间[dn，gn]与[ZD，ZG]有重叠。」
- 033:16[113–196]（缠师正文）[T1]：「……一般来说，中枢的延伸不能超过5段，……」（全文见 TO1-S4）。
- 非 Fin 孪生条目 TO1-S4（同一对折线，纯结构部分已拆出）。总计划 §4.2「Θ 错位」行（待立）可由本条给出中枢层版本。

**最小反例**（w = 2，逐顶点）：Vθ(0,100) = 70，(1,125) = 90，(2,112) = 72，(3,137) = 92，(4,124) = 74，(5,149) = 94，(6,136) = 76。正股核 [112,125]，第 5 段低点 136 > 125 离核；期权核 [72,90]，各段低点 74、74、76 ≤ 90 全触核。带内比较一致见 TO1-S4。一般 w：Vθ(t, 100 + A[t 奇] + 6t) = 70 + A[t 奇] + t，恰为 TO1-S4 的 ys。D5 检查：Vθ − (S − K_w) = 5(w+4−t) ≥ 0；Vθ ≥ 100 + 6t − 30 − 5t > 0；Vθ ≤ S。

**反方意见的处置**：乙-1 照改，「距离随延伸增长」加 033:16 限定，并标明 w = 2 实例在原典延伸上限之内；按 TO1-S4 的推广把见证推到一般 w；改用 `segsOfPricesNat`（甲-10）与顶点层 `VPreserves`（甲-11）。原题「保住带宽证书」改为「保住带内比较」：Band 2 不是证书。

---

## 5. T-O4 下行截断

TO4-1 至 TO4-3 是非 Fin 的执行层模型，建议放 topic `Fund`；TO4-4、TO4-5 是 Fin。总计划把整个 T-O4 列在 Fin 组，本稿建议拆开（§8）。

### TO4-1 价位止损单的正股损失界（执行层模型，Fund）

**载体与命题草图**
```lean
structure Bar3 (P) [LinearOrder P] where o l h : P; hlo : l ≤ o; hoh : o ≤ h   -- 可交易 K 线；停牌日不入列
def firstTouch (bs : List (Bar3 P)) (G : P) : Option Nat := bs.findIdx? (fun b => decide (b.l ≤ G))
-- H 层命名假设
def H_noGapThrough (bs) (G) : Prop := ∀ t b, firstTouch bs G = some t → bs[t]? = some b → G ≤ b.o
def H_liquid (bs) (G) (fill : P) : Prop := ∀ t b, firstTouch bs G = some t → bs[t]? = some b → G ≤ b.o → G ≤ fill
-- 执行层命名选择：止损单挂在 G、价位触发、首触即全量卖出，不等结构确认
theorem stock_stopLoss_le (hpG : G < p) (hT : (firstTouch bs G).isSome)
    (hgap : H_noGapThrough bs G) (hliq : H_liquid bs G fill) : p − fill ≤ p − G
```
其中 G = GG（代码口径 `zMax.zZone.hull.hi`），p = 入场价（R2 口径 `leave.zigEnd`）。

**精确中文**：只有在三条前提同时成立时，每股损失才 ≤ 入场 − GG：(1) 退出由价位触发（止损单挂在 GG）；(2) 首触 K 线不跳空越过 GG；(3) 首触时可全量按不低于 GG 成交。(1) 是执行层的命名选择，(2)(3) 是 H 层命名假设。三者都不是原典规定：原典给出的退出触发是结构判定（见 TO4-3 的 018:64、033:48），022:636 把止损定位为误判时的补救。GG 作为止损位是代码口径，不是原文。

**标签**：N（执行层命名选择）+ H 层命名假设（H_noGapThrough、H_liquid；可交易性 H_cont）；GG 取位为 R(carryNine default)｜非 Fin（topic Fund）。

**预期**：可证（定义展开，内容低；价值在于把三条前提写明）。

**原典依据**
- 026:18[0–47]（缠师正文）[T1]：「本ID理论成立的一个最重要前提，就是被理论所分析的交易品种必须是在可预见的时间内能继续交易的。」（H_cont 的原典边界）
- 026:20[0–84]（缠师正文）[T1]：「唯一不能控制的就是，不知道交易什么时候被突然停止，这种事情是技术上的最大死穴，因此本ID的理论也不是万能的，唯一不能的地方，就是突然会被停止交易，理论成立的前提没有了。」
- 022:636[0–87]（缠师答疑回复）[二级]：「如果你已经能完全熟练地判断各类买卖点，那么就不需要任何特别的“止损”。当然，如果你经常判断错误，“止损”还是需要的，否则把一个大级别的卖点当成买点，那不“止损”会出大问题的。」原典把止损定位为对误判的补救，没有规定价位止损单。

**代码依据**：`StructuralStopLoss.lean:384` `structural_stop_up_head`（之后各段都严格高于 GG ⇒ 首块不改写，main）；#2744（在途）`o2_first_rewrite_touches_GG_seg`（P0 拆出其纯结构部分）。

**证明思路**：由 hT 取 t 与 b；hgap 给 G ≤ b.o；hliq 给 G ≤ fill；`sub_le_sub_left`。

**反方意见的处置**：乙-2 照改：撤去「原典内生」，改标执行层命名选择加 H 层；018:64、033:48 移到 TO4-3；022:636 引全；GG 注明是代码口径。乙-3：#2744 件经 P0 拆出后引用。

---

### TO4-2 TO4-1 的两个市场假设各自不可去（Fund，Refuted）

**载体与命题草图**
```lean
-- (a) 去掉 H_noGapThrough：入场后第 1 根 K 线跳空越过 GG
example : let G := (100:ℚ); let p := 110; let bs := [⟨90, 88, 92⟩ : Bar3 ℚ]   -- o = 90，l = 88，h = 92
  firstTouch bs G = some 0 ∧ ¬ H_noGapThrough bs G ∧ ∀ fill, 88 ≤ fill → fill ≤ 92 → p − fill > p − G
-- (b) 保留不跳空、去掉 H_liquid：首触 K 线 ⟨102, 88, 103⟩ 连续穿过 100；2 股，盘口 1 股@100、1 股@90
example : H_noGapThrough [⟨102,88,103⟩] 100 ∧ ¬ H_liquid [⟨102,88,103⟩] 100 95 ∧ (110:ℚ) − 95 > 110 − 100
```

**精确中文**：(a) 入场 K 线收于 110、低点 105 > GG = 100；下一根以 90 开盘，任何可成交价 ≤ 92，损失 ≥ 18 > 10。这是最短反例（入场后 1 根）。停牌在「可交易 K 线序列」上表现为同一种跳空。(b) 不跳空但深度不足，成交均价 95，损失 15 > 10。

**标签**：N｜非 Fin（topic Fund）。**预期**：可否证（两个具体见证，decide / norm_num）。

**原典依据**（背景，均只作旁证）
- 026:20[0–84]（缠师正文）[T1]，引文见 TO4-1。
- 042:269[43–78]（缠师答疑回复）[二级]：「那些非系统性风险，也就是说对所有人都是突发的事情，当然不是技术能解决的」。
- 074:50[0–75]（缠师正文）[二级·正文未准入]：「九、关键还是要在上涨时赚到足够的利润，如果你已经N的平方倍了，即使用一个10-20%地去留给这飘忽不定、神经叨叨的非系统风险，那还不是天经地义的事情？」条件句「如果你已经N的平方倍了」保留；10–20% 预留按总计划 G10 记 Open-empirical。
- 074:46[0–38]（缠师正文）[二级·正文未准入]：「七、必要的对冲准备，例如权证等，最近，认沽热销，也和一些资金的对冲预期有关。」原典自己提到的对冲属 D5 第二阶段，本批不做。
- 031:16[247–328]（缠师正文）[二级·正文未准入]：「老人都知道，那次下跌是突然转折，瀑布一样下来的，如果没有走，根本没有走的机会，最后能走的时候，由于快触及平仓点，他的仓位在6元多往下一直平下去，根本没有拒绝的可能」。语境是透资账户被强制平仓，用来支撑无杠杆情形下的 H_liquid 只能作旁证。

**证明思路**：(a) firstTouch：88 ≤ 100；H_noGapThrough 要求 100 ≤ 90，假；110 − 92 = 18 > 10。(b) 100 ≤ 102 真；fill = 95 < 100 违反 H_liquid；15 > 10。

**反方意见的处置**：乙-11 照改：074:50 补条件句；补 074:46 并注明归第二阶段；031:16 注明透资强平语境、只作旁证。

---

### TO4-3 结构确认退出不受「入场 − GG」约束（Fund，Refuted 候选）

**载体与命题草图**
```lean
theorem structExit_loss_unbounded_by_GG : ¬ ∀ path, H_noGapThrough path GG ∧ H_liquid path GG fill →
  p − exitPx (结构确认退出 path) ≤ p − GG
-- 段层示意（待核）：r2EqGGRewriteWit7 = [1,0,1,0,3,2,3,1]（#2744，GG = 1，入场 2）放大 10 倍、
--   末端点改为 5 再接反弹 8：[10,0,10,0,30,20,30,5,8]。末段终点 5 要等反向段出现才可确认，此时成交价 ≤ 8，
--   损失 ≥ 20 − 8 = 12 > 10 = 20 − 10
```

**精确中文**：原典的退出触发是结构判定（中枢破坏、第三类卖点出现）。结构改写的首次可观察前缀晚于价格首次触及 GG，中间的价格路径可以连续地远低于 GG。所以即使没有跳空、流动性充足，按结构确认退出的损失也可以超过入场 − GG：TO4-1 的界是价位止损单的界，不是结构信号退出的界。

**标签**：R(carryNine default)｜非 Fin（topic Fund）。

**预期**：未决（倾向可否证）。改判可否证之前须完成两件事：用 `decide` 核出改动末端点后 R2 改写的最短可观察前缀（改动末端点会改变结构，#2744 只核过原始见证）；构造 K 线层见证（末段 30 → 5 连续下跌、不跳空、每根可全量成交，再接 5 → 8 的反向段）。

**原典依据**
- 018:64[0–71]（缠师正文）[T1]：「某级别“缠中说禅走势中枢”的破坏，当且仅当一个次级别走势离开该“缠中说禅走势中枢”后，其后的次级别回抽走势不重新回到该“缠中说禅走势中枢”内。」
- 033:48[125–166]（缠师正文）[二级·正文未准入]：「而如果从底背驰开始的次级别回拉不能重新回到中枢里，那就意味着第三类卖点出现，必须走」。触发条件是对次级别回拉的结构判定，不是价格触及 GG。

**代码依据**：#2744（在途，P0 拆出纯结构部分）`o2_first_rewrite_prefix_exact`（改写最短可观察前缀）、`r2_eq_GG_rewrite_witness`（7 段：5 段前缀首块尾 4、GG = 1；全长改写为 7）。总计划 §4.2 T-O5(b)：第 0 层确认延迟上界精确为 10 段。

**证明思路**：按 #2747 的 K 线到线段链确认末段终点 5 的时刻，此时最近价 ≤ 8，退出价 ≤ 8 ⇒ 20 − 8 = 12 > 10。

**反方意见的处置**：甲-16 照改，预期降为未决；乙-2 照改，018:64、033:48 移入本条作原典依据；乙-3 照改，#2744 件经 P0 拆出。

---

### TO4-4 期权多头损失 ≤ 权利金（Fin）

**载体与命题草图**
```lean
structure LongCallPos where
  n : ℕ; π φin φout : ℚ                     -- 张数、每张权利金、每张买入费、每张卖出费
  hπ : 0 ≤ π; hin : 0 ≤ φin; hout : 0 ≤ φout
/-- 放弃权（有限责任）写进定义：所得不够付卖出费时不卖，到期作废，所得取 0 -/
def proceeds (c : LongCallPos) (X : ℚ) : ℚ := max (c.n * (X − c.φout)) 0
def loss (c : LongCallPos) (X : ℚ) : ℚ := c.n * (c.π + c.φin) − proceeds c X
theorem longCall_loss_le (c : LongCallPos) (X : ℚ) : loss c X ≤ c.n * (c.π + c.φin)
theorem longCall_loss_tight (c : LongCallPos) (X : ℚ) (hX : X ≤ c.φout) : loss c X = c.n * (c.π + c.φin)
```

**精确中文**：无论跳空、停牌、深度、连续交易是否成立，多头看涨的最大损失恒为张数 ×（权利金 + 买入费），每张退出所得不超过卖出费时（含到期价外、发行人不兑付）取等。除有限责任（多头可以放弃，最坏所得为 0）之外，不需要任何市场假设；有限责任本身是一条制度假设，已写进定义。

**标签**：N｜Fin。**预期**：可证。

**原典依据**（界可达与制度假设的旁证）
- 068:38[111–133]（缠师正文）[二级·正文未准入]：「至于具体股票变0的情况，在权证上就经常发生。」（界可达）
- 068:38[34–62]（缠师正文）[二级·正文未准入]：「0同样是可能的取值。甚至按最精确的理论来说，还可以取负值」。原文认为价值可以取负，所以「最坏所得为 0」是命名的制度假设（有限责任），不是原典定理。
- 026:20[0–84]（缠师正文）[T1]：停止交易不影响本界（引文见 TO4-1）。

**代码依据**：#2747 `callIntrinsic`、#2744 `callIntrinsic`（均 ≥ 0，在途，迁移时去重）。D5：第一阶段只做看涨多头，保证金只经卖方腿进入。

**证明思路**：`proceeds ≥ 0`（max 的右支）⇒ `loss ≤ n(π+φin)`；`X ≤ φout` 时 `n(X − φout) ≤ 0`，`proceeds = 0`，取等。

**反方意见的处置**：甲-15 照改：hX 多余（max(·,0) 已保证），已去掉；费用统一按每张；放弃权写进定义。乙-10 照改：补引「还可以取负值」，「X ≥ 0 不是市场假设」改为「除有限责任外不需要市场假设」。

---

### TO4-5 跳空分支上的风险不对称（Fin）

**载体与命题草图**
```lean
structure Replace where N Nc : ℕ; p GG π φ : ℚ; hGG : 0 < GG   -- 正股 N 股@p；替代看涨 Nc 张@π（每张费 φ）
def lossS (r : Replace) (X_S : ℚ) := r.N * (r.p − X_S)          -- 跳空分支：正股以 X_S < GG 退出
def lossO (r : Replace) (V_X : ℚ) := r.Nc * (r.π + r.φ − V_X)    -- 期权以 V_X ≥ 0 退出（有限责任）
theorem lossO_bounded (hV : 0 ≤ V_X) : lossO r V_X ≤ r.Nc * (r.π + r.φ)            -- 与跳空深度无关
theorem lossS_gap_unbounded : ∀ L < r.N * r.p, ∃ X_S, 0 ≤ X_S ∧ X_S < r.GG ∧ lossS r X_S > L   -- 取 X_S = 0
theorem option_dominates_worst_iff :
  (∀ V_X ≥ 0, lossO r V_X < lossS r X_S) ↔ r.Nc * (r.π + r.φ) < r.N * (r.p − X_S)
theorem unconditional_dominance_refuted :
  ¬ ∀ r X_S V_X, X_S < r.GG → 0 ≤ V_X → lossO r V_X < lossS r X_S
-- 见证：N = 100，p = 11，GG = 10，X_S = 9；Δ = 0.5 等敞口 ⇒ Nc = 200，π = 1.5，φ = 0，V_X = 0.3：lossS = 200 < lossO = 240
```

**精确中文**：在价格下界为 0（有限责任）的命名假设下，跳空分支上正股损失不受「入场 − GG」约束，最坏到 N·p；期权多头最坏损失恒为 Nc(π+φ)。期权在最坏情形下严格占优，当且仅当 Nc(π+φ) < N(p − X_S)，即跳空退出价低于 p − Nc(π+φ)/N。「跳空分支上期权无条件严格占优」不成立。

**标签**：N｜Fin。**预期**：前四条可证；无条件版可否证（具体见证）。

**原典依据**：068:38[34–62]（缠师正文）[二级·正文未准入]：「0同样是可能的取值。甚至按最精确的理论来说，还可以取负值」。本条取价格下界 0，是命名的制度假设，原文明说还可以更低。

**代码依据**：#2744（在途）`deltaEquivQty`（Δ 等值张数 1/Δ）。总计划 §4.2 T-O4(iii)、§4.4 OF5(ii)。

**证明思路**：`lossO_bounded` 由 V_X ≥ 0。unbounded：取 X_S = 0（需 0 < GG），lossS = N·p > L。⇔：⇒ 取 V_X = 0；⇐ 由 `lossO_bounded`。反例：100·(11 − 9) = 200 < 200·(1.5 − 0.3) = 240。见证在 D5 律下的自洽性：入场时刻 C(11) = 1.5、Δ(11) = 0.5；C(9) = 0.3 与 C(10) = 0.8 是跳空后较晚时刻的价格。同一时刻的凸性要求割线斜率 ≤ Δ(11) = 0.5，而 (1.5 − 0.3)/2 = 0.6、(1.5 − 0.8)/1 = 0.7，所以这两个价格必须带时间流逝，差额由 Θ 解释：入场时刻由凸性有 C(t₀, 9) ≥ 0.5、C(t₀, 10) ≥ 1.0，衰减到 0.3、0.8 是相容的。附：非跳空分支（触 GG 时 V = 0.8）lossS = 100 < lossO = 140，与 OF5(ii)「成功分支落后」一致。

**反方意见的处置**：甲-14 照改：加 0 < GG，取 X_S = 0；自洽性说明写明时间流逝。乙-10 照改：补引「还可以取负值」，价格下界 0 标为命名制度假设。

---

## 6. 006 权证底线（Fin，落位 `Proved/Fin/Warrant006.lean`）

### E006-1 006 权证到期底线定理

**载体与命题草图**
```lean
structure WarrantPair where
  Kc Kp ρ : ℚ; hρ : 0 < ρ    -- 同一发行人、同一标的的认购、认沽行权价；ρ（行权比例）与「两者同到期」是命名的扩展假设
/-- 命名假设（发行人行为，属基本面）：「除非行情特别不好，否则不会让认沽兑现」 -/
def H_issuer (BadMarket : Prop) (S_T Kp : ℚ) : Prop := ¬ BadMarket → Kp ≤ S_T
theorem warrant_floor_at_expiry (w : WarrantPair) (h : H_issuer BadMarket S_T w.Kp) (hb : ¬ BadMarket) :
  w.ρ * (w.Kp − w.Kc) ≤ w.ρ * max (S_T − w.Kc) 0
theorem warrant_floor_informative_iff (w : WarrantPair) : 0 < w.ρ * (w.Kp − w.Kc) ↔ w.Kc < w.Kp   -- Kp ≤ Kc 时底线平凡
```

**精确中文**：例外「行情特别不好」写成前件 ¬BadMarket；H_issuer 只作命名假设，不进 L8，也不进定价核。原文的底线是行权价之差本身，对应 ρ = 1；ρ ≠ 1 时 ρ(Kp − Kc) 已不是原文所说的「差价」。结论只关于到期收益，到期前市价见 E006-3。

**标签**：N｜Fin。**预期**：可证。

**原典依据**
- 006:22[114–194]（缠师正文）[T1]：「因此，对既有认购又有认沽的认购权证来说，认沽和认购的行权价之间的差价，就是认购权证最安全的底线。对于五粮液、包钢认购权证，这个底线就分别是1.02和0.43元。」
- 006:22[57–114]（缠师正文）[二级·正文未准入]：「而对于企业来说，除非行情特别不好，否则是不会让认沽兑现的，因为不兑现，这就是一个空头支票，而兑现是要掏真金白银的。」
- 008:188[8–41]（缠师答疑回复）[二级]：「股价升破认沽价，认沽权证就是废纸，就不用兑现了，因为没人回去兑现。」（H_issuer 的机制）
- 009:32[83–109]（缠师正文）[二级·正文未准入]：「还有认沽权证基本不会让兑现等等，这才是更重要的基本面」。B-40 已裁排除，故只作命名假设。
- 006:38 是网友提问（冰火），不作原文；本条的 Kp − Kc 直接取自 006:22。

**证明思路**：由 hb 与 h 得 Kp ≤ S_T ⇒ Kp − Kc ≤ S_T − Kc ≤ max(S_T − Kc, 0)，乘 ρ > 0。informative：`mul_pos_iff` 加 `sub_pos`。

**反方意见的处置**：乙-12 照改：ρ 与同到期标为命名扩展假设，写明原文底线对应 ρ = 1。

---

### E006-2 例外前件不可去（Refuted）

**载体与命题草图**
```lean
theorem warrant_floor_needs_noBadMarket :
  ¬ ∀ (w : WarrantPair) (BadMarket : Prop) (S_T : ℚ), H_issuer BadMarket S_T w.Kp →
      w.ρ * (w.Kp − w.Kc) ≤ w.ρ * max (S_T − w.Kc) 0
-- 见证：BadMarket := True（H_issuer 空真），Kc = 5，Kp = 6.02，ρ = 1，S_T = 5：收益 0 < 1.02
```

**精确中文**：H_issuer 在「行情特别不好」时不提供任何信息，此时 S_T 可以低于认购行权价，认购到期收益为 0，低于底线 Kp − Kc。见证中差价 1.02 取自 006:22 的五粮液底线数值；行权价 Kc、Kp 本身原文未给，是假设值。

**标签**：N｜Fin。**预期**：可否证（具体见证）。

**原典依据**
- 006:22[57–114]（缠师正文）[二级·正文未准入]：「除非行情特别不好，否则是不会让认沽兑现的」——例外原文保留。
- 068:38[111–133]（缠师正文）[二级·正文未准入]：「至于具体股票变0的情况，在权证上就经常发生。」

**证明思路**：代入见证，`H_issuer True …` = `¬True → …` 空真；max(5 − 5, 0) = 0 < 1.02，`norm_num`。

**反方意见的处置**：两路均无针对本条的异议；引文区间已按 §9 重算。

---

### E006-3 到期前的底线：贴现版可证，未贴现版可失效，经验断言不升格

**载体与命题草图**
```lean
-- (a) 现价已不低于认沽行权价时，未贴现底线对到期前看涨价成立（不需 H_issuer；1 ≤ R、无股息）
theorem euroCall_floor_of_spot_ge (P : CRRParams) (hR : 1 ≤ P.R) (hS : Kp ≤ S) : Kp − P.K ≤ euroCall P n S
-- (a′) H_issuer 逐路径成立（全部叶子 ≥ Kp，等价于 dⁿS ≥ Kp）时，贴现底线成立
theorem euroCall_floor_discounted (P : CRRParams) (hS : 0 < S) (hKp : Kp ≤ P.d ^ n * S) :
  (Kp − P.K) / P.R ^ n ≤ euroCall P n S
-- (b) 未贴现底线在到期前可失效，缺口只差一个贴现因子
example : let P : CRRParams := ⟨11/10, 51/50, 21/20, 1, …⟩; let S := (500:ℚ)/51; let Kp := (10:ℚ)
  Kp ≤ P.d * S ∧ Kp ≤ P.u * S ∧ euroCall P 1 S = 9480/1071 ∧ (Kp − P.K) / P.R ≤ 9480/1071 ∧ 9480/1071 < Kp − P.K
-- (c) Open-empirical：到期前市价「基本不会跌破」Kp − Kc（不立 U/M 定理）
```

**精确中文**：H_issuer 逐路径成立时，到期前的看涨价不低于贴现底线 (Kp − Kc)/Rⁿ；未贴现的底线 Kp − Kc 可以失效，但缺口只来自贴现。所以 (b) 不构成对 006:42「基本不会跌破」的反证：在 (b) 的参数下，两个叶子 10.78 与 10 都 ≥ Kp，价格 9480/1071 ≈ 8.8515 低于 9，但高于贴现底线 9·20/21 ≈ 8.571。现价已 ≥ Kp 时，未贴现底线直接成立。缠师原话带「基本」「几乎」，只登记为经验断言，不升格为定理。

**标签**：(a)(a′)(b) M(CRR)；(c) 经验｜Fin。**预期**：(a)(a′) 可证；(b) 可否证（数值已手算）；(c) 不形式化为定理。

**原典依据**
- 006:42[0–66]（缠师答疑回复，回复区无署名，按排版推定）[二级]：「不一定要跌到那区间，基本就不会跌到那区间，在上面高点的位置就可以了，那是一个底线，基本不会跌破。所以你就有了一个几乎绝对安全的标准。」
- 006:22[114–194]（缠师正文）[T1]，引文见 E006-1。

**代码依据**（#2747，在途）：`CRRParams`（`u d R K`，0 < d < R < u，0 < K）、`euroCall`、`euroCall_ge_discounted`、`euroCall_ge_intrinsic`（需 1 ≤ R）。

**证明思路**
- (a)：`euroCall_ge_intrinsic` 的一行推论：euroCall ≥ max(S − K, 0) ≥ S − K ≥ Kp − K。
- (a′)：对 n 归纳，仿 `euroCall_ge_discounted`。n = 0：Kp ≤ S ⇒ Kp − K ≤ max(S − K, 0)。归纳步：两个子节点 uS、dS 满足 dⁿ·(dS) = dⁿ⁺¹S ≥ Kp 且 dⁿ·(uS) ≥ dⁿ·(dS)（u > d > 0，S > 0），由归纳假设得子节点价格 ≥ (Kp − K)/Rⁿ，乘 p、q > 0 求和（p + q = 1）再除以 R。
- (b)：uS = 550/51 ≈ 10.784、dS = 10，都 ≥ Kp = 10 ≥ K = 1，故 euroCall = (p·(uS − K) + q·(dS − K))/R = S − K/R = 500/51 − 20/21 = 9480/1071（用 pu + qd = R）。参数满足 51/50 < 21/20 < 11/10。(Kp − K)/R = 60/7 ≈ 8.571。

**反方意见的处置**：甲-7 照改：补 (a′)；(b) 改述为「缺口只差一个贴现因子」；(a) 注明是 `euroCall_ge_intrinsic` 的推论。乙-12 照改：写明 (b) 不构成对 006:42 的反证。

---

### E006-4 006 的数值照登（不裁定）

**载体与命题草图**
```lean
theorem wugang_ratio_at_035 : ((35:ℚ) − 21) / 35 = 2/5     -- 入场取 0.35、分母取入场价：40%
theorem wugang_ratio_at_030 : ((30:ℚ) − 21) / 30 = 3/10    -- 入场取 0.30 时恰为 30%（但 0.30 低于原文所说底部 0.35）
```

**精确中文**：006:22 的底线数值 1.02、0.43 原样作参数，不用行权价反推。006:42 只说「在0.35元见到底部」，没有给入场价，也没有说风险比例的分母口径。按入场 0.35、分母取入场价得 40%；原文写「最多30%」。本条只登记算术事实，不裁定原文是否一致。

**标签**：N｜Fin。**预期**：可证（算术登记）。

**原典依据**
- 006:42[66–130]（缠师答疑回复，按排版推定）[二级]：「像最近的武钢，几乎绝对安全线在0.21元，在0.35元见到底部。等于你用最多30%的风险去赌300%的利润，这样当然可以介入了。」
- 006:22[114–194]（缠师正文）[T1]（1.02 与 0.43），引文见 E006-1。总计划 D5 末句「照登不改」。

**证明思路**：`norm_num`。

**反方意见的处置**：乙-12 照改：「不一致」的判断依赖未声明的入场价读法，已改为只登记算术、不裁定。

---

## 7. OF3 期权重的成本（Fin，落位 `Proved/Fin/OptChong.lean`）

### OF3-1 期权重的成本精确分解恒等式

**载体与命题草图**
```lean
/-- 期权重（命名选择见下）：⟨标的 S（正股），操作级别 ℓ，专属筹码 Q⟩，承载工具为该标的的看涨合约链。
    张数 N 取 ℚ（分数版，便于精确恒等式）；整数版的回补零头按 earn 的留存现金记，同 Fund 轨 G4a -/
structure OptChong where
  N N₀ cap : ℚ                 -- 当前张数、首建张数（Q_units 基准）、该级别容量（按合约张数计，命名选择）
  K : ℚ; T : ℕ                 -- 当前合约行权价与到期
  I R F : ℚ                    -- 累计投入、累计回收、累计费用
  flex : ℚ                     -- 机动资金上限（031:26，例如 1/10）
def OptChong.C (s : OptChong) : ℚ := s.I − s.R         -- D4 带符号总成本
def iv (K S : ℚ) : ℚ := max (S − K) 0
inductive Act
  | roll        (S_T K' π' f : ℚ) (T' : ℕ)   -- 旧约按 iv s.K S_T 结算；N 张全部换入 (K', π')
  | short       (m a b f : ℚ)                -- 第一相短差，先卖后买：卖 m 于 a，买回 m 于 b
  | shortRev    (m b a f : ℚ)                -- 第一相短差，先买后卖：用机动资金买 m 于 b，再卖 m 于 a
  | partialExit (m px f : ℚ)                 -- 大级别卖点出掉部分：N 减 m
  | earn        (m a m' b f : ℚ)             -- 第二相挣筹码：卖 m 于 a，回补 m' 于 b，m'·b ≤ m·a（全部回补取等）
def legal (s : OptChong) : Act → Prop
  | .short m .. | .partialExit m .. => 0 ≤ m ∧ m ≤ s.N
  | .shortRev m b .. => 0 ≤ m ∧ s.N + m ≤ s.cap ∧ m * b ≤ s.flex
  | .earn m a m' b .. => s.C ≤ 0 ∧ 0 ≤ m ∧ m ≤ s.N ∧ m' * b ≤ m * a ∧ s.N − m + m' ≤ s.cap
  | .roll .. => True
def step : OptChong → Act → OptChong
  -- roll:            I += N·π'，R += N·iv K S_T，K := K'，T := T'，F += f
  -- short/shortRev:  R += m·a，I += m·b，F += f（N 末态不变）
  -- partialExit:     R += m·px，N −= m，F += f
  -- earn:            R += m·a，I += m'·b，N += m' − m，F += f
theorem cost_identity (s₀ : OptChong) (acts : List Act) (hlegal : 逐步合法) :
  (run s₀ acts).C = s₀.C
    + Σ_{第 k 次 roll} N_k · (π'_k − iv K'_k S_k)            -- 新约时间价值 tv_k（N_k、K_k 为该次换月前的状态）
    + Σ_{第 k 次 roll} N_k · (iv K'_k S_k − iv K_k S_k)      -- 换行权价造成的内在价值差（同行权价时为 0）
    − Σ_{short, shortRev} m · (a − b)                          -- 短差已实现收益
    − Σ_{partialExit} m · px                                   -- 部分卖出回收
    − Σ_{earn} (m · a − m' · b)                                -- 挣筹码回合的留存现金（全部回补时为 0）
theorem units_identity : (run s₀ acts).N = s₀.N − Σ_{partialExit} m + Σ_{earn} (m' − m)
```

**精确中文**：换月一次成本增加 N_k·(π′ − iv(K_k, S_T))，拆为新约时间价值与新旧内在价值差两部分，N_k、K_k 取该次换月前的状态。第一相短差（先卖后买或先买后卖）不改变张数，按已实现收益抵减成本；先买后卖要动用机动资金，并受容量约束。部分卖出降低成本并减少张数。第二相挣筹码回合把卖出所得全部回补时成本不变、张数增加，留存的现金按其数额降低成本。恒等式没有近似，费用单列在 F。

**命名选择登记（期权重与 `CONTEXT.md` 的对齐；均为 Fin 扩展，不在 `CONTEXT.md` 已有裁定之内）**
1. **标的与品种续接**：期权重的标的取正股 S，承载工具是该标的的看涨合约链，换月视为同一重内的品种续接。另一读法：`CONTEXT.md:27`「重绑死标的……对固定交易品种」，若把每个合约当作独立品种，则换月 = 结束旧重、开新重，本金与成本不连续，OF3 的单重记账不跨越换月。原典中缠师在权证自身的 K 线上判断买卖点（015:976「根据5分钟线的背弛出了大半」，对象是 038004 权证本身），这支持把权证当独立品种的读法。本稿取前一读法，挂为命名选择。
2. **声部**：`CONTEXT.md:24/29`：每次进出生成一个声部，方向由本级结构证书逐次决定。换月由日历触发，不由结构证书触发，不改方向，也不经过 0。本稿把换月记为同一声部内的工具替换，不生成新声部。
3. **容量口径**：`CONTEXT.md:30`「规模 ＝ 该操作级别的容量」。本稿 cap 按看涨合约张数计（Q_units 口径）；另一口径是按 Δ 等值的正股股数计。参数化，待裁。
4. **第二相增量记账**：第二相挣来的张数 N − N₀ 按增长权益 G 记（`CONTEXT.md:40`「属重，不是本金，不自动进 Q」）；留存现金记入 cash_g。

**标签**：N｜Fin。**预期**：可证（对动作序列归纳，`ring`）。

**原典依据**
- 000:24[134–206]（缠师正文）[T1]：「既然波动是市场风险所在，那么相应地就提供了利用市场的风险，利用一切值得利用的波动把持有成本往0甚至负数干下去的机会，这样，无论牛熊，都无所谓了。」
- 031:26[176–262]（缠师正文）[增补]：「可以用部分机动的资金去弄点短差（注意，针对每只买入的股票，都要留部分机动的资金，例如1/10），让成本降下来，但每次短差，一定不能增加股票的数量，这样，成本才可能真的降下来」。语境是第一相：031:26[128–139]「但如果没这水平，下跌了」。
- 031:28[0–74]（缠师正文）[增补]：「股票开始上涨后，一定要找机会把股票的成本变成0，除了途中利用小级别不断弄短差外，还要在股票达到1倍升幅附近找一个大级别的卖点出掉部分，把成本降为0。」（`partialExit` 的依据）
- 031:28[120–179]（缠师正文）[增补]：「当股票成本为0以后，就要开始挣股票。也就是利用每一个短差，上面抛了以后，都全部回补，这样股票就越来越多，而成本还是0。」（`earn` 的依据）
- 026:34[34–53]（缠师正文）[二级·正文未准入]：「无论是先买后卖与先卖后买，效果是一样的」（`shortRev` 的依据）。
- 026:34[471–595]（缠师正文）[二级·正文未准入]：「对权证也不例外，例如已经停掉的某认购权证，本ID最终在最后几天上涨到1块多完全出掉时，当时的成本是负的2块8毛多，注意，本ID的仓位是一直不变的，最开始多少就是多少，上上下下，卖点的时候变少，买点的时候又回复原来的数量，但绝对不加仓，一开始就买够。」（权证上成本做到负数的实例；单一合约，没有换月）
- 015:976[167–235]（缠师答疑回复，作业讲评）[二级]：「昨天根据5分钟线的背弛出了大半，把剩下的成本是0了。本ID作权证，特别是认沽，第一轮上去都会这样减仓操作，只持有成本是0的仓位等待第二波」。部分卖出进入零成本的权证实例（总计划 OF6 的一致性核对，不当底线）。
- 词汇：`CONTEXT.md:24`（重）、`:26`（无专属筹码的短差属主重仓位）、`:27`（重绑死标的）、`:29`（重内单向不穿零）、`:30`（规模 = 容量）、`:36`（Q_units / Q_amount）、`:40`（增长权益 G）。总计划 D4（C = I − R 带符号）。

**证明思路**：逐个动作验证 C 的增量：roll 为 N(π′ − iv K S_T) = N(π′ − iv K′ S_T) + N(iv K′ S_T − iv K S_T)；short 与 shortRev 为 m·b − m·a；partialExit 为 −m·px；earn 为 m′·b − m·a。对 acts 归纳，`ring_nf`。

**反方意见的处置**
- 甲-17 照改：恒等式中的 N、K 改为逐次换月前的状态；短差加 m ≤ N；cap 写进结构并进入合法性条件。
- 乙-4 照改：补 `partialExit`（031:28 的主路径）、先买后卖的 `shortRev`（026:34）与机动资金上限（031:26）、第二相 `earn`；031:28 不再用省略号删去「出掉部分」一句；015:976 从 OF3-6 移到这里。
- 乙-6 照改：增加四项命名选择登记。

---

### OF3-2 零成本的末态与全程判据

**载体与命题草图**
```lean
def ZeroCost (s : OptChong) : Prop := s.C ≤ 0 ∧ 0 < s.N
def ZeroCostFee (s : OptChong) : Prop := s.C + s.F ≤ 0 ∧ 0 < s.N        -- 对应 Fund 轨的含费成本 Cf ≤ 0
theorem zeroCost_iff_gross : ZeroCost s ↔ s.I ≤ s.R ∧ 0 < s.N          -- 字面版（定义改写）
-- Π(acts) := Σ_short m(a − b) + Σ_shortRev m(a − b) + Σ_exit m·px + Σ_earn (m·a − m'·b)
-- 末态版（同行权价换月）
theorem zeroCost_end_iff (hsame : ∀ 第 k 次 roll, K'_k = K_k) (hN : 0 < (run s₀ acts).N) :
  ZeroCost (run s₀ acts) ↔ Π acts + (− s₀.C) ≥ Σ_{第 k 次 roll} N_k · tv_k
-- 全程版（逐前缀）
theorem zeroCost_always_iff (hsame) (hN : ∀ t ≤ acts.length, 0 < (run s₀ (acts.take t)).N) :
  (∀ t ≤ acts.length, ZeroCost (run s₀ (acts.take t))) ↔
    ∀ t ≤ acts.length, Π (acts.take t) + (− s₀.C) ≥ Σ_{第 k 次 roll，k 在前 t 步内} N_k · tv_k
```

**精确中文**：按字面，「已实现收益 ≥ 累计权利金」只是 C = I − R ≤ 0 的改写。有内容的形式（同行权价换月）有两版：末态零成本当且仅当全部已实现回收（短差收益、部分卖出、挣筹码留存）加上起始的负成本余量 −C₀，不少于各次换月时间价值账单 N_k·tv_k 之和；全程零成本当且仅当这个不等式对每个前缀都成立。中途成本可能先变正再回到非正，末态版不排除这种情形。

**标签**：N｜Fin。**预期**：可证。

**原典依据**：031:24[0–73]（缠师正文）[T1]：「一个最简单又最有效的管理，就是当成本为0以前，要把成本变为0；当成本变成0以后，就要挣股票，直到股票见到历史性大顶，也就是至少出现月线以上的卖点。」031:28[0–74]（缠师正文）[增补]，引文见 OF3-1。总计划 §4.4 OF3、D4「零成本态 C ≤ 0 ∧ N > 0」。

**证明思路**：字面版展开 C、`sub_nonpos`。末态版：由 OF3-1 代入 hsame，内在价值差项为 0，`C_end = C₀ + Σ N_k tv_k − Π`，整理不等式。全程版：对每个前缀用末态版。

**反方意见的处置**：甲-13 照改：分末态版与逐前缀版，中文不再说「保持当且仅当」而不区分。乙-4、乙-8：031:28 引全，不再用省略号删去机制句。

---

### OF3-3 第二相处方照搬到期权重时零成本态不封闭

**载体与命题草图**
```lean
-- (a) 正股对照（非 Fin，归 Fund 轨 G4，此处只引用不重述）：
--     Fund G4a rt2Q_Cf_exact：分数股现金中性的全部回补回合，含费成本 Cf 精确不变；
--     Fund G4b Z_invariant：零成本态在第二相回合、留底仓的减仓等操作下保持（最终清仓使其非吸收）
-- (b) Fin：期权不能「只持有」，到期强制结算；维持敞口须换月。第二相照搬（全部回补 + 同行权价换月）时：
theorem opt_phase2_earn_cost_invariant (h : m' * b = m * a) : (step s (.earn m a m' b 0)).C = s.C
theorem opt_phase2_roll_raises (hs : ZeroCost s) (htv : 0 < π' − iv s.K S_T)
    (hsmall : − s.C < s.N * (π' − iv s.K S_T)) : ¬ ZeroCost (step s (.roll S_T s.K π' f T'))
theorem opt_exactZero_broken_first_roll (hC : s.C = 0) (hN : 0 < s.N) (htv : 0 < π' − iv s.K S_T) :
  ¬ ZeroCost (step s (.roll S_T s.K π' f T'))
-- (c) 张数放大：每个全部回补回合使 N 增加 m(a − b)/b，下一次换月账单 N·tv 随之增加
theorem opt_phase2_bill_grows (h : m' * b = m * a) (hab : b < a) : (step s (.earn m a m' b 0)).N > s.N
```

**精确中文**：原典第二相（成本为 0 以后）的处方是「挣股票」：每个短差卖出后把所得全部回补，股数增加而成本不变。正股按这一处方，零成本态保持（Fund 轨 G4a、G4b）。期权重照搬同一处方：挣筹码回合同样不改变 C；但期权不能只持有，到期必须结算，要保住敞口就得换月，同行权价换月让成本增加 N_k·tv_k。所以期权重的零成本态在第二相照搬的动态下不封闭；成本恰好为 0 的期权重（031:28 的目标态）在第一次 tv > 0 的换月后就失去零成本。挣筹码使 N 增加，下一次换月账单随之放大。若只考虑「只持有、只换月」，那是原典之外的简化动态，结论相同。

**标签**：N｜Fin（对照定理归 Fund）。**预期**：可证（带 tv > 0 前件；前件必要性见 OF3-5）。

**原典依据**（正股侧教义，本条只与之对照；Fin 结论不回引作原典依据）
- 031:24[0–73]（缠师正文）[T1]，引文见 OF3-2（「当成本变成0以后，就要挣股票」）。
- 031:28[120–179]（缠师正文）[增补]：「当股票成本为0以后，就要开始挣股票。也就是利用每一个短差，上面抛了以后，都全部回补，这样股票就越来越多，而成本还是0。」
- 031:30[52–148]（缠师正文）[增补]：「特别挣股票的阶段，一般一个股票，盘整的时间都占一半以上，如果一个股票在上涨后出现大型盘整，只要超大级别卖点没出现，这个盘整会让你的股票不仅把抛掉的全挣回来，而且比底部的数量还要多，甚至多很多。」
- 049:52[0–20]（缠师正文）[增补]：「在成本为0后的挣筹码操作中道理是一样的。」
- 035:32[351–369]（缠师正文）[增补]：「只有当成本为0时，才算真正脱离风险。」
- 022:168[35–54]（缠师答疑回复）[二级]：「如果技术不过关，尽量别碰快到期的权证。」
- 总计划 §4.3 G2「031 两相规则」、G4（正股零成本态因 031:28 的清仓退出不是全动态吸收态；本条的「不封闭」限定在第二相照搬的动态）。

**证明思路**：由 OF3-1：earn 在 m′b = ma 时 ΔC = 0；roll 后 C′ = C + N·tv，hsmall ⇒ C′ > 0。C = 0 时 hsmall 化为 0 < N·tv，由 hN、htv。(c)：m′ − m = m(a − b)/b > 0。

**反方意见的处置**：乙-5 照改：正股对照从「只持有不动」改为「零成本 + 挣股票」，并直接引用 Fund 轨 G4a/G4b，不另立同名定理；031:24 的转述恢复为「挣股票」；第一相约束「短差不增数量」不再套到第二相；「只持有」降为注明的简化动态。

---

### OF3-4 「零成本后持有并挣筹码」的期限与张数代价

**载体与命题草图**
```lean
-- 第二相：同行权价换月 m 次，与若干挣筹码回合交错；第 i 个回合留存现金 x_i ≥ 0（m'_i·b_i = m_i·a_i − x_i）
theorem zeroCost_horizon_phase2 (hs : ZeroCost s₀) (hnoRet : ∀ i, x_i = 0) (hnoExit : 无短差、无部分卖出)
    (hτ : 0 < τmin) (htv : ∀ k < m, τmin ≤ tv_k) (hNmin : ∀ k < m, Nmin ≤ N_k) (hm : − s₀.C < m * Nmin * τmin) :
  ¬ ZeroCost (run s₀ acts)
theorem retain_vs_units (hsame) (hnoExit : 无短差、无部分卖出) :
  (run s₀ acts).N − s₀.N = Σ_i m_i (a_i − b_i) / b_i − Σ_i x_i / b_i ∧
  ((∀ t, ZeroCost (run s₀ (acts.take t))) ↔ ∀ t, Σ_{i<t} x_i + (− s₀.C) ≥ Σ_{k<t} N_k · tv_k)
corollary units_cost_of_zeroCost (hall : ∀ t, ZeroCost (run s₀ (acts.take t))) (hb : ∀ i, 0 < b_i ∧ b_i ≤ bmax) :
  Σ_i x_i / b_i ≥ (Σ_k N_k · tv_k − (− s₀.C)) / bmax       -- 为保零成本须少挣的张数下界
```

**精确中文**：时间价值有正下界、按正股处方全部回补时，第二相的期权重在有限次换月内必然失去零成本：最多维持 ⌊(−C₀)/(Nmin·τmin)⌋ 次换月。要在任意长期限内保住零成本，每个挣筹码回合都得留存一部分现金去付换月账单，而留存现金直接减少挣到的张数：少挣的张数至少是（累计时间价值账单 − 起始负成本余量）/ 最高回补价。正股零成本后可以一边持有一边挣筹码，成本不变；期权重只能在「保零成本」与「挣张数」之间此消彼长。075:227、068:136 所说「在0成本后再增加持有的筹码」「保持0成本，一年增加1到2倍的筹码」，用期权按原处方照做是复制不了的。

**标签**：N｜Fin。**预期**：可证。

**原典依据**
- 075:227[0–85]（课间解盘）[二级]：「五、有些股票是值得持有20年，等待整个牛市结束才抛出的，一旦选择了这种股票，就是天荒地老、海枯石烂地持有，但可以根据中短线的波动去把成本降低、在0成本后再增加持有的筹码。」
- 068:136[226–272]（课间解盘）[二级]：「现在，本ID对这股票的要求很低，保持0成本，一年增加1到2倍的筹码，别人挣钱，本ID挣筹码。」
- 031:24[0–73]（缠师正文）[T1]，引文见 OF3-2。总计划 §4.4 OF1（期限阶梯）、OF3。

**证明思路**：由 OF3-1，`C_m = C₀ + Σ N_k tv_k − Σ x_i ≥ C₀ + m·Nmin·τmin > 0`（x_i = 0）。`retain_vs_units`：每个回合 Δ N = m(a − b)/b − x/b，ΔC = −x；求和后用 OF3-2 的逐前缀版。推论：b_i ≤ bmax ⇒ x_i/b_i ≥ x_i/bmax，再代入全程条件。

**反方意见的处置**：乙-5 照改：「零成本后持有 20 年」改为「零成本后持有并挣筹码」；期权侧按 N_k 随时间增长重算，并给出保零成本与挣张数之间的精确代价。

---

### OF3-5 时间价值正性的模型条件

**载体与命题草图**
```lean
theorem euroCall_tv_pos (P : CRRParams) (hR : 1 < P.R) (hn : 0 < n) (hS : 0 < S)
    (hreach : P.K < P.u ^ n * S) : 0 < euroCall P n S − callIntrinsic P.K S
example : let P : CRRParams := ⟨2, 1/2, 1, 40, …⟩        -- u = 2，d = 1/2，R = 1，K = 40
  euroCall P 1 100 = 60 ∧ callIntrinsic 40 100 = 60    -- R = 1 且全部叶子实值：tv = 0
```

**精确中文**：R > 1 时，只要价格能到达实值区，看涨时间价值严格为正，每次同行权价换月都严格抬高成本。R = 1（D5 允许的 r = 0）且全部叶子都在实值区时，时间价值为 0，换月不抬高成本，零成本可以保住。所以 OF3-3 的「tv > 0」前件不能去掉，「不封闭」的严格形式依赖模型。

**标签**：M(CRR)｜Fin。**预期**：正面可证；R = 1 反例可否证（数值已手算）。

**原典依据**：无（模型命题）。

**代码依据**（#2747，在途）：`euroCall_ge_discounted`（S − K/Rⁿ ≤ euroCall）、`euroCall_nonneg`、`amerCall_eq_euroCall`（1 ≤ R 时美式 = 欧式）、`amerCall_timeValue_nonneg`、`amerCall_strictMono_of_reachable`。D5「时间价值对剩余期限单调不降、r ≥ 0、零股息」。

**证明思路**：S > K：euroCall ≥ S − K/Rⁿ > S − K（Rⁿ > 1，K > 0）。S ≤ K < uⁿS：iv = 0；最高叶子收益 uⁿS − K > 0，风险中性概率 pⁿ > 0，其余叶子 ≥ 0 ⇒ 价格 > 0。反例：p = (1 − 1/2)/(2 − 1/2) = 1/3，q = 2/3，叶子 200、50 均 ≥ 40，价格 = (1/3·160 + 2/3·10)/1 = 60 = 100 − 40。

**反方意见的处置**：两路均无针对本条的异议。

---

### OF3-6 看跌的换月成本方向与看涨不同（单列登记，D5 第一阶段不做）

**载体与命题草图**
```lean
example : let P : CRRParams := ⟨2, 1/2, 11/10, 100, …⟩     -- u = 2，d = 1/2，R = 1.1，K = 100
  euroPut P 1 50 = 450/11 ∧ putIntrinsic 100 50 = 50          -- tv = −100/11 < 0
theorem rolls_never_reduce_cost_put_euro_refuted :
  ¬ ∀ P n S, 1 < P.R → 0 ≤ euroPut P n S − putIntrinsic P.K S
theorem amerPut_tv_nonneg := amerPut_timeValue_nonneg      -- 已有（#2747 在途）：美式看跌换月成本不降
```

**精确中文**：欧式看跌在 r > 0、深度实值时时间价值为负，同行权价换月反而降低成本，「换月不降成本」对欧式看跌不成立；美式看跌时间价值 ≥ 0，恢复弱单调。看跌版的 OF3 必须用看跌律（美式或 r = 0）单独陈述，不能由 OF3-1 至 OF3-5 的看涨证明照搬，也不能由 `mirrorInvariant` 推出。

**标签**：M(CRR)｜Fin（看跌单列）。**预期**：欧式反例可否证（数值已手算）；美式弱单调可证（已有）。

**原典依据**：无（模型命题）。总计划 D5「r > 0 时欧式看跌违反『时间价值单调』与下界 max(K−S,0) ≤ P，所以看跌用美式（有提前行权区）或限定 r = 0」。原 basis 中的 015:976 已移到 OF3-1。

**证明思路**：p = (1.1 − 0.5)/1.5 = 0.4，q = 0.6；叶子 100、25 的看跌收益 0、75；价格 = 0.6·75/1.1 = 450/11 ≈ 40.91 < 50。

**反方意见的处置**：乙-4、乙-7：015:976 移到 OF3-1（零成本路径实例）与 OF3-7（加仓张力）。

---

### OF3-7 「投入以后就不能再增加」在期权重上的两种读法（命名选择登记）

**载体与命题草图**
```lean
inductive NoAddReading
  | units    -- (甲) Q_units 不增：第一相张数不超过首建 N₀；换月不改张数，合规；第二相增量记 G（units_g），不算增加投入
  | amount   -- (乙) Q_amount 不增：重的外部资金净投入不增；换月权利金只能用重内现金（短差收益、部分卖出、挣筹码留存）支付
-- (乙) 下短差回补由同一回合的卖出所得支付，不算外部资金；只有换月的净支出 N_k·tv_k 可能需要外部资金
def extFunding (s₀ acts) : ℚ := Σ_{第 k 次 roll} max 0 (N_k · tv_k − 换月时的重内现金)
theorem amount_reading_feasible_iff (hread : .amount) : 可行 ↔ ∀ k, N_k · tv_k ≤ 第 k 次换月时的重内现金
theorem amount_reading_lifetime (hread : .amount) (hπ : ∀ 第 k 次 roll, 0 < π'_k) (htv : ∀ k, 0 < tv_k)
    (hnoCash : 无短差、无部分卖出、无挣筹码留存) : 可行动作序列不含 roll，持仓区间 ⊆ [开仓, 首约到期]
```

**精确中文**：换月必须重新支付权利金。按 (甲)，量档口径是张数（Q_units），换月不改张数，不算加仓，成本按 OF3-1 累加时间价值。按 (乙)，量档口径是资金（Q_amount），外部资金不得增加；换月只能用重内现金支付，可行当且仅当每次换月时重内现金足以支付该次时间价值账单（与 OF3-2 的逐前缀条件同形）；没有任何重内现金来源时期权重不能换月，零成本态最迟在首约到期时随清仓结束。原典对换月沉默；对权证是否加仓的记载有张力：026:34 说「绝对不加仓，一开始就买够」，015:976 记载对 038004 权证「比第一次买的，加了1/2的仓位」。两处一并挂为命名选择，待裁，不由 Fin 结论反推原典。

**标签**：N｜Fin。**预期**：未决（命名选择，待裁）；(乙) 下的可行性刻画与寿命引理本身可证。

**原典依据**
- 031:26[283–321]（缠师正文）[增补]：「这股票该买多少，该占总体资金多少，一开始就应该研究好，投入以后就不能再增加。」
- 026:34[471–595]（缠师正文）[二级·正文未准入]：全文见 OF3-1，含「最开始多少就是多少，上上下下，卖点的时候变少，买点的时候又回复原来的数量，但绝对不加仓，一开始就买够」。实例是单一合约到期前全部卖出，没有换月。
- 015:976[33–113]（缠师答疑回复，作业讲评）[二级]：「10月23到25日是本ID的见仓期，第一波上去后，11月8日减了一半，后来在60天线附近一路回补，加仓是在12月6日、7日两天，比第一次买的，加了1/2的仓位。」
- 031:24[73–127]（缠师正文）[二级·正文未准入]：「一些最坏的习惯，就是股票不断上涨，就不断加仓，这样一定会出问题。买股票，宁愿不断跌不断买，也绝对不往上加码。」
- 词汇：`CONTEXT.md:36`（Q_amount 为逐重资金金额，Q_units 为版本冻结的资产数量）、`:40`（增长权益 G）。总计划 D4「031:24 与 049:52 不冲突」的同类拆读法；D4 已登记 031:24「宁愿不断跌不断买」与 031:26「一次性买入」的张力。

**证明思路**：(乙) 可行性：按换月逐次检查重内现金余额，由 OF3-1 的恒等式计算。寿命：没有重内现金来源时，第一次换月需 N·tv > 0 的外部资金，违反读法，所以可行序列不含 roll；到期 T₀ 强制结算，N 归零。

**反方意见的处置**
- 甲-12 照改：(乙) 原写「投入 I 不增」会把短差回补（I += m·b）也禁掉，与 031:26 认可的短差矛盾；现改为外部资金口径（Q_amount），回补由卖出所得支付不计；寿命引理补 π′ > 0、tv > 0。
- 乙-6 照改：两种读法改用 Q_units / Q_amount 词汇；第二相增量记 G。
- 乙-7 照改：补 015:976 加仓句与 031:24 后半句；「原典对此沉默」改为「对换月沉默，对权证加仓有张力」；026:34 引全，不再删去「上上下下」一句。

---

## 8. 对计划的修正建议

1. **§4.2 T-O1**：
   - 「U 层……最强只能用全序型」改为「U 层没有统一带宽证书（TO1-S5，见证族在 Zigzag 上）」；
   - 「R 层可按实际查询的比较定义证书」补上具体结论：默认九段规则第 0 层在 Zigzag 上预期有带宽证书，6 ≤ w* ≤ 19（TO1-S2）；一般段列上没有（TO1-S2b）；未封顶的中枢延伸判定没有任何带宽证书（TO1-S4），原典口径的封顶版另立 TO1-S4b；
   - 「⇔ 已被 #2746 以 [0,2,1] 与 [1,2,0] 否证」：该见证 2 段、结构全空，建议改引非退化的 iso4A/iso4B（TO1-S7）与定价像见证 TO1-F4；
   - 「稳定半径遇并列即为 0」：并列须在折线顶点上定义（TO1-S6），否则任何真实折线半径恒为 0。
2. **§4.2 T-O4**：
   - (i) 的界还隐含第三个前提「退出由价位触发」；三个前提都不是原典规定，T-O4(i) 应改为 Fund 组的执行层模型，不写「原典内生 L8」；结构确认退出见 TO4-3（未决）；
   - (iii)「跳空分支上期权严格占优」无条件不成立（TO4-5 反例），改为最坏情形下的 ⇔：Nc(π+φ) < N(p − X_S)；价格下界 0 标为命名的制度假设（068:38 原文说还可以取负值）。
3. **§4.4 OF3**：「零成本后持有 20 年不可复制」改为「零成本后持有并挣筹码，按原处方不可复制；保零成本须以少挣张数为代价」（OF3-3、OF3-4）；「保持零成本 ⇔ 已实现收益 ≥ 累计权利金」改为 OF3-2 的逐前缀版；031:24 的转述恢复「挣股票」。
4. **§4.4 OF6**：015:976 同一行还记载了对权证的加仓，与 026:34「绝对不加仓」有张力，建议一并登记（OF3-7）。
5. **D5（006）**：D5 引 006:22 时没有给例外从句「除非行情特别不好」标层级；该从句在 [57–114]，不在 T1 片段 [114–194] 内，应标 [二级·正文未准入]，列入 T 线准入清单。
6. **D2 迁移票**：按 §1 P0 列出「不迁 Fin」的纯结构件清单。
7. **§3.1 (c) 与 §4.4 OF3 的「重」**：期权重的四项命名选择（品种续接、声部、容量口径、G 记账，见 OF3-1）建议登入总计划 §4.3 末尾的「与 `CONTEXT.md` 的出入登记」。

---

## 9. 引文层级与归属要点

**逐条重算的字符区间**（按原行 `str.find` 定位，层级按两张准入表的 author_spans 判定）：

| 引文 | 区间 | 归属 | 层级 |
|---|---|---|---|
| 072:40 | [0–98] 全行 | 缠师正文 | T1 |
| 018:24 | [115–171] | 缠师正文 | T1 |
| 020:56 | [0–47]（准入片段为 [0–90]，本稿只引前一句） | 缠师正文 | T1 |
| 033:16 | [113–196] | 缠师正文 | T1 |
| 018:64 | [0–71] | 缠师正文 | T1 |
| 026:18 | [0–47] | 缠师正文 | T1 |
| 026:20 | [0–84] | 缠师正文 | T1 |
| 000:24 | [134–206]（整句，不再从 163 起截断） | 缠师正文 | T1 |
| 031:24 | [0–73]（整句，不再从 31 起截断） | 缠师正文 | T1 |
| 031:24 | [73–127] | 缠师正文 | 二级·正文未准入 |
| 006:22 | [114–194] | 缠师正文 | T1 |
| 006:22 | [57–114] | 缠师正文 | 二级·正文未准入 |
| 031:26 | [128–139]、[176–262]、[283–321] | 缠师正文 | 增补 |
| 031:28 | [0–74]、[120–179] | 缠师正文 | 增补 |
| 031:30 | [52–148] | 缠师正文 | 增补 |
| 035:32 | [351–369] | 缠师正文 | 增补 |
| 049:52 | [0–20]（避开 [64–88] 的娇注） | 缠师正文 | 增补 |
| 033:48 | [125–166]（不再写开区间） | 缠师正文 | 二级·正文未准入 |
| 026:34 | [34–53]、[471–595]（T1 片段只有 [352–433]） | 缠师正文 | 二级·正文未准入 |
| 031:16 | [247–328] | 缠师正文 | 二级·正文未准入 |
| 068:38 | [34–62]、[111–133] | 缠师正文 | 二级·正文未准入 |
| 009:32 | [83–109] | 缠师正文 | 二级·正文未准入 |
| 074:46 | [0–38] | 缠师正文 | 二级·正文未准入 |
| 074:50 | [0–75] | 缠师正文 | 二级·正文未准入 |
| 006:42 | [0–66]、[66–130] | 缠师答疑回复（回复区无署名，按排版推定） | 二级 |
| 008:188 | [8–41] | 缠师答疑回复 | 二级 |
| 015:976 | [33–113]、[167–235] | 缠师答疑回复（作业讲评） | 二级 |
| 022:168 | [35–54] | 缠师答疑回复 | 二级 |
| 022:636 | [0–87] 全行 | 缠师答疑回复 | 二级 |
| 042:269 | [43–78] | 缠师答疑回复 | 二级 |
| 068:136 | [226–272] | 课间解盘 | 二级 |
| 075:227 | [0–85] | 课间解盘 | 二级 |

- 006:38 是网友提问（冰火），只作语境，不作原文。
- 正文未准入、建议列入 T 线准入清单的片段：006:22[57–114]、026:34[34–53]、026:34[471–595]、033:48[125–166]、031:24[73–127]、031:16[247–328]、068:38[34–62]、068:38[111–133]、009:32[83–109]、074:46、074:50。
- 已核对：限定词「基本」「几乎」「一般来说」在所引片段中全部保留；不再用省略号删去机制句（031:28、026:34）。起草稿 notes 三称「已逐行核对 author_spans」不准确（000:24、031:24、020:56、033:48 的区间与实际引文不符），本表为重算结果。

---

## 10. 待 Lean 核验清单（按优先级）

1. TO1-S4 / S5 / F6 的漂移锯齿族（ℕ，`segsOfPricesNat`）：核、离核位置 j ∈ {w+2, w+3}、带内比较、`window?` 一侧 none 一侧 some；w = 2 与 w = 5 两个实例的 walkRow（[5] 对 []；[7] 对 [9]）。
2. TO1-F4 新见证：正股 [10,11,10,13,12] 与期权 [3/2,12/5,13/10,21/5,31/10] 的 walkRow = [3]、greedyCenters = [(0,3)]、顶点 0 与 2 的比较翻转；完整 StructIso 用 `decide +kernel` 试。
3. TO1-S7：iso4A/iso4B 的 `¬ AgreeOn (Band 1)`（已有 `iso4A_iso4B_cut_witness` 的最后一项可直接改写）。
4. TO1-S2 下界 w* ≥ 6（依赖 1）；上界先用 smallmodel 穷举 w ∈ [6, 19]。
5. TO1-S2b：按骨架取定具体数值，核 zZone 外缘、`blockExtWithin` 与两侧 walkRow。
6. TO4-2 两个见证；TO4-5 的 200 对 240、100 对 140。
7. E006-3：(b) euroCall = 9480/1071，(a′) 在该参数下的 60/7；E006-2、E006-4 的 `norm_num`。
8. OF3-5 的 R = 1 反例（60）；OF3-6 的 euroPut = 450/11。
9. TO4-3：改动末端点后 R2 改写的最短可观察前缀；K 线层见证构造。

---

## 11. 过程披露

- 本轮只读仓库：读了总计划、`CONTEXT.md`、`formal_math/Chan/`（CarryNine、Zigzag、Rule、Center 的相关定义）、`formal_lab/ChanLab/Proved/Tower/`（BlockLengthBounds、Evaluator、Prefix、Invariance、RowInvariance、StructuralStopLoss）、两张准入表与原典相关行；用 `git show origin/main:…` 只读查看 #2746 已合入的 Option 文件；用 `gh pr view` 与 `gh pr diff 2744/2747` 管道只读查看在途 PR，没有落盘。
- 引文区间用内联 Python 对原行逐条重算，没有写临时文件。
- 只写了本文件。所在目录 `/home/workspace/fm/tmp-work/tracks/batch1/` 已存在（对它执行过一次无副作用的 `mkdir -p`），其中另有 `fund.md`、`x.md` 两个兄弟轨文件；本轮只读了 `fund.md` 的 G4a/G4b 以便对齐引用，没有改动它们。
- 没有 git 写操作，没有运行 lake、lean、cargo，没有开 issue、PR 或评论，没有启动子代理。没有读 `docs/adr/`、`.chanlun/definitions/`、`analysis/`、`rust/`。
- 转录两路反方各自的过程披露：甲路审查中曾把 #2747 的 diff 写到 `/tmp/rv_2747.diff` 后随即删除；乙路执行过一次 `git fetch -q origin main`（更新远端跟踪引用）。二者均为反方阶段的行为，本轮没有重复。
