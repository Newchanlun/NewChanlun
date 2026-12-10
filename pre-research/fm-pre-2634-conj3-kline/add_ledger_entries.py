import json, re

REPO = "/Users/silencehan/OrbStack/ubuntu/var/tmp/fm-pre-2634-conj3-kline/repo"
LEDGER = f"{REPO}/formal_lab/ledger.jsonl"

# Build notes dictionary for clarity
CUSTOM_NOTES = {
    # Base/OrderInvariance.lean
    "ChanLab.Base.classifyTriple_mapBarEmb": "K 线三元组局部顶底分型判定对严格保序嵌入不变。",
    "ChanLab.Base.mapLocalFractal_injective": "分型保序映射单射引理。",
    "ChanLab.Base.mapLocalFractal_extreme": "分型极值在严格保序嵌入下的像等于原极值的像。",
    "ChanLab.Base.mapLocalFractal_extremeAt": "分型极值下标在严格保序嵌入下不变。",
    "ChanLab.Base.mapLocalFractal_range": "分型区间在严格保序嵌入下按端点映射。",
    "ChanLab.Base.scanLocalFractals_mapEmb": "局部顶底分型扫描对严格保序嵌入协变，下标不变。",
    "ChanLab.Base.validPenPair_mapEmb": "合法成笔对判定对严格保序嵌入不变。",
    "ChanLab.Base.penPivots_mapEmb": "笔枢轴链抽取对严格保序嵌入协变，下标不变。",
    "ChanLab.Base.parsePens_mapEmb": "规范化后成笔解析对严格保序嵌入协变，下标不变。",
    "ChanLab.Base.parsePens_klineNormalize_mapEmb": "K 线包含规范化到成笔解析全链路对严格保序嵌入协变。",
    "ChanLab.Base.mapPen_dir": "笔映射保持方向不变。",
    "ChanLab.Base.mapPen_range": "笔映射保持高低区间按端点像对应。",
    "ChanLab.Base.mapPen_source": "笔映射保持原始 K 线下标跨度不变。",
    "ChanLab.Base.mapSegment_toSeg": "线段映射与转底层段交换。",
    "ChanLab.Base.segmentTrace_mapEmb": "线段特征序列状态机轨迹对严格保序嵌入协变。",
    "ChanLab.Base.parseSegments_mapEmb": "由笔解析线段对严格保序嵌入协变，下标不变。",
    "ChanLab.Base.segmentBase_mapEmb": "K 线包含到线段基底 segmentBase 对严格保序嵌入协变，段数与原始 K 线跨度不变。",
    "ChanLab.Base.dualSegment_toSeg": "对偶线段与转底层段交换（方向与高低对偶）。",
    "ChanLab.Base.segmentTrace_dual": "线段特征序列状态机轨迹在取对偶并翻转初始方向下严格对偶。",
    "ChanLab.Base.parseSegments_dual": "线段解析在取对偶并翻转方向下严格对偶。",
    "ChanLab.Base.segmentBase_dual": "K 线到线段基底 segmentBase 在取对偶并翻转初始包含方向下严格对偶，下标不变。",
    "ChanLab.Base.segmentBase_sameOrderType": "同序型（SameOrderType）K 线列经 segmentBase 产出逐段同方向、同源跨度、端点同序型的段列。",

    # Signal/OrderInvariance.lean
    "ChanLab.Signal.walkRow_dual": "满足接口律的块规则下，walkRow 在取对偶段列下完全不变。",
    "ChanLab.Signal.confirmedRow_dual": "满足接口律的块规则下，confirmedRow 在取对偶段列下完全不变。",
    "ChanLab.Signal.greedyCenters_mapEmb": "贪心中枢列对严格保序嵌入协变（起止下标不变）。",
    "ChanLab.Signal.greedyCenters_dual": "贪心中枢列在取对偶段列下起止下标不变且核外缘严格对偶。",
    "ChanLab.Signal.decompAtDepth0?_mapEmb": "深度 0 信号分解 decompAtDepth0? 对严格保序嵌入协变。",
    "ChanLab.Signal.decompAtDepth0?_dual": "深度 0 信号分解 decompAtDepth0? 在取对偶段列下严格对偶。",
    "ChanLab.Signal.decompAtDepth?_mapEmb": "任意深度与起点的信号分解 decompAtDepth? 对严格保序嵌入协变。",
    "ChanLab.Signal.decompAtDepth?_dual": "任意深度与起点的信号分解 decompAtDepth? 在取对偶段列下严格对偶。",
    "ChanLab.Signal.phaseAt_mapEmb": "任意层阶段 phaseAt 对严格保序嵌入不变。",
    "ChanLab.Signal.thirdGeometry_mapEmb": "三类买卖点几何条件 thirdGeometry 对严格保序嵌入不变。",
    "ChanLab.Signal.thirdPoint_mapEmb": "三类买卖点 thirdPoint 对严格保序嵌入不变。",
    "ChanLab.Signal.isThirdBuy_mapEmb": "三买 isThirdBuy 对严格保序嵌入不变。",
    "ChanLab.Signal.isThirdSell_mapEmb": "三卖 isThirdSell 对严格保序嵌入不变。",
    "ChanLab.Signal.isPseudoThirdBuy_mapEmb": "类三买 isPseudoThirdBuy 对严格保序嵌入不变。",
    "ChanLab.Signal.isPseudoThirdSell_mapEmb": "类三卖 isPseudoThirdSell 对严格保序嵌入不变。",
    "ChanLab.Signal.oscillationPoint_mapEmb": "中枢震荡买卖点 oscillationPoint 对严格保序嵌入不变。",
    "ChanLab.Signal.isConfirmedOscillationBuy_mapEmb": "确认震荡买点对严格保序嵌入不变。",
    "ChanLab.Signal.isConfirmedOscillationSell_mapEmb": "确认震荡卖点对严格保序嵌入不变。",
    "ChanLab.Signal.firstPoint_mapEmb": "一类买卖点 firstPoint 在保序等价力度判官下对严格保序嵌入不变。",
    "ChanLab.Signal.secondStrength?_mapEmb": "二类买卖点力度判定 secondStrength? 在保序等价力度判官下对严格保序嵌入不变。",
    "ChanLab.Signal.phaseAt_dual": "任意层阶段 phaseAt 在取对偶分解下不变。",
    "ChanLab.Signal.oscillationPoint_dual": "中枢震荡买卖点在取对偶分解下买卖严格互换。",
    "ChanLab.Signal.orderBarSpan?_mapEmb": "K5 下单 K 线跨度 orderBarSpan? 对严格保序嵌入不变。",
    "ChanLab.Signal.orderBarLast?_mapEmb": "K5 落单原始 K 线下标 orderBarLast? 对严格保序嵌入不变。",
    "ChanLab.Signal.orderBarLast?_dual": "K5 落单原始 K 线下标 orderBarLast? 在取对偶分解下不变。",
    "ChanLab.Signal.kline_orderEmb_full_invariance": "K1 与 K5 抽象总定理：严格保序嵌入下两张 K 线图从包含、分型、笔、线段、全层切点到阶段、纯序买卖点与 K5 下单下标完全一致。",
    "ChanLab.Signal.kline_strictAnti_full_mirror": "K2 与 K5 抽象总定理：严格单调减映射（高低互换并翻转初始包含方向）下两张 K 线图全层切点与 K5 下单下标相同、买卖点严格镜像对偶。",
    "ChanLab.Signal.kline_sameOrderType_full_invariance": "K4 与 K5 抽象总定理：同序型（SameOrderType）两列 K 线全链路结构、全层切点、阶段、纯序买卖点与 K5 下单下标完全一致。",

    # Signal/OptionGreeksModel.lean
    "ChanLab.Signal.OptionGreeks.greeks_call_diff_ge": "模型无关看涨定价面固定 τ, σ 下的 Δ 下界差分不等式。",
    "ChanLab.Signal.OptionGreeks.greeks_call_strictMono_fixed": "模型无关看涨定价面固定 τ, σ 下对标的价严格递增。",
    "ChanLab.Signal.OptionGreeks.greeks_put_diff_ge": "模型无关看跌定价面固定 τ, σ 下的负 Δ 上界差分不等式。",
    "ChanLab.Signal.OptionGreeks.greeks_put_strictAnti_fixed": "模型无关看跌定价面固定 τ, σ 下对标的价严格递减。",
    "ChanLab.Signal.OptionGreeks.greeks_mvt_pair_strict": "K4 看涨中值定理不等式：δLo*(S2-S1) > θHi*|τ2-τ1| + vHi*|σ2-σ1| 保序不翻转。",
    "ChanLab.Signal.OptionGreeks.put_greeks_mvt_pair_strict": "K4 看跌中值定理不等式：(-δHi)*(S2-S1) > θHi*|τ2-τ1| + vHi*|σ2-σ1| 保反序不翻转。",
    "ChanLab.Signal.OptionGreeks.greeks_mvt_sameOrderType": "K4 模型无关充分条件：逐比较对满足中值定理主导且相等端点像相等时两 K 线列同序型。",
    "ChanLab.Signal.OptionGreeks.k1_greeks_call_fixed_invariance": "K1 与 K5 模型无关希腊值层主定理：固定 τ, σ 时看涨期权与正股 K 线全链路一致且同 K 线下单。",
    "ChanLab.Signal.OptionGreeks.k2_greeks_put_fixed_mirror": "K2 与 K5 模型无关希腊值层主定理：固定 τ, σ 时看跌期权与正股 K 线全链路严格对偶且同 K 线下单。",
    "ChanLab.Signal.OptionGreeks.k4_greeks_mvt_kline_invariance": "K4 与 K5 模型无关希腊值层主定理：中值定理充分条件成立时跨时刻与跨隐波两张 K 线图全链路一致且同 K 线下单。",
    "ChanLab.Signal.OptionGreeks.k3_intrinsic_kline_invariance": "K3 与 K5 K 线层正面主定理：所有正股 K 线低点满足 K ≤ b.lo 时，看涨到期内在价值与正股全链路一致且同 K 线下单。",
    "ChanLab.Signal.OptionGreeks.k3_intrinsic_seg_invariance": "K3 段列层正面定理：所有段低点满足 K ≤ s.range.lo 时，看涨内在价值与正股段列切点及深度 0 信号一致。",
    "ChanLab.Signal.OptionGreeks.k3_structural_stop_guard_window_invariance": "K3 与第三批庚 R1 对接主定理：K ≤ GG 且结构保护成立时，首块尾冻结于 j 且保护窗口内内在价值段列与正股切点及信号完全一致。",
    "ChanLab.Signal.OptionGreeks.k1_amerCall_crr_fixed_step_invariance": "K1 美式 CRR 实例主定理：固定剩余步数 n 且可达实值 K < u^n * b.lo 时，美式看涨与正股 K 线全链路一致且同 K 线下单。",
    "ChanLab.Signal.OptionGreeks.k2_amerPut_crr_fixed_step_mirror": "K2 美式 CRR 实例主定理：固定剩余步数 n 且 d^n * b.hi < K 时，美式看跌与正股 K 线全链路严格对偶且同 K 线下单。",
    "ChanLab.Signal.OptionGreeks.k2_amerPut_crr_earlyExercise_exact_mirror": "K2 美式 CRR 提前行权区精确对偶定理：R > 1 且正股全程落入提前行权区 0 < b.lo ∧ b.hi ≤ K*(1-1/R) 时，即使跨步数仍与正股全链路严格对偶。",
    "ChanLab.Signal.OptionGreeks.k3_amerCall_crr_expiry_invariance": "K3 美式 CRR 到期退化推论：n = 0 时美式看涨退化为内在价值截断，K ≤ b.lo 时全链路一致。",

    # Signal/OptionCounterexampleCases.lean
    "ChanLab.Signal.k3CenterWitness_kernel": "K3 3 段反例内核核验：正股 0 中枢、截断后 1 中枢。",
    "ChanLab.Signal.k3CutWitness_kernel": "K3 4 段反例内核核验：正股切点 [3]、截断后切点消失。",
    "ChanLab.Signal.k3P3bWitness_kernel": "K3 5 段反例内核核验：正股切点 5 类三买、截断后消失。",
    "ChanLab.Signal.k4Center_kernel": "K4 线性衰减 3 段反例内核核验：正股 1 中枢、期权 0 中枢。",
    "ChanLab.Signal.k4CRRCenter_kernel": "K4 美式 CRR 4 步衰减反例内核核验：正股 1 中枢、期权 0 中枢。",
    "ChanLab.Signal.k4P3bLost_kernel": "K4 线性衰减 5 段反例内核核验：正股切点 5 类三买、期权消失。",
    "ChanLab.Signal.k4Flip_kernel": "K4 线性衰减 8 段反例内核核验：正股类三买且无类三卖、期权在切点 5 走出类三卖。",
    "ChanLab.Signal.isPseudoThirdSell_gt_len": "越界切点上 isPseudoThirdSell 恒为 false 引理。",
}

CRR_NOTES = {
    "CRRParams.hR_pos": "美式 CRR 参数引理：无风险增长因子 R > 0。",
    "CRRParams.hu_pos": "美式 CRR 参数引理：上涨因子 u > 0。",
    "CRRParams.hd_lt_u": "美式 CRR 参数引理：d < u。",
    "CRRParams.u_sub_d_pos": "美式 CRR 参数引理：u - d > 0。",
    "CRRParams.p_pos": "美式 CRR 风险中性上涨概率 p > 0。",
    "CRRParams.q_pos": "美式 CRR 风险中性下跌概率 q > 0。",
    "CRRParams.p_add_q": "美式 CRR 风险中性概率之和 p + q = 1。",
    "CRRParams.p_lt_one": "美式 CRR 风险中性上涨概率 p < 1。",
    "CRRParams.q_lt_one": "美式 CRR 风险中性下跌概率 q < 1。",
    "CRRParams.p_mul_u_add_q_mul_d": "美式 CRR 无套利鞅条件：p * u + q * d = R。",
    "amerCall_zero_steps_eq_intrinsic": "剩余步数 0 时美式 CRR 看涨等于到期内在价值 max(S - K, 0)。",
    "amerPut_zero_steps_eq_intrinsic": "剩余步数 0 时美式 CRR 看跌等于到期内在价值 max(K - S, 0)。",
    "crrEuro_le_crrAmer": "一般 payoff 下欧式 CRR 价值不超过美式 CRR 价值。",
    "crrEuro_mono": "单调不减 payoff 下欧式 CRR 对标的价单调不减。",
    "crrAmer_mono": "单调不减 payoff 下美式 CRR 对标的价单调不减。",
    "crrEuro_anti": "单调不增 payoff 下欧式 CRR 对标的价单调不增。",
    "crrAmer_anti": "单调不增 payoff 下美式 CRR 对标的价单调不增。",
    "callIntrinsic_mono": "看涨内在价值对标的价单调不减。",
    "putIntrinsic_anti": "看跌内在价值对标的价单调不增。",
    "amerCall_mono": "美式 CRR 看涨价格对标的价 S 单调不减。",
    "euroCall_mono": "欧式 CRR 看涨价格对标的价 S 单调不减。",
    "amerPut_anti": "美式 CRR 看跌价格对标的价 S 单调不增。",
    "euroPut_anti": "欧式 CRR 看跌价格对标的价 S 单调不增。",
    "amerCall_strictMono_of_reachable": "美式 CRR 看涨严格递增条件：K < u^n * S2 且 S1 < S2 时 amerCall S1 < amerCall S2。",
    "amerPut_strictAnti_of_reachable": "美式 CRR 看跌严格递减条件：d^n * S1 < K 且 S1 < S2 时 amerPut S2 < amerPut S1。",
    "amerCall_lipschitz": "美式 CRR 看涨 1-Lipschitz 界：0 ≤ C(S2) - C(S1) ≤ S2 - S1。",
    "amerCall_secantDelta_mem": "美式 CRR 看涨割线差分 Δ ∈ [0, 1]。",
    "amerCall_nodeDelta_mem": "美式 CRR 看涨节点对冲比率 Δ ∈ [0, 1]。",
    "amerPut_lipschitz": "美式 CRR 看跌 1-Lipschitz 界：-(S2 - S1) ≤ P(S2) - P(S1) ≤ 0。",
    "amerPut_secantDelta_mem": "美式 CRR 看跌割线差分 Δ ∈ [-1, 0]。",
    "amerPut_nodeDelta_mem": "美式 CRR 看跌节点对冲比率 Δ ∈ [-1, 0]。",
    "callIntrinsic_convex": "看涨内在价值关于 S 为凸函数。",
    "putIntrinsic_convex": "看跌内在价值关于 S 为凸函数。",
    "crrEuro_convex": "凸 payoff 下欧式 CRR 价格关于 S 为凸函数。",
    "crrAmer_convex": "凸 payoff 下美式 CRR 价格关于 S 为凸函数。",
    "amerCall_convex": "美式 CRR 看涨价格关于标的价 S 为凸函数。",
    "amerPut_convex": "美式 CRR 看跌价格关于标的价 S 为凸函数。",
    "convex_secantDelta_mono": "凸函数的割线斜率关于价位单调不减。",
    "convex_secondDiff_nonneg": "凸函数的等距二阶差分非负（离散 Γ ≥ 0）。",
    "amerCall_secantDelta_mono": "美式 CRR 看涨离散 Δ 对 S 单调不减（离散 Γ ≥ 0）。",
    "amerPut_secantDelta_mono": "美式 CRR 看跌离散 Δ 对 S 单调不减（离散 Γ ≥ 0）。",
    "amerCall_secondDiff_nonneg": "美式 CRR 看涨二阶差分非负（离散 Γ ≥ 0）。",
    "amerPut_secondDiff_nonneg": "美式 CRR 看跌二阶差分非负（离散 Γ ≥ 0）。",
    "crrAmer_ge_payoff": "美式 CRR 价格不低于立即行权价值。",
    "amerCall_ge_intrinsic": "美式 CRR 看涨价格不低于内在价值 max(S - K, 0)。",
    "amerCall_le_spot": "美式 CRR 看涨价格不超过标的价 S。",
    "amerCall_bounds": "美式 CRR 看涨价值界：max(S - K, 0) ≤ C ≤ S。",
    "amerPut_ge_intrinsic": "美式 CRR 看跌价格不低于内在价值 max(K - S, 0)。",
    "amerPut_le_strike": "美式 CRR 看跌价格不超过行权价 K。",
    "amerPut_bounds": "美式 CRR 看跌价值界：max(K - S, 0) ≤ P ≤ K。",
    "euroCall_nonneg": "欧式 CRR 看涨价格非负。",
    "euroCall_ge_discounted": "欧式 CRR 看涨价格不低于 S - K / R^n。",
    "euroCall_ge_intrinsic": "无股息（R ≥ 1）时欧式 CRR 看涨价格不低于内在价值。",
    "amerCall_eq_euroCall": "无股息（R ≥ 1）时美式 CRR 看涨等于欧式 CRR 看涨，永不提前行权。",
    "amerPut_earlyExercise_eq": "正利率（R > 1）美式 CRR 看跌提前行权区：0 < S ≤ K*(1 - 1/R) 时 P = K - S。",
    "amerPut_earlyExercise_exists": "正利率（R > 1）时美式 CRR 看跌存在非空提前行权区且区内 P = K - S。",
    "euro_putCallParity": "欧式 CRR 看跌看涨平价恒等式：C - P = S - K / R^n。",
    "amer_putCallParity_bounds": "无股息（R ≥ 1）美式 CRR 平价不等式：S - K ≤ C - P ≤ S - K / R^n。",
    "crrAmer_step_mono": "非负 payoff 且 R ≥ 1 时美式 CRR 价值随剩余步数单调不减（单步）。",
    "crrAmer_step_mono_le": "非负 payoff 且 R ≥ 1 时美式 CRR 价值随剩余步数单调不减（任意步数 m ≤ n）。",
    "amerCall_step_mono": "R ≥ 1 时美式 CRR 看涨价值随剩余步数增加单调不减。",
    "amerPut_step_mono": "R ≥ 1 时美式 CRR 看跌价值随剩余步数增加单调不减。",
    "amerCall_timeValue_nonneg": "美式 CRR 看涨时间价值非负。",
    "amerPut_timeValue_nonneg": "美式 CRR 看跌时间价值非负。",
    "amerCall_at_zero": "标的价为 0 时美式 CRR 看涨价格为 0。",
    "convex_zero_ray_mono": "过原点的凸函数割线斜率单调不减引理。",
    "amerCall_nodeLeverage_ge_one": "美式 CRR 看涨节点有效杠杆 Ω = Δ * S / C ≥ 1（C > 0 且 S > 0）。",
    "amerCall_secantLeverage_ge_one": "美式 CRR 看涨割线有效杠杆 Ω = Δ_sec * S / C ≥ 1（含单步与双侧割线形式）。",
}

REFUTED_ENTRIES = [
    {
        "name": "ChanLab.Signal.IntrinsicTruncationPreservesCenters",
        "topic": "Signal",
        "source": "#2634 猜想第三批",
        "search_bound": "3..9 段全量（2,269,374 条）+ 10 段前件过滤（3,930 条）+ 12..17 段各 5000 随机样本（种子 263412..263417），最短 3 段反例 [1,0,3,2] (K=2)",
        "note": "已否证（K3 中枢）：看涨到期内在价值截断 max(S-K,0) 遇到 S < K 时把价外压平为 0 制造虚假重叠，3 段反例 [1,0,3,2] 正股 0 中枢、期权凭空生出 1 个 [0,0] 中枢。",
    },
    {
        "name": "ChanLab.Signal.IntrinsicTruncationPreservesCuts",
        "topic": "Signal",
        "source": "#2634 猜想第三批",
        "search_bound": "3..9 段全量（2,269,374 条）+ 10 段前件过滤（3,930 条）+ 12..17 段各 5000 随机样本（种子 263412..263417），最短 4 段反例 [0,1,0,3,2] (K=2)",
        "note": "已否证（K3 切点）：看涨内在价值截断不保持默认九段规则切点，4 段反例 [0,1,0,3,2] 正股切点 [3]、期权切点消失为 []。",
    },
    {
        "name": "ChanLab.Signal.IntrinsicTruncationPreservesPseudoThirdBuy",
        "topic": "Signal",
        "source": "#2634 猜想第三批",
        "search_bound": "3..9 段全量（2,269,374 条）+ 10 段前件过滤（3,930 条）+ 12..17 段各 5000 随机样本（种子 263412..263417），最短 5 段反例 [1,0,1,0,3,2] (K=2)",
        "note": "已否证（K3 类三买）：看涨内在价值截断不保持类三买，5 段反例 [1,0,1,0,3,2] 正股在切点 5 有类三买、期权切点与类三买均消失。",
    },
    {
        "name": "ChanLab.Signal.TimeDriftPreservesCenters",
        "topic": "Signal",
        "source": "#2634 猜想第三批",
        "search_bound": "3..9 段全量 + 12..17 段随机样本（种子 263412..263417），最短 3 段线性衰减反例 [0,1,0,1] (10S-4t)",
        "note": "已否证（K4 线性时间衰减中枢）：存在时间衰减时正股横盘中枢 [0,1,0,1] 在期权图 [0,6,-8,-2] 中枢完全消失。",
    },
    {
        "name": "ChanLab.Signal.AmerCRRTimeDriftPreservesCenters",
        "topic": "Signal",
        "source": "#2634 猜想第三批",
        "search_bound": "美式 CRR 4 步有理数见证（u=3/2, d=1/2, R=1, K=10, n=4..1）及 200 步 8/9 段全量与 15/17 段各 5000 随机样本（种子 263415/263417）",
        "note": "已否证（K4 美式 CRR 时间衰减中枢）：即使全程 S ≥ K=10，正股横盘 [10,11,10,11] 有 1 个中枢，美式 CRR 看涨沿 n=4,3,2,1 衰减后中枢完全消失。",
    },
    {
        "name": "ChanLab.Signal.TimeDriftPreservesPseudoThirdBuy",
        "topic": "Signal",
        "source": "#2634 猜想第三批",
        "search_bound": "3..9 段全量 + 12..17 段随机样本（种子 263412..263417），最短 5 段反例 [1,0,1,0,3,2] (10S-4t)",
        "note": "已否证（K4 类三买消失）：正股 5 段 [1,0,1,0,3,2] 在切点 5 给出类三买，时间衰减后切点与类三买均消失。",
    },
    {
        "name": "ChanLab.Signal.DriftNeverFlipsThirdBuyToThirdSell",
        "topic": "Signal",
        "source": "#2634 猜想第三批",
        "search_bound": "3..9 段全量 + 12..17 段随机样本（种子 263412..263417），最短 8 段纯时间衰减反例 [0,1,0,1,0,1,0,3,2] (10S-3t)",
        "note": "已否证（K4 极性翻转）：正股 8 段 [0,1,0,1,0,1,0,3,2] 在切点 8 给出类三买且全程无类三卖，期权因时间衰减丢失类三买并在切点 5 反向走出类三卖。",
    },
]

new_entries = []

# Scan proved files
proved_specs = [
    (f"{REPO}/formal_lab/ChanLab/Proved/Base/OrderInvariance.lean", "ChanLab.Base", "Base"),
    (f"{REPO}/formal_lab/ChanLab/Proved/Signal/OrderInvariance.lean", "ChanLab.Signal", "Signal"),
    (f"{REPO}/formal_lab/ChanLab/Proved/Signal/AmericanCRR.lean", "ChanLab.Signal.AmericanCRR", "Signal"),
    (f"{REPO}/formal_lab/ChanLab/Proved/Signal/OptionGreeksModel.lean", "ChanLab.Signal.OptionGreeks", "Signal"),
    (f"{REPO}/formal_lab/ChanLab/Proved/Signal/OptionCounterexampleCases.lean", "ChanLab.Signal", "Signal"),
]

for fp, ns, topic in proved_specs:
    with open(fp) as f:
        text = f.read()
    thms = re.findall(r"^(?:theorem|lemma)\s+(\S+)", text, re.M)
    for t in thms:
        full = f"{ns}.{t}"
        if full in CUSTOM_NOTES:
            note = CUSTOM_NOTES[full]
        elif t in CRR_NOTES:
            note = CRR_NOTES[t]
        else:
            raise ValueError(f"Missing note for {full}")
        new_entries.append({
            "name": full,
            "topic": topic,
            "source": "#2634 猜想第三批",
            "search_bound": "",
            "note": note,
        })

new_entries.extend(REFUTED_ENTRIES)

# Read existing ledger lines verbatim
with open(LEDGER) as f:
    existing_lines = [l.rstrip("\n") for l in f if l.strip()]

existing_names = {json.loads(l)["name"] for l in existing_lines}
for e in new_entries:
    if e["name"] in existing_names:
        raise ValueError(f"Duplicate entry: {e['name']}")

# Merge while keeping existing lines completely untouched verbatim
tagged = [(json.loads(l)["name"], l) for l in existing_lines]
for e in new_entries:
    line = json.dumps(e, ensure_ascii=False, separators=(",", ":"))
    tagged.append((e["name"], line))

tagged.sort(key=lambda x: x[0])

with open(LEDGER, "w") as f:
    for _, line in tagged:
        f.write(line + "\n")

print(f"Existing: {len(existing_lines)}, Added: {len(new_entries)}, Total: {len(tagged)}")
