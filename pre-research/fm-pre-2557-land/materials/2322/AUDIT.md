# 票 #2322 收口报告独立复核
工作目录：/Volumes/AgentStorage/fm/tmp/fm-pre-close-2322-audit/。受审报告作者 gemini-4-neon；复核人 gpt-6.2-astra。

基线 55337a31d0c7a8e8c32a77a78b2c1ce4126cf8df。业务源码由该提交的 formal_math 子树导出，Lean 4.36.0 直接编译依赖，Mathlib 以只读搜索路径导入。以下行号分别相对基线、裁定或对撞报告。
 
1. 成立。原见证 SHA256 为 5f80c72aa6ef3ee5cadfbf82cc27b71c1ce3edf13a3ac65b78db386a80344a67。两个指定严格开关下退出 0。六条定理分别打印 propext、Classical.choice、Quot.sound，详见 logs/原见证.log。原文件使用 module，未公开导出这六个名字。
2. 有条件成立。L1 在同一真实 MakesNewExtreme 上把前窗从 [0,1] 换为 [0,4]，两次结果为真、假；没有构造 Center 或计算其 cover，25 是扩窗所含价格。L2 的单元素前提是：按 z.start 重选作用范围时尚未跨过令范围作废的切点，筛后账本为 [z]。外层先取 since 后的有序中枢末项 z；内层从 z.start 重筛，切点的作废条件变弱，原来靠前的中枢因 chronological 和非空覆盖严格早于 z.start。入枢窗要求 z.start < z.start，不能成立。这不排除再离窗，也不排除 internalReversal。Scope.lean 的 last_scope_is_singleton 已对外层末枢推出单元素前提，严格编译退出 0。Internal.lean 的内部反转实例：前缀 [0,3,0,3,16,20,14,24,16,25]，延拓 [12]，层 0，向上，比较 [6,7]、[8,9]，力度 10 和 9，末枢从段 4 开始；单元素前提成立，第一窗 none，第二窗有值，完整 confirmedCase? 返回 some .internalReversal。L3 的人工分析器在 7 个价格点上令两种链 [(1,[4,6]),(0,[4,5])] 均真。L6 的两份输入经同一 fpDecomp 构造，连接段只改 dir，实价与收笔不改；账本、完成块和 closingDir? 均为手工给证，未调用 ofTowerStage?，不能据此宣称规范塔实际生成相应偶数块。L11 用主干 ThrustModel，rho=0 满足闭界，kick、drift 均逐时刻给证；起价、初速、外推力、预算、临界值均为 0，核 [1,2]，内向、预算及带外前件均成立。轨道 0,3,0,3 对任意自然数期限反驳主干 ReturnUnderBudgetStmt，正期限第一步越沿。

3. 成立，并可给出 L4 的分离实例。主干在量化层深前取一个自然数 B。Regression.lean 的 stageClock 在第 k 层读到长度 k+1 的前缀才产生非空段表。令 live、pending 为真，promoted 为假，完成即段表非空。逐层取 B(k)=k+1，任何 n 取 m=n+k+1 即满足；若给一常数 B，从 n=0 取 k=B，完成要求 m≥B+1，期限要求 m≤B，矛盾。per_layer 与 no_uniform 均通过。它分离的是 StageReader 规格，不声称生产分解照此计时。L5：firstPoint 检查走势、中枢、方向、突破等结构条件后调用注入的 judge，没有调用 SmallDivTriggersBigTurn 或 TurnWithoutSameLevelDiv；#2479 的抽象分析器关系不是这条接线。
4. 计数成立，协议符合性不能由计数推出。逐行提取对撞与收口矩阵的名字及标签，81 对集合相同，31 等价、43 分离、7 未定。按 M16a/b/c、M17、M18、M19a/b 依次为 20、5、12、11、8、11、14 对。抽核 12 对如下，未定 7 对均在内：
   * maAvgForce：未定，W5 / sep_ma_avg_force_sign，U1 取无向并列带号；ConsolDiv：未定，W13 / sep_consol_div_disjoint，U2 并收两窗；DivConfirmed：未定，W15 / sep_div_confirmed_gap_through，U3 取越沿。
   * NestedDivChain：未定，W17 无旧分离定理，U4 跳层、非严格包含且须实际观察；WeakSafetySpec：未定，W23 无旧定理，U5 不晚于成枢；LivenessHyp：未定，W24 无旧定理，U6 指定层、统一时界、双向；PullbackHyp：未定，W26 无旧定理，U7 取一致正下界、并列线性。
   * emaSeq：分离，W1 / sep_ema_explicit_seed，合入播种策略；segSlope：分离，W6 / sep_seg_slope_endpoints，取实际端价；evalForce：分离，W11 / sep_eval_force_orient_and_zero，先求势再定向；ThrustModel：分离，W29 / sep_modelA_damping_and_budget，采用逐步更新并新增阻尼；smaSeq：等价，无见证定理，采正周期。
   手册 §3.4 的「等价」要有逐点 Lean 证明，「分离」要有界内穷举得到的最小路径，「未定」是界内也未找到分离路径。对撞用「未定」表示已有分离但取舍未裁；未见 31 条双稿等价证明，也未核实 43 条的最小性。不能把「矩阵齐」写成「手册三分类验收齐」。
5. 按来源追踪成立，按原名零缺失不成立。在固定两端导出 13 文件，去文档串与注释，枚举顶层公开 def、abbrev、structure、inductive，按命名空间及名称比较声明头和体，不把字段、自动生成投影、构造子重复计数。初稿 148，终稿 158，基线 158。同名 157，其中 152 源码不变（含只改文档的 DivFrame），5 个定义体改写；旧名缺 1，新名增 1，二者有明确替换提交，未交代去向 0。报告的 151 指不含 DivFrame 的其余未改项。此处的「陈述改」含定义体变化，不等于 5 个 Lean 类型签名都改变。
6. 七项归因成立，有一处路径需改。① trendSide：#2296 / PR #2451，525dc7f3eb，以 zZone.hull 代替全覆盖 zone.hull。② DivFrame：#2493 调研、#2500 实施 / PR #2518，69364358c2，本声明改文档，依赖的 Seg/DirectedEndpoints 开始绑定实价。③ leaveAt：同提交，从起笔 dir 改为 priceDir?，平端不算。④ consolWindowPair：同提交，入枢同向与再离窗的反向触核改按实价方向。⑤ DecompExistsSpec：#2451 同提交，删除 InterfaceLaws 前件，零点有合法块尾时要求首层进展。⑥ CanonicalUniqueSpec：#2475、#2486 / PR #2488，e309b4600e，保留 InterfaceLaws，固定 LocalCanonicalDecomp，顶层局部性检查起点 0。⑦ DivReturnsToCenterStmt：#2478、#2484 / PR #2537，e1fa810862，用 DivReturnsToCenterHyp 取代，去掉动力学前件，保留背驰、最近中枢配准与单侧越沿后件，不是等价改名。Seg 定义在 Chan/Defs/Alt/Basic.lean:44，不在报告给的 Alt/Seg.lean。
7. 成立。statement-lock.json 按声明键前缀数为 Chan.Defs.Dynamics 383、Chan.Defs.Limits 10、Chan.Hypotheses 122、Chan.Proxy 0、ChanDyn 0。verification/auditor/Auditor/EnvGates.lean:32 起的规则按来源模块前缀选 Chan.Defs、Chan.Hypotheses、Chan.Audit.Literal、ChanChallenge，不是按所有公开名字一律锁。Proxy、ChanDyn 被构建，不等于有 #2296 的自身语句锁；两处自身陈述改写不靠这份锁阻止。
8. 声明及证明层结论成立，测试调用数不成立。对题列六个类型、五项假设与 DynamicsHypBundle 检查定义头、字段、deriving、实例及使用处，区分定义体的 := 与形参缺省值。未见为这些接口指定默认策略、默认假设或 Inhabited/Default/default 实例。ForceWindow、ReadingKind、EndpointConv 派生的是 DecidableEq。测试文件 :227 确有 (budget : ℚ := 1)；该文件直接调用共 15 次：:231、234、237 三处传 1，:240、258、259、295、311、328 合计十二处传变量 B，未见省略预算。

9. 旧分支数及主干同名数成立，不能概称「另 16 组只有纸面验算」。02d6a4de7d 的 Fm10eSeparation.lean 有 3954 行、240180 字节，37 行起内嵌甲稿 Opus，1366 行起内嵌乙稿 Astra，末段建样本及 18 条 sep_*。在基线 formal_math 源码中没有这 18 个同名定理。其余 16 组没有该文件的双稿定理，不等于没有融合稿内核证据：2063 行的仓外 R2 回归已含 W17、W18a、W23、W24、W26 等。将原分离文件不作修改在基线重编，退出 1，:935 首报 CoarseDirPolicy 不再接受类型参数，:2634 的 Seg.mk、:2642 的 DirectedEndpoints.mk 构造参数数目也不匹配。不能把搬旧文件等同于给主干加回归。

10. 18 条以「能否提取现行路径断言」为分类单位，均属 (ii)，均通过。下表左列是原定理名去掉 sep_ 的后缀；不是说含 Opus/Astra 的整句已变成主干定理。日期较晚的 #2484、#2500 没有使下列主干断言翻转。W9 外部候选、W34/35 甲的单标量表示障碍等子句仍属历史比较。

|旧定理后缀|主干回归陈述及结果|
|:--|:--|
|ema_explicit_seed|W1：价格 10、14，系数 1/2。priorState 0 得 5、19/2；atZero 0 得 0、7。|
|zero_axis_explicit_seed|W2：9 个 101，首值播种的紧带距、DIF 均为 0；priorState 100 的 DIF 等于正数 A=(25/27)^9−(11/13)^9，也等于带距 1 的界。|
|endpoint_diff_reversed|W4：[1,5] 倒窗 1 到 0，端点差与正负变差差均为 0。|
|ma_avg_force_sign|W5：两组的无向、带号读数分别为 (3,−3)、(2,0)。|
|seg_slope_endpoints|W6：外缘 [0,10]，真实端价 2 到 6，历时 4，斜率 1。|
|impulse_down_orientation|W7：10 到 4、4 到 2 的向下单腿，末速与正变差为 (6,6)、(2,2)。|
|impulse_vs_first_breakout|W9a：两窗冲量 (2,8)、(4,9)；W9b：(4,4)、(5,73/8)。主干未定义外部首次突破、均速对照。|
|eval_force_orient_and_zero|W11a：非奇势、下跌 [10,6] 得 some 4；W11b：零起点请求前驱得 none，严格判弱为假。|
|consol_div_disjoint|W13a 入枢为真，W13b 再离为真；现行 ConsolDiv 对各自指名窗均为真，不保留「两稿互斥」为现行结论。|
|trend_div_composite_b|W14：连接段合窗 [3,6] 的力度 8 对离开段 7，TrendDiv 为真。|
|div_confirmed_gap_through|W15：跳穿核，DivConfirmed 真、DivTouchedCore 假。|
|trend_end_non_exhaustive|W16：无背驰离开后反向三类点，reverseThird 分类为真。|
|prefix_observable_open_vs_clopen|W19：有理路径「某时等于 1」满足 PrefixObservable，命中 t 时可取长度 t+1。|
|exhaustion_price_vs_thrust|W25：x(t)=10+5t−t²，回复 −2，零残余推力满足向上零预算。|
|sym_unimodal_even_group|W27：[1,2,2,1] 满足假设，半峰面积的两倍为 6。|
|non_identical_sync_pair|W28b：两人两日同步同向买，NonIdenticalTrading 为假。|
|modelA_damping_and_budget|W29/W32：ρ=1/2 时首推 8/3、3 的第二步位置为 0、1/2；ρ=1、首推 8/3 时为 1/3。独立预算允许后段 1≤1≤5/2。|
|modelB_async_stability|W34/W35：(1,1/2) 全状态渐近稳定；(1,1) 有四步周期轨道，(5/2,1/2) 有反号轨道，两者不稳定；状态分量相消的双组模型也不全状态稳定。不是对连续参数域的刻画。|

11. 16 组都给了数值、构造规则或结构条件，但不都给了可直接输入 Lean 的完整数据。下列是实际通过的断言；(ii) 表示可回归，W12 单独区分原输入与修正输入。

|组|分类与现行断言|
|:--|:--|
|W3|(ii) 周期 (1,3,3)，价 [10,14]：首值播种得 (0,0,0)、(2,1,2)；priorState 0 第一点为 (5,5/2,5)。|
|W8|(ii) 向上单腿速度 5、基速 2，端点差与正变差均为 3。|
|W10|(ii) 前后窗 [0,2]、[5,7] 可同时存时间锚 [2,5] 与价格核 [10,12]，反序不满足 ordered。|
|W12|原样不属 (ii)：纸上两组各自重复同一非点跨度，要求 1≤0 或 3≤2，连当时乙稿都不能构造，不是后续票改判的 (iii)。修正后属 (ii)：同一时间依赖势、fromRest、合法窗 [0,1] 与 [2,3]，平移 1 改变后窗读数，故 ¬ReadingShiftInvariant。|
|W17a/b|(ii) 精确跨度 [4,7] 跳层相等，若层 0 在整历史和截断前缀均未观察到则拒；[0,6] 内含 [4,6]，若顶层非背驰也拒。另有完整帧实例，复核可观察时主链真、严格链假。|
|W18a/b|(ii) a 原文给结构非完整帧：层 1/0、切点 4，无原趋势即假；另实造有原趋势但无次级三卖的负例。b 实造层 1/0、尾 [8,9,8]，大层无反向三卖、次级 departureIndex? 为 some 8，TurnWithoutSameLevelDiv 真。|
|W20|(ii) 补齐守接口律的平局规则、常值提取器与四段序列。尾 3、4 同秩 some 1，未确认；[0,3] 合法且自零进展，现 DecompExistsSpec 真。|
|W21|(ii) 同规则，两个并列胜者不能生成确定的首块，固定 LocalCanonicalDecomp 的 CanonicalUniqueSpec 假；不是靠 InterfaceLaws 假。|
|W22|(ii) B=0、live/pending/complete 真，不存在 n<m≤n，统一终结规格假。|
|W23|(ii) [10,6,8,5,7,10,…] 在 4 成核 [6,7]，买于 0，窗内失败，5 可平价退出。纸上把一条路径的退出写成全路径规格真，量词不足。对本次具体 reader，同前缀后续恒 0 还反驳全局 UnboundedWeakSafetySpec；原路径的无界退出与全局规格不是同一句话。|
|W24|(ii) 增长平台后跳 1、−1、0；对每个自然数 B、任给 reader，层 0 的 LivenessHyp 不成立。|
|W26|(ii) 核 [0,1] 的胡克回复满足线性 κ=1、ε=0，不满足任意正一致下界；核外常数强度 2 满足一致界，不满足上述线性参数。|
|W28a|(ii) 同刻两笔 10、11，取末笔估值 11 满足 EfficientPriceMarket；空成交带开盘 9 则各时价格为 9。|
|W30|(ii) 核 [0,2]，中点回复 1，外侧等距反号，WellSymmetric 真。|
|W31|(ii) 核 [0,1]、恒停 5，任意步数的 FallsFromRest 均假。|
|W33|(ii) 起点 1/2 在核 [0,1] 内，期限 0，BoundedReturn 假。|

上述两表与 L4 见 Regression.lean，SHA256 为 067eb96f655ac89904fa110eb786e9f7a149e8ee84255b72c2cf52bee799b018，严格编译退出 0。有限算例用 decide +kernel 或化简；含全称、存在、渐近稳定的陈述用构造、归纳及有理不等式证明。Internal.lean 导入这份回归，严格编译退出 0。

12. L7、L8 的主干改动成立；L9 须拆开。L7：lakefile.toml:3 列 ChanDyn 为默认目标，precheck.py:30、35 在 decl、proof 角色均准入；这两处可追到 #2347，#2449 是后续 runner 工作。L8：Points.lean:55 起的 firstExit 以 z.core 为阈并指向 #2320 裁定四；旧 FirstExitThreshold 的 hull 构造子已退出该生产路径。L9：#2537 替换经验假设；#2541 的 DynamicsCrossing.lean:40、78、127、144、161 确有五条越沿相关定理，DynamicsCrossingWitnesses.lean:344、388、439、589 有四条公开见证，包括无预算仍越沿和经验假设的反例。裁定 §7.2:288 另给显式截止 a+M，M 由二次不等式确定；这五条公开结论给存在时刻，没有给该上界。故定性充分性已入主干，定量期限不可记为已证。越沿命题、布尔确认与实际落核是三件事。

13. 「未入主干」在所查基线范围内成立。按读入数据、谓词体、使用者及等价结论检查声明、证明、审计、探索、测试，而非只搜候选名字。L10 的波动区间沿背驰确认不是 firstExit 或三类点的阈；未找到对应确认谓词。L13 的 L_break 要按新开价域加权，L_avg 要整窗历时归一，现有单段 segSlope 和冲量读数不是这两项。L15 未找到层深至少 1、成对镜像且实际比较 divJudge 的主干实例；段方向对偶、仓外层 0 镜像与层 1 非镜像不能替代。L14 的三项在 Divergence.lean:230、245、254 是 Prop 定义，不是证明；仓外 R2 有因果和下标无关证明。L12 另核：Well.lean 的互斥文字确在，指同一回复函数、一致正下界与有限作用范围；不把注释算作审计定理。

L14 七条逐一试证如下，基线有可复用的实价端点引理，未找到以下七个完整结论。Lemmas.lean，SHA256 为 4298b73381a7f89aa4d1b3ed1e9df51f6f508f15d5c78ff6b3723e9492fb8aa1，严格编译退出 0。
1. §1.3:92，maAvgForce_eq_abs_signed_of_sameSide：s≤e 且均线差在闭窗同侧，maAvgForce=|maSignedAvgForce|。通过。
2. §1.2(4)、:92，maSignedArea_eq_endpointDiff：两条 EMA 用同一价格，令 c=(1−α)/α、Ψ=c慢·慢线−c快·快线。在 1≤s≤e 下，maSignedArea(s,e)=Ψ(e)−Ψ(s−1)。通过。原文若只保留 1≤s 而允许倒窗，则不成立：s=3、e=0，同一价格从 0 变 2，α快=1、α慢=1/2，左边 0，右边 −3/2，另有内核反例。
3. §3.1、:171，divTouchedCore_imp_crossedCore：同参、同延拓，落核布尔真推出越沿布尔真。通过。
4. §4.4:208，nestedDivChain_of_strict：StrictNestedDivChain 真推出同链 NestedDivChain 真。通过。
5. 同处 nestedDivChain_erase：主链真且保留首项，可删非首项。通过，证明允许尾部任取子序列。
6. §5.4:242，weakSafety_imp_unbounded：同一规则、reader 和买点谓词下，有期限弱安全推出无期限弱安全。通过。
7. §5.3:236，weakSafety_exit_in_third_leg：文字指定「买入后第一个完成的同级中枢」且买价为第一段低点，要求第三段来源跨度内出现不亏卖点。几何结论通过：买入早于第三段，买价等于首段低点，且第三段实价范围确由观测前缀取得，则有 t 在第三段内、buy<t、x(buy)≤x(t)。第三段最高样本满足条件。证明对任一这样配准的枢成立；没有把任意 StageReader 自动视为真实观测，也未证明交易系统能选出该「第一个」枢。估量：六条可按上述接口直接用，第七条的几何引理可用，业务接线仍要给时间顺序和实际价格证明。

14. 「第 4 节已盘全」不成立。票上 9 条评论、裁定正文及对撞正文里，除 L1 至 L16 外，还应分别记录以下事项。行号为原裁定或原对撞行号，不把建议升为阻断条件。
   * 评论 1、对撞 :194 至 198：零轴界针对 DIF；DEA 的卷积核界另算，不应把 DIF 的界抄给 DEA。评论 1 还要求 FM-52 转交模型 A 的有限期限预算、模型 B 的全初值稳定域，及可独立违反的「观测力度到未来资源」桥梁。对撞 :506 至 509 是参数点验收，三个参数点不证明整个稳定域；双组延迟启动与二维态空间启动亦不同。
   * 裁定 :101 至 135、:170：下游要指明盘背取哪一窗；应回归两窗并存、结论相反的例三，以及 U3 改后 W15、W16、W18。仓外 R2 已有例三等回归，本次额外给出 W18b 正例；不要把「主干没带回归」写成「从未回归」。
   * :144、:152 至 166：回拉保证须区分波动沿、核沿和样本落核；「越沿等价于折线插值触核」原登记为纸证，不能用落核蕴含越沿的一向引理替代等价。
   * :236、:267：第三段卖点需要首个同级枢的实际配准；「指定级别有界活性加九段升级封顶推出有界终结」另待 FM-4x，不等同于 L4 对 bound 取常数还是函数的选择。
   * :288 至 319、:464 至 466：§7.2 的显式二次期限与带阻尼推广分列；要谈逃逸边界可另设有限半径变体，要谈落核可另设步长与核宽限制。旧复合回拉反例当时未构造历史成枢、活性等结构前件，不能用本次研究库反例补作其证明。
   * :346 至 381：FM-42 不止要给两个对照起名。须核平移、正仿射与镜像；回归 W9a、W9b 及强弱翻转的 p、q；在明示参数域证明「判弱推出有限步越沿」或给反例；若四参数接口容不下先变更接口。§8.2 的净推力恒等式与强弱刻画原登记为纸证。
   * :407、415、419 至 423：K1 还有把 M15 波动区间阈移作审计对照的建议，不等于 L10 的 M17 背驰确认；本次在主干 Chan/Audit 未找到相应的 M15 对照。K3 还有「创新极值蕴含出核」的前提问题；若「出核」指收束端价，要区分高低点与端点。K5 共用比较窗构造、K6 买卖侧与离开段方向相反的说明是已落实的观察，不应再记为整个适配器未做。
   * :464 至 471：裁定未回查 [061:26] 原图；吻间不变号在引文包里无直接定义；裸价振荡与指定层成段的差异缺具体规则及提取器；相等跨度跨中间层的示意没有具体塔。这些是证据边界，不是四项新裁定。
   * 对撞 :513 起的 18 条是「核心」蓝图，不按 W 编号覆盖每个子算例。例如 W35b 单维跳变失稳不在 sep_modelB_async_stability 的结论里；W29 的首步与排斥势示例也不是 sep_modelA_damping_and_budget 的原命题。不能由合写的 W34/W35 或 W29/W32 推算所有子例均机检。
   * 程序另有手册 §3.4 的分类语义、最小路与分流入 ChanTest 或 Chan/Audit/Separation 并登记的要求，见第 4 项。搜索现有票命中 #2479；名称及关键词未命中不能证明 tracker 从来没有同义票。

15. 时间顺序成立，实际推送顺序未能独立核实。2026-11-28 UTC：评论 4 于 03:18:21；乙提交 03:29:24；甲提交 03:40:29；评论 5 封存于 03:41:10，分别晚 11 分 46 秒、41 秒；对撞提交 03:58:51；评论 6 于 04:00:09。九条评论的 created_at 与 updated_at 各自相同，封存评论 lastEditedAt 为空。两远端现头与封存 SHA 相同。Events 查询所得最早为 12 月 4 日，未覆盖 11 月 28 日，不能由此断言中间未改回或实际首次推送 晚于封存。
   
第 8 节六条逐条对照：① 提交说明「72 条准入表硬证据 + 8 条二级旁证」，JSONL 与评论 3 是 73+8，笔误属提交说明。② 评论 4 说「先登记双方统一输入与盲写简报」，贴的是约束摘要；包模板相对手册改了目录与验收，角色改为 Opus/Astra/Neon。实际私下发出的逐字文本及甲方是否满足 SafeCode 机器要求未能核实。③ 评论 7 的「13 文件 148 个公开声明」与当时提交相符，评论 9 不报总数；终稿 158，是不同提交而非冲突。④ 评论 6 写「18 条内核分离定理蓝图」；评论 8 点名无双稿定理的四组，未声称清单穷尽。完整差集为第 11 项的 16 组。⑤ 「ChanDyn/ 待放行」出处是评论 7；评论 9 说「13 文件统一门禁交叉验证第 1 至 6 步全 GREEN」并记当时的 DivReturnsToCenterStmt。当前已替换，不是历史评论造假。⑥ 评论 6 将 061:26 挂在 B；裁定 :114 读为通则兼容两窗，例中 55 至 60 与从 65 开始的一段按编号为入枢对离开。裁定 :467 明说未回查原图，不能称图上顺序已独立实核。

16. 所列声明存在，行数及「未定」归类不成立。第 7 节表体是 13 行，不是 12 行。逐行核对：
   1. ForceSpec 含四项，ForceRecipe 只有势、读法、端点三项，在 atWindow 时才配窗。
   2. ForceCompareMode 的 strict 与 nonStrict 为小于、小于等于，属调用参数。
   3. impulseIn/Pre/Zero 分别显式取窗内、前腿或 v0；FromRest 的返回值同时有末速与正变差，不指定 FM-42 默认值。
   4. maAvgForce、maSignedAvgForce 的证明形参是 s≤e；MaSameSide 是解释原文及引理的前提，不是算数值时的必填参数。
   5. ConsolDiv 的两种候选先按 spec.window 匹配；Entry、Repeat 分别可调用。
   6. DivConfirmed 的定义取 DivCrossedCore，另有 DivTouchedCore，落核蕴含越沿。
   7. Nested、Strict 两条已裁为并列口径；定位是否另需当下右端点仍未裁。
   8. WeakSafety、UnboundedWeakSafety 共享显式买点谓词，卖点截止条件不同。
   9. BoundedTermination 的 bound 在层深量化之外；U6 裁的是 LivenessHyp，不是已裁跨层同界。
   10. 五假设、DynamicsHypBundle、线性对照存在；一致下界与线性两例互不蕴含，见 W26。
   11. B-17 的 divNow 是参数；充分条件定理不是必要性或机制排他性结论。
   12. EfficientPriceMarket 参数含 value；NonIdenticalTrading 对市场本身判定。两项非 tradePrice 构造前件。
   13. M19b 所列模型、属性、两种回拉、两种稳定性均在；区分结构字段和附加 Prop。回到闭核的通用保证在本地已有否证，不是尚无结果。

遗漏的可配置或并列接口：EmaSeed 的 firstValue、atZero、priorState，EmaParams.ofPeriod/init；MacdParams 的 fastSeed、slowSeed、sigSeed 和 firstValue 构造；ZeroAxisBoundData 的外给 δ/种子界与自动紧界；ForceLeg 的 earlier/later，ForceWindow.anchor 的 none/some(时间跨度,价格核) 与 ofDecomp? 的 center?；势的 PosHomogeneous、MirrorAntiSym 与读数的 ReadingShiftInvariant、PositiveAffineEquiv、ReadingMirrorSymmetric；DivFrame/DivAnalysis 的分解器、divJudge 的配方、比较档及三项义务；SmallDivTriggersBigTurn 与 TurnWithoutSameLevelDiv 的独立条件及 subBreak 的 thirdOnly；DecompExistsSpec、CanonicalUniqueSpec 的 rule、方向策略、提取器和后者的 InterfaceLaws；DynamicsInputs 的层深、方向、阈、期限、预算；稳定性的 domain、平衡点及最近中枢的候选和容差。若表意在说明可供调用方选用的读数，还应列带号、正、负、绝对柱和，正、负、总变差与端点差，及无限路径的 property/readout 参数。TrendEndCase 是结果枚举，不是自由替换判据的开关。「具名、显式」与「仍待裁」应分两栏。

## 不宜照抄的句子与替换

* 「81 对三分类已满足验收」应为「对撞表已覆盖 81 对；与手册同名分类的证据门槛不同」。
* 「该分支永远不可触发」不成立；原报告 L2 的限定「该分支入枢窗」应保留。应写「末枢回查排除入枢窗，再离窗仍可使整个分支返回 internalReversal」。补充 Scope.lean 的 last_scope_is_singleton：任取合法账本，只要外层 sameScope 的末项为 z，从 z.start 重筛即得 [z]，不必另假设第二次筛选成功；严格编译退出 0。
* 「中枢覆盖高点 25」「深度 1 合法下跌分解中的偶数块」应分别写为「扩大的原始价格窗含 25」及「手构合法分解模拟起收笔相反的段」。
* 「不在主干 0」应加「按有无移植或替换去向计」；「上游 Alt/Seg.lean」应改为「Alt/Basic.lean:44」。
* 「16 组仅纸面验算」「18 条涵盖 W1 至 W35」应限定为第 9 至 11 项的文件、定理和子例；W12 原窗非法，W23 的路径性不能升级为全称性。
* 「crossing_of_pullback_exhaustion 已落地」应写成「定性越沿充分性已落地，裁定的显式时界未在五条公开定理中给出」；「仅由推力衰竭加一致正回复」应改成「该组合给一组充分条件」。
* 「三处调用均显式传 1」应为「三处传 1，另十二处传显式预算 B」；「需调用方显式带 MaSameSide」应改为「援引同侧窗解释时带此假设，求值时不需要」。
* 「无封存后改稿」「已满足防泄题实质」「评论 9 仍记 ChanDyn 待放行」应分别改为「现头等于封存头」「程序证据有缺口」「待放行见评论 7」。
* 「六项未决均无票」「其余尚未挂账」应限定为具名搜索及查到的记录；有历史手册、交接清单或 #2479，不等于已有逐项实施票，也不能从搜不到推出没有票。「清单均为仍未定」按第 16 项拆分。

未核实：首次远端推送时刻、封存至今远端引用的全部变动、实际私发简报及两台机器的物理隔离、061:26 原图。未为两稿补 31 条等价证明或 43 个分离项的穷举最小性证明，未证明规范塔生成 L6 的人工输入，未据关键词搜索断言没有任何同义票。L14 第七条的首枢选择与交易配准未证明。复核不作关票裁决。
