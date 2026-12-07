# #2596 第二、三组独审

冻结提交 `a1a3f76d8e81aa976000fbabbbcd142c3aaf92b3`。原样下载两稿，SHA-256 分别为 `01ef261581dbf6b867f1e60018bf4dfe620107f680da1117056b6c5c4724adb5`、`91aaaf80718d126a0284add7d72f5789d079a927e61caf3d39ae652e2ab6cd43`，均吻合。

1. 出处通过。冻结稿 16、27、57、75 行逐字等于博文 108:14，64、76 行逐字等于 108:36。原课第 12 行署名缠中说禅，第 44 行为正文界，两段无行首或行内注。见 quotes.py。
2. 原文字面通过。买侧先三卖失败、先三买完成，卖侧对调。五个留白的读法分别在 24 至 26、71、73 行明示：起点以来首枢、首事件当刻已结束、零深度取类三类、起点两侧皆非一类则无阶段、同一起点结局已定则中间。
4. 严格性通过。冻结稿 36 至 44 行直接调用 Points 的四个读取器。32 至 53 行没有重算几何，没有失败转宽松档；相等不能算严格突破。
8. 基线中 Signal 目录没有 Rhythm.lean。候选作为单个新模块加入；未改主干定义、受锁声明、导入根或构建配置。

环境：基线 cf482eae3b411769f6e7de4813453fdbf59e94ec。Mac 根卷可用 6.3 GiB，Orb /var/tmp 可用 6.9 GiB。按低空间例外，任务 packages 从金源只读绑定，Orb findmnt 实报 ro,relatime。

5. 垃圾值检查：冻结实现先检查合法范围和该侧一类起点；命中前须在 k 有 recent = some z，故必须有 z.start + 3 ≤ k ≤ cut，首枢虽可来自完整账本，不能偷看成已发生的三类点。HandCases.guards 里的具体例均经内核 decide：8 为一买的 buyDone（长度 14）在 7、15 无阶段，卖侧起点无结局；首枢起于 9，11 时尚未确立仍 forming，12 时已确立；fromZero 两侧均未启动。strictTouch 又把完成例最后价格改为核上沿 3：14 处回到相触，phaseAt 为震荡、类三买为假、构造仍在进行。
6. 非空洞通过。复取指定镜像的 Hands.lean，改为导入本冻结对象并将 F/N 两次读数换为本接口，在 Orb 重编 handBoundaries、fixedOrigin、guards、strictTouch。切点 12/13 的买侧由底转失败；13/14 的另一买侧由底转完成、中间。深度一的价格镜像分别从顶转失败和完成。题面称“五个”，两组各三值实际共六个，六个都取到。
7. 模块与可判定性通过。第一条命令 module，仅 public import Chan.Defs.Signal.Points，五个声明均在 @[expose] public section；两个枚举的 DecidableEq 实际 #synth 成功，三个读取器返回 Option 或 Bool。没有禁用构造。新模块加入基线后，Orb Lean 4.36.0 普通 lake build --wfail 退出 0（3800 jobs）。未跑七步闸门。

陈述稿原样类型检查退出 0，只有草稿的 17 个 sorry 警告。互斥的 #check 及其特化均通过：Chan.Proofs.DirectionReadersCoupling.firstPoint_buy_sell_disjoint 是参数化版本，由 Chan.Proofs.DirectionReadersDefs.firstPointWith_main_eq 取 readClose/readOpen 接到现行 firstPoint。

3. 文档串逐句：唯一阻断为第 56 行的「起点 `d.origin` 落在构造过程之内」。第 55 行限定要查询哪一次构造，没有要求所有调用者先给出该侧一类点证明；第 56 行对输入起点的断言漏了此前提。具体反例是持证的 buyDone、恒真力度、side = down、cut = origin = 8，起点是一买而非一卖，结局为 none、inConstruction 为 false；fromZero、买侧、cut = 0 也为 false。两例见 HandCases.guards。buyDone 的价格为 [12,14,12,14,6,8,6,8,1,3,2,4,2,5,4]，深度 0、完成块切点 [0,8]、枢窗 [0,3)、[4,7)、[9,13)。该句的右端点口径和布尔等价本身正确。

**逐句替换清单，只有一处**：将第 56 行整句替为：「`inConstruction d judge side cut = true` 当且仅当 `constructionOutcome? d judge side cut = some .forming`。若 `d.origin` 是该侧第一类买卖点，则起点本身在构造过程中，所引发中枢首次出现第三类买卖点的切点及其后不在其中；若起点不是该侧第一类买卖点，则对所有切点均返回 `false`。」只建议改文档串，不改签名与定义体。

其余逐句：13 至 15 的三种结局对应同侧、反侧首事件；21 至 22 给出观察范围及无值门，24 至 26 是门内的选枢、区间和深度约定。55 是判定对象，58 至 60 确认等价式。62 至 63 是枚举含义与命名，不提供跨构造定位。69 至 74 只读固定起点，两侧皆无值及同时有值返回 none，恰一侧有值映射到三种阶段；第 72 行未重复列另一侧无值，但已由一类点互斥保证。引文逐字核验另见第 1 项。

**封闸：BLOCK**。绑定定义稿 SHA-256 `01ef261581dbf6b867f1e60018bf4dfe620107f680da1117056b6c5c4724adb5`。其余七项通过。

**观察**：固定起点的局部阶段不足以覆盖 108:36 的整段节奏。相同路径、账本、力度和切点 8，只把 origin 从 0 换成 8，结果由 none 变为 bottom；一次结局确定后，同起点返回 middle，不能自动进另一端。新增读数器应按切点重置锚点再读 firstPoint（它要求 cut = origin），明确首次起点以前及新旧构造重叠时的选取，然后另证覆盖范围、唯一性及其与局部读取的一致性；不能靠给现函数添一个全覆盖定理来改变其返回值。

## 陈述反例先行

冻结陈述 SHA-256 `91aaaf80718d126a0284add7d72f5789d079a927e61caf3d39ae652e2ab6cd43`。三类 judge：恒真、恒假、(连接段下标 + 离开段下标 + 深度) 为偶。三者实际激活一类起点的含起点分解数分别为 109、0、72。

价格 0/1/2、1 至 5 段的 100 条严格交替折线，各用九段、同级、无封顶三规则生成规范塔，逐层经 ofTowerStage? 取证并枚举合法起点，得 384 个层账本、1632 个含起点分解；此域一类点为真者 0。另取 79 段塔指定层的 10 个起点，其中 1 个为一买；手工则集中在有效起点 8，从失败、完成、恰触边三个母型，组合价格镜像、深度 0/1/2、有无尾部首枢、尾部再延长 0/1/4 段，共 108 个持证分解，均有一类阳性。按来源、规则、层、锚点计实例，不跨来源按值去重。总共 1750 个含起点分解，109 个阳性（55 一买、54 一卖），18 个失败、18 个完成。每个测试 cut = 0 至 length + 2，涉及两切点的测试枚举所有切点对；有界存在式穷举区间，非 forming 的 o 及阶段 a,b 由等式前提唯一确定。没有导入含 sorry 的陈述稿来判真假。ReviewSweep.lean 定义域与比较，sweep.log 给出分来源原始计数。

对每条原签名独立用 rfl、decide、simp、omega、grind、aesop，不展开定义，不导入本组前序定理；总计 102 次、0 次一步闭合。inConstruction_iff 仅是布尔接口展开，不因裸 simp 没闭合就成为深的结论。

每行“扫描/前提命中”按含起点分解计。一条没有额外前提的充要式或排斥式计全部输入，其中左右同真与同假都核对。“实例”为前提成立的赋值次数，同一分解可贡献多个切点、方向、力度。各行六探针全未一步证完。

| 序 | 名字 | 扫描/前提命中 | 实例 | 反例与判定 | 证明要点 |
|---:|---|---:|---:|---|---|
|1|constructionOutcome?_eq_none_iff|1750/1750|79776|0，可冻|展开首个 if，余下两分支都返回 some。|
|2|constructionOutcome?_origin|1750/109|181|0，可冻|originBounded 保证合法；命中要求 origin ≤ z.start 且 z.start + 3 ≤ origin，不可能。|
|3|constructionOutcome?_settled|1750/36|380|0，可冻|同一分解的首枢和逐 k 事件不变；较长扫描以前一次为前缀，首命中不丢失。上界须保留。|
|4|inConstruction_iff|1750/1750|79776|0，可冻|展开布尔相等，转为命题相等；是接口释义，不是前提空洞。|
|5|inConstruction_of_le|1750/109|6021|0，可冻|后点 forming 表明此前无命中；较短前缀亦无命中。h 保证后点未越界，hoc 保证前点不早于起点。|
|6|completed_imp_third|1750/18|80|0，可冻|取 findSome? 的命中偏移，k = origin + offset。完成分支同侧为真，深度门给出 thirdOn。|
|7|failed_imp_third|1750/18|80|0，可冻|同一命中，失败分支取 side.flip，方向未写反。|
|8|constructionOutcome?_sides_exclusive|1750/1750|39888|0，可冻|若都有值，则起点既一买又一卖；用已核主干互斥排除。|
|9|rhythmAt?_eq_bottom_iff|1750/1750|39888|0，可冻|买侧 forming 自动排除卖侧有值，再对读数分支。|
|10|rhythmAt?_eq_top_iff|1750/1750|39888|0，可冻|卖侧 forming 自动排除买侧有值。|
|11|rhythmAt?_eq_middle_iff|1750/1750|39888|0，可冻|枚举唯一有值侧；失败或完成恰对应 middle，存在式不给假阳性。|
|12|rhythmAt?_eq_none_iff|1750/1750|39888|0，可冻|最后的通配分支还覆盖两侧都有值，但互斥排除了这一路。|
|13|rhythmAt?_origin_bottom_iff|1750/1750|5250|0，可冻|一买起点必 forming；反向从买侧有值读回一类门。|
|14|rhythmAt?_origin_top_iff|1750/1750|5250|0，可冻|同理，一卖起点必 forming，反向由卖侧有值读回。|
|15|rhythmAt?_isSome_of_le|1750/109|7281|0，可冻|有效切点有阶段等价于起点有唯一一类点；后点仍在有效范围。|
|16|rhythm_step|1750/108|1320|0，可冻|同一起点不能换侧；forming 可延续或转 middle，已结束则保持。hb 已蕴含 c + 1 ≤ length。|
|17|rhythm_middle_absorbing|1750/36|380|0，可冻|middle 提供非 forming 结局，第 3 条保证它持续到上界内的后点。|

统计：实际五条边底到底 580、底到中间 30、顶到顶 580、顶到中间 30、中间到中间 100。所有输入上的越界结果无值，所以第 16 条不需另加末端上界；第 3、15、17 条没有后点有值的前提，其显式上界不能删。例如 buyDone 在 14 完成且处于 middle，15 越界而无阶段。第 5 条从后点在构造中已经能推出它未越界。首次一类点只在 79 段塔与手工族出现；纯小域的零反例不是状态机阳性证据。

**陈述判定：17/17 可冻结；没有须改的签名。** 六探针是独立失败，并非给每题串用六步；它们的失败不是对命题为假的证据。两个辅助定义中，rhythmStep 表正好含上述五条边；thirdOn 的两个析取支自带互斥深度门，选用原始读取器，与冻结定义的按深度分派兼容。

建议另列，不阻断：
* `rhythmAt?_priceDual`：将价格、分解及力度判定一起对偶，底顶互换，中间与无值不变。
* `constructionOutcome?_first_hit_iff`：结局已定当且仅当引发枢有首个有效事件，方向分别决定完成或失败。
* `rhythm_step_exists_of_lt`：当刻有阶段且切点严格早于段表末端时，下一切点存在唯一合法后继阶段。
* `rhythmTimeline_agrees_with_anchor`：未来全段读取器在它选定的单次构造窗口内，与该起点的局部读数一致。

复核用源文件为 formal_math/Hands.lean、formal_math/Check.lean、formal_math/ReviewSweep.lean 和各个 Probe 文件，后者的错误是单步探针的预期结果。build.log、check.log、sweep.log、probe_*.log 记录实际输出。
