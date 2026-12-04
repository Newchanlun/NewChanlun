import os, re, glob, json

ROOT = "/Users/silencehan/Projects/NewChanlun"
FM = "/Volumes/AgentStorage/fm/tmp"
OUT = f"{FM}/fm-pre-block-extreme/REPORT.md"

def read_lines(path):
    with open(path, "r", encoding="utf-8") as fh:
        return [l.rstrip("\r\n") for l in fh.readlines()]

# Load all blog files
blog_map = {}
blog_files = sorted(glob.glob(f"{ROOT}/docs/chanlun/text/blog/*.md"))
no_marker_files = []
for f in blog_files:
    bn = os.path.basename(f)
    if bn == "INDEX.md":
        continue
    code = bn.split("-")[0]
    lines = read_lines(f)
    marker = next((i for i, l in enumerate(lines, 1) if "↑正文" in l or "正文↑" in l), None)
    if marker is None:
        no_marker_files.append(bn)
    blog_map[code] = (bn, marker, lines)

def get_blog_line(cite):
    code, ln = cite.split(":")
    ln = int(ln)
    bn, marker, lines = blog_map[code]
    sec = "正文（无界标全篇）" if marker is None else ("正文" if ln < marker else ("界标" if ln == marker else "答疑/解盘"))
    return bn, marker, sec, lines[ln - 1]

def extract_lean_block(path, start_line, end_line):
    lines = read_lines(path)
    return "\n".join(lines[start_line-1:end_line])

def extract_lean_decl_sig_and_doc(path, decl_line, doc_start=None, sig_end=None):
    lines = read_lines(path)
    if doc_start is None:
        # walk backwards to find /-- ... -/
        i = decl_line - 2
        if i >= 0 and lines[i].strip().endswith("-/"):
            while i >= 0 and not lines[i].lstrip().startswith("/--"):
                i -= 1
            doc_start = i + 1 if i >= 0 else decl_line
        else:
            doc_start = decl_line
    if sig_end is None:
        # find where signature ends (:= or where or deriving)
        i = decl_line - 1
        while i < len(lines):
            s = lines[i]
            if ":=" in s or s.rstrip().endswith("where"):
                sig_end = i + 1
                break
            i += 1
        if sig_end is None:
            sig_end = decl_line
    doc_lines = lines[doc_start-1:decl_line-1] if doc_start < decl_line else []
    sig_lines = lines[decl_line-1:sig_end]
    return doc_start, sig_end, "\n".join(doc_lines), "\n".join(sig_lines)

# Helper to clean pipe for markdown table
def md_esc(s):
    return s.replace("|", "\\|")

# ==============================================================================
# Build Section 1
# ==============================================================================
s1_body_author = [
    ("030:28", "触发条件（突发事件例外）", None),
    ("041:22", "边界对照（小级别顺大级别延续，非逆转）", None),
    ("043:24", "演化机制（小级别背驰逐步积累/级别扩张导致大级别转折）", None),
    ("043:26", "分类前提（背驰级别不可能大于当下走势级别）", None),
    ("043:32", "分类标题（「背驰级别小于于当下的走势级别」）", None),
    ("043:34", "定义语境与演化必要路径（无本级背驰时，须先形成比小级别更大的中枢再反向突破回跌）", None),
    ("043:38", "非充分性（形成更大中枢后不必然回跌，可继续向上延伸）；⚠️行末含编者注 `(娇：上下中枢的区别）.`", None),
    ("043:40", "高发场景与实盘例子（趋势冲顶或赶底；工行、北辰实业、水井坊）", None),
    ("043:42", "分解引语（引出 043:44 走势类型分解原则）", None),
    ("043:44", "走势类型分解原则（小转大分解所依原则）", None),
    ("043:48", "结果与分解归类（延伸 vs 中枢重合升级 vs 同级别分解以小级别背驰点为界）；⚠️行内含编者注 `(注：纯中枢分解）` 与 `（注：同级别分解）`", None),
    ("044:14", "定义语境（同义表述「小级别转折引发大级别转折」）", None),
    ("044:16", "例子设定（30 分钟 a+A+b+B+c 中 c 出现 1 分钟背驰拉回 B）", None),
    ("044:20", "必要条件论证（仅在最后次级别中枢正常震荡不可能转大）", None),
    ("044:22", "定理名称（「缠中说禅小背驰-大转折定理」）", None),
    ("044:24", "必要条件（顶背驰版：最后次级别中枢出现第三类卖点）", None),
    ("044:26", "必要条件（底背驰版：最后次级别中枢出现第三类买点；原文确有「提」字）", None),
    ("044:30", "否定充分条件（只有必要条件，没有充分条件；三卖后不必然回 B）", None),
    ("044:32", "强度比较（弱于背驰级别等于走势级别）", None),
    ("044:38", "操作应对边界（全仓：破前大级别中枢三买之次级别回试高点后回抽先离开）", None),
    ("044:44", "操作应对边界（大筹码：最后次级别中枢三卖先减一部分）", None),
    ("044:48", "否定预测/操作纪律（不假定任何小级别顶背驰必然导致大级别转折）", None),
    ("047:26", "触发场景与实盘例子（大幅下跌后分笔背驰引发小级别转大级别回拉）", None),
    ("049:54", "结果与结构视角（不背驰时，小级别转大级别同样可视为形成可能与前枢重合的新中枢）", None),
    ("053:28", "买卖点结果（无该级别第一类买卖点，第二类买卖点成为最佳买卖点）", None),
    ("056:50", "买卖点定位（第二类卖点在小级别转大级别与突发事件中优越于第一类卖点）", None),
    ("056:64", "实盘例子与回拉幅度结果（B 段最后向下无本级背驰、由小转大转折，故 C 段高点不一定回到最后反弹起始位置）", None),
    ("056:66", "区间套推论/例子（大盘整背驰段内部可无该级别背驰，完全可由小级别转大级别构成）", None),
    ("060:44", "实盘例子（线段以下级别 45-46 为小级别转大级别，其后形成小中枢）", None),
    ("064:28", "力度化解机制与实盘例子（强力度靠小级别转大级别以时间换空间或更大力度对比背驰化解）", None),
    ("064:34", "局部类似表述（微型类中枢类三卖后「转大级别类中枢」）", None),
    ("072:72", "层级边界（引入特征序列后，线段层不再需要类似小级别转大级别的情况）", None),
    ("077:80", "层级边界（线段划分区分第二种情况即不希望在线段层次出现小级别转大级别）", None),
]

s1_body_notes = [
    ("039:34", "正文区行首编者注（非作者原文）"),
    ("043:14", "正文区行首编者注（非作者原文）"),
    ("044:28", "正文区行首编者注（非作者原文）"),
    ("044:40", "正文区行首娇加注（非作者原文，引述 043:44）"),
    ("044:42", "正文区行首娇注（非作者原文）"),
    ("044:46", "正文区行首娇注（非作者原文）"),
    ("044:52", "正文区行首娇注（非作者原文）"),
    ("044:54", "正文区多行娇注块起始（044:54-60 全段为娇注，非作者原文）"),
    ("044:56", "正文区多行娇注块内（承接 044:54，非作者原文）"),
    ("044:58", "正文区多行娇注块内（承接 044:54，非作者原文）"),
    ("044:60", "正文区多行娇注块结束（承接 044:54，非作者原文）"),
    ("069:38", "正文区行首娇注（非作者原文）"),
    ("098:18", "正文区行内编者注（本行主干为作者正文，括号内 `（注：这个背驰非区间套，1分级别小转大）` 为编者注）"),
]

s1_qa_author = [
    ("028:1078", "高发场景与实盘例子（急促走势里小级别背驰反转幅度特别大：工行、北辰、酒类股）"),
    ("029:256", "触发前提对照（1 分钟背驰发挥大威力因在大级别背驰段里；同见 029:92 合行长文）"),
    ("031:203", "触发条件例外（标准趋势逐级进入，除非突发事件使小级别突然破裂）"),
    ("031:276", "触发前提对照（小级别背驰是否产生大调整需先看大级别是否进入背驰段）"),
    ("031:309", "触发前提对照（同上）"),
    ("041:239", "同级别分解例外（除非出现小级别转大级别的 a+B` 情况，跌破和盘整背驰是一回事；042:84 为读者复述）"),
    ("042:376", "结果说明（破位可由小级别背驰引发 a`+B 导致；⚠️行末含行内娇注）"),
    ("043:194", "同义表述「小级别变大级别」与操作边界（不出现盘背时，不破前高为新中枢持有，破了须走）"),
    ("043:321", "同义表述「小级别变大级别」提示"),
    ("047:179", "同义表述「小级别变大级别」答疑点拨"),
    ("048:80", "二分支结果（本级不背驰时：一、形成新中枢；二、小级别转大级别；⚠️中间含行内娇注）"),
    ("048:84", "演化条件与结果（5 分钟背驰修正的第一中枢级别大于 5 分钟即至少成 30 分钟盘整，故需第二类卖点）"),
    ("048:164", "概念原则（背驰级别与趋势级别不一定一样，否则无小级别转大级别）"),
    ("050:152", "转大后操作归类（回复 050:146 读者问小转大：「转大以后，就按中枢震荡来操作」）"),
    ("052:222", "观察层级要求（5 分钟走势完成不一定有 5 分钟背驰，小级别转大级别需看 1 分钟图）"),
    ("054:132", "非唯一性说明（转折不必一定是盘整背驰，可以是小级别转大级别；054:134 为加粗重复）"),
    ("066:198", "形态特征与非充分性（小转大一般有小平台，但小转大的平台仍可往下突破）"),
    ("103:180", "实盘例子（580989 在 0.7 上下小级别背驰后回到次级别中枢形成大级别中枢）"),
    ("105:452", "第二种语境定义/例子（下跌第二中枢不破位，直接出现第三类买点即「直接小级别转大级别的情况」）"),
    ("106:186", "旁证对照（未用「小转大」三字，但同指 105:452 结构：第二中枢直接三买扩展成更大级别反弹，即 a+A+b+B+c 中 c 不出现）"),
]

s1_qa_notes = [
    ("029:408", "答疑区行内娇注（行主干为作者回复，括号内 `(娇注，前面句有误。各级别小转大的存在，使各种走势都成为可能。）` 为娇注）"),
    ("043:198", "答疑区编者注（非作者原文，承接 043:196 `(注：...`）"),
    ("044:211", "答疑区编者注（非作者原文）"),
    ("053:38", "答疑区非作者整理附注（位于 053:36 界标后，无作者时间戳，紧接 2009 年转载思考贴；053:38-42 整段为编者/网友附注）"),
    ("053:40", "同上（053:38-42 附注段落）"),
    ("053:42", "同上（053:38-42 附注段落）"),
]

# ==============================================================================
# Build Section 2
# ==============================================================================
s2_body_author = [
    ("053:18", "核心论述：上级将次级别走势看成无内部结构的线段（高低点即次级别走势高低点）；站在次次级别（1 分钟）看，每段 5 分钟高低点不绝对在开始或结束位置；按 1 分钟结合律重组总能让高低点在开始/结束位置，但再下探到分笔又不行"),
    ("053:20", "视角原则：使用某级别显微镜时即先把次级别当成线段，次级别内部不在该级别观察中"),
    ("054:22", "承接 053:18：以某级别分析时先假设次级别为无内部结构的线段"),
    ("054:54", "高一级中枢构成口径：把 1 分钟走势当成线段，「高低点就是这线段的端点」"),
    ("056:54", "同口径例示：1 分钟以下级别在 1 分钟图上被看成没有内部结构的线段"),
    ("057:26", "同口径说明：最小分析级别以下都看成线段"),
    ("057:28", "同口径例示：缺口与复杂结构在最小分析级别显微镜下都看成没有内部结构的线段"),
    ("070:48", "核心论述：明确声明「没有人规定分段的结束位置一定是最高、最低的」，因须至少三笔；同时称在 1 分钟级别看 37-38 结束在最高位置，因线段存在是为了图形规范化，如同高一级中枢取整个次级别走势类型的波动区域"),
    ("078:20", "线段端点约束：同一线段两端一顶一底，顶肯定要高于底（方向一致性，未要求两端必为段内最高/最低）"),
    ("078:42", "具体成因：向下线段出现向上笔破坏未成线段破坏、后又破底延续时，若该向上笔突破原高点，则「线段的开始点并不是最高点」"),
    ("078:58", "核心论述（标准化规则）：线段最高或最低点不是端点时，在任何以线段为基础的分析中都可将该线段标准化为最高低点都在端点，只关心实际区间/高低点"),
    ("078:60", "核心论述（标准化后折线宣称，台账 B-9 所审对象）：宣称标准化后所有向上段从最低到最高、向下段从最高到最低，连接成「延续不断、首尾相连的折线」"),
    ("021:66", "早期背景（第 21 课，未定义特征序列线段前）：市场走势由端点为三类买卖点的线段构成"),
    ("036:20", "结合律重组背景：任何走势按结合律都可重新组合使分解清晰（未专门针对端点极值）"),
]

s2_qa_author = [
    ("024:158", "三段回拉结束位置非最低点：「第三类买点的结束位置不一定是整个回拉的最低位置。因为一个三段回来，C段并不一定创新低。」"),
    ("025:322", "读者转引缠师先前解盘「注意，在30分钟看，第三段的结束不在最低位，因为第三段的中枢在下面」（原句未在 blog 其余文件检索到）；缠师回帖确认「其实这一段的30分钟走势，中枢是在下面的。」"),
    ("043:258", "读者问历史同级别分解能否简单按最高最低点判每段起止；缠师答 043:260：「=可以用类似的分析。」"),
    ("052:320", "读者（缠途漫漫，2007-05-21，即 053 课前两天）提问：20 课中枢公式似隐含每段次级别走势起点终点即最高/最低点；一段完成走势类型的起终点一定是最高/最低点吗？同级分解相邻两段连接点是否是共同高低点（052:324）？"),
    ("052:328", "缠师答 052:320/324：「通过结合律，都可以把归到你说的这种标准形式上，也就是连接点都是高、低点。」"),
    ("052:330", "读者追问 9 段 5f 三角形收敛扩张为日线中枢时，每 3 段 30f 走势极值不在连接点；缠师答：「延伸的只看前三段的区间，后面都是震荡。你用5分钟的角度和用30分钟的角度去分解图形，得出不同的中枢结果很正常，但原则是一样的。」"),
    ("064:468", "重要限定（064:470 为加粗重复）：「线段 只针对最低级别，把次级别当线段，只能看成是比喻，严格的说法，线段只存在最低级别之下。」"),
    ("066:68", "对比项（笔的极值必在端点，同见 070:128/148）：「顶和底，当然一定是那一笔的最高最低，如果不是，那里面一定不只一笔。」"),
    ("078:259", "对比项（笔的极值在端点）：读者问一笔中允不允许最高点不是端点；缠师答「==当然。顶上如果还有顶，那第一个顶就不是顶。」（字面答「当然」但后句理由实指顶必须是最高点）"),
    ("081:504", "读者问次级别回跌中次次级别跌破本级中枢、但结束端点未跌破中枢能否算三买；缠师答 081:508：「临走回答一下，严格说不算，但属于一种可操作类型，可以看成是次次级别的一个买点后的第二买点之类的东西。再见。」"),
]

s2_qa_notes = [
    ("067:140", "答疑区非作者整理附录（内文引用 71/78/79 课并自称「看来禅论中的各个结论都是处处相通的」，确系后人整理附注，非缠师原文），其中出现「某线段的段点并不一定是该段的最高最低点」等总结"),
]

# ==============================================================================
# Build Section 4: Lean declarations verbatim extraction
# ==============================================================================
NEW4 = f"{FM}/2296-new4/NEW4"
PARITY = f"{FM}/2296-witness-r1/NEW2/ChanTest/Parity.lean"

# Helper to find decl line by regex in file
def find_decl(relpath, decl_pattern, doc_start=None, sig_end=None):
    full = f"{NEW4}/{relpath}" if not relpath.startswith("/") else relpath
    lines = read_lines(full)
    rx = re.compile(decl_pattern)
    hit = None
    for i, l in enumerate(lines, 1):
        if rx.search(l):
            hit = i
            break
    assert hit is not None, f"Not found: {decl_pattern} in {full}"
    ds, se, doc, sig = extract_lean_decl_sig_and_doc(full, hit, doc_start, sig_end)
    return relpath, ds, hit, se, doc, sig

lean_main_specs = [
    # Divergence.lean
    ("Chan/Defs/Dynamics/Divergence.lean", r"^structure DivFrame\b", None, 59),
    ("Chan/Defs/Dynamics/Divergence.lean", r"^inductive TrendEndCase\b", None, 343),
    ("Chan/Defs/Dynamics/Divergence.lean", r"^def DivGeometry\.confirmedCase\?(?=\s)", None, 354),
    ("Chan/Defs/Dynamics/Divergence.lean", r"^def trendEndClassify\b", None, 388),
    ("Chan/Defs/Dynamics/Divergence.lean", r"^def NestedDivChain\b", None, 434),
    ("Chan/Defs/Dynamics/Divergence.lean", r"^def StrictNestedDivChain\b", None, 442),
    ("Chan/Defs/Dynamics/Divergence.lean", r"^def DivGeometry\.oldTrend\?(?=\s)", None, 457),
    ("Chan/Defs/Dynamics/Divergence.lean", r"^def DivGeometry\.subBreak\b", None, 470),
    ("Chan/Defs/Dynamics/Divergence.lean", r"^def SmallDivTriggersBigTurn\b", None, 488),
    ("Chan/Defs/Dynamics/Divergence.lean", r"^def TurnWithoutSameLevelDiv\b", None, 504),
    # Center.lean
    ("Chan/Defs/Center/Center.lean", r"^abbrev thirdBuyEvent\b", None, 112),
    ("Chan/Defs/Center/Center.lean", r"^abbrev thirdSellEvent\b", None, 119),
    ("Chan/Defs/Center/Center.lean", r"^def thirdShapeAt\b", None, 122),
    ("Chan/Defs/Center/Center.lean", r"^def firstShapeIndex\?(?=\s)", None, 134),
    ("Chan/Defs/Center/Center.lean", r"^def thirdAt\b", None, 138),
    ("Chan/Defs/Center/Center.lean", r"^def departureIndex\?(?=\s)", None, 155),
    ("Chan/Defs/Center/Center.lean", r"^def destroyed\b", None, 163),
    # Level/Rule.lean, Tower.lean, CarryNine.lean, TrendType.lean
    ("Chan/Defs/Level/Rule.lean", r"^inductive CoarseDirPolicy\b", None, 28),
    ("Chan/Defs/Level/Rule.lean", r"^def CoarseDirPolicy\.dirOf\b", None, 31),
    ("Chan/Defs/Level/Rule.lean", r"^structure BlockRule\b", None, 40),
    ("Chan/Defs/Level/Rule.lean", r"^def BlockRule\.coarsen\b", None, 47),
    ("Chan/Defs/Level/Rule.lean", r"^def InterfaceLaws\b", None, 107),
    ("Chan/Defs/Level/Tower.lean", r"^def Stage\.ascend\b", None, 24),
    ("Chan/Defs/Level/Tower.lean", r"^structure LevelTower\b", None, 46),
    ("Chan/Defs/Level/Tower.lean", r"^def closingDirBefore\?(?=\s)", None, 66),
    ("Chan/Defs/Level/Tower.lean", r"^def LevelTower\.closingDir\?(?=\s)", None, 74),
    ("Chan/Defs/Level/CarryNine.lean", r"^def nineAt\b", None, 56),
    ("Chan/Defs/Level/CarryNine.lean", r"^def firstBreakOrExpand\?(?=\s)", None, 86),
    ("Chan/Defs/Level/CarryNine.lean", r"^def earlyTimingPullback\b", None, 115),
    ("Chan/Defs/Level/CarryNine.lean", r"^def carryNineRule\b", None, 181),
    ("Chan/Defs/Level/TrendType.lean", r"^structure Finished\b", None, 38),
    ("Chan/Defs/Level/TrendType.lean", r"^def classifyTrend\b", None, 46),
    ("Chan/Defs/Level/TrendType.lean", r"^def TrendFormingProspect\b", None, 59),
    # Alt & Order & Base/Segment
    ("Chan/Defs/Order/Bar.lean", r"^structure Bar\b", None, 16),
    ("Chan/Defs/Order/IntervalAlg.lean", r"^def hullInterval\b", None, 27),
    ("Chan/Defs/Alt/Basic.lean", r"^structure Seg\b", None, 43),
    ("Chan/Defs/Alt/Basic.lean", r"^structure AltSeq\b", None, 59),
    ("Chan/Defs/Alt/Zigzag.lean", r"^def Seg\.zigStart\b", None, 14),
    ("Chan/Defs/Alt/Zigzag.lean", r"^def Seg\.zigEnd\b", None, 19),
    ("Chan/Defs/Alt/Zigzag.lean", r"^abbrev Zigzag\b", None, 25),
    ("Chan/Defs/Base/Segment.lean", r"^structure Segment\b", None, 178),
    ("Chan/Defs/Base/Segment.lean", r"^def Segment\.toSeg\b", None, 191),
    ("Chan/Defs/Base/Segment.lean", r"^def standardizeSegment\b", None, 198),
    ("Chan/Defs/Base/Segment.lean", r"^def isExtremeVertex\b", None, 215),
    ("Chan/Defs/Base/Segment.lean", r"^def parseSegments\b", None, 280),
    # Signal/Phase.lean & Points.lean
    ("Chan/Defs/Signal/Phase.lean", r"^structure DirectedEndpoints\b", None, 26),
    ("Chan/Defs/Signal/Phase.lean", r"^structure StageLedger\b", None, 51),
    ("Chan/Defs/Signal/Phase.lean", r"^structure Decomposition\b", None, 62),
    ("Chan/Defs/Signal/Phase.lean", r"^def Decomposition\.prices\?(?=\s)", None, 113),
    ("Chan/Defs/Signal/Points.lean", r"^def firstPoint\b", None, 64),
    ("Chan/Defs/Signal/Points.lean", r"^def thirdGeometry\b", None, 106),
    ("Chan/Defs/Signal/Points.lean", r"^def thirdPoint\b", None, 160),
    # Hypotheses/Dynamics.lean (all declarations)
    ("Chan/Hypotheses/Dynamics.lean", r"^def LivenessHyp\b", None, 17),
    ("Chan/Hypotheses/Dynamics.lean", r"^def InertiaHyp\b", None, 26),
    ("Chan/Hypotheses/Dynamics.lean", r"^def ExhaustionHyp\b", None, 32),
    ("Chan/Hypotheses/Dynamics.lean", r"^def PullbackHyp\b", None, 40),
    ("Chan/Hypotheses/Dynamics.lean", r"^def LinearPullbackHyp\b", None, 47),
    ("Chan/Hypotheses/Dynamics.lean", r"^abbrev SymUnimodalBarGroupHyp\b", None, 55),
    ("Chan/Hypotheses/Dynamics.lean", r"^def halfPeakArea\b", None, 62),
    ("Chan/Hypotheses/Dynamics.lean", r"^structure DynamicsInputs\b", None, 80),
    ("Chan/Hypotheses/Dynamics.lean", r"^def DynamicsInputs\.residual\b", None, 84),
    ("Chan/Hypotheses/Dynamics.lean", r"^structure DynamicsHypBundle\b", None, 96),
    ("Chan/Hypotheses/Dynamics.lean", r"^def DivReturnsToCenterStmt\b", None, 114),
    ("Chan/Hypotheses/Dynamics.lean", r"^structure MarketParticipant\b", None, 120),
    ("Chan/Hypotheses/Dynamics.lean", r"^structure OrderEvent\b", None, 129),
    ("Chan/Hypotheses/Dynamics.lean", r"^structure TaggedMarket\b", None, 138),
    ("Chan/Hypotheses/Dynamics.lean", r"^def tradePrice\b", None, 142),
    ("Chan/Hypotheses/Dynamics.lean", r"^def EfficientPriceMarket\b", None, 150),
    ("Chan/Hypotheses/Dynamics.lean", r"^def NonIdenticalTrading\b", None, 156),
]

lean_literal_b9_specs = [
    ("Chan/Audit/Literal/OrderAndCenter.lean", r"^structure DirectedSeg\b", None, 70),
    ("Chan/Audit/Literal/OrderAndCenter.lean", r"^def directedSegValid\b", None, 85),
    ("Chan/Audit/Literal/OrderAndCenter.lean", r"^structure PenStroke\b", None, 114),
    ("Chan/Audit/Literal/OrderAndCenter.lean", r"^def b9_strokesChainValidBool\b", None, 150),
    ("Chan/Audit/Literal/OrderAndCenter.lean", r"^def b9_firstThreeOverlapBool\b", None, 161),
    ("Chan/Audit/Literal/OrderAndCenter.lean", r"^def b9_strokesBoundsLoop\b", None, 169),
    ("Chan/Audit/Literal/OrderAndCenter.lean", r"^def b9_segFromStrokes\b", None, 180),
    ("Chan/Audit/Literal/OrderAndCenter.lean", r"^def segTakeThroughNewExtreme\b", None, 273),
    ("Chan/Audit/Literal/OrderAndCenter.lean", r"^def segExtractOddPosElems\b", None, 286),
    ("Chan/Audit/Literal/OrderAndCenter.lean", r"^def segPairConfirmsDestructionBool\b", None, 304),
    ("Chan/Audit/Literal/OrderAndCenter.lean", r"^def segHasNoInternalDestructionBool\b", None, 362),
    ("Chan/Audit/Literal/OrderAndCenter.lean", r"^def b9_validStrokeSegBool\b", None, 381),
    ("Chan/Audit/Literal/OrderAndCenter.lean", r"^def b9_adjacentDestroyedSegPairBool\b", None, 800),
    ("Chan/Audit/Literal/OrderAndCenter.lean", r"^def b9_adjacentDestroyedSegPair\b", None, 821),
    ("Chan/Audit/Literal/OrderAndCenter.lean", r"^def b9_adjacentValidConnectedSegs\b", None, 836),
    ("Chan/Audit/Literal/OrderAndCenter.lean", r"^def b9_standardizeSegLiteral\b", None, 852),
    ("Chan/Audit/Literal/OrderAndCenter.lean", r"^def b9_standardizedStrokeSegsAlwaysConnectedLiteral\b", None, 863),
    ("Chan/Audit/Literal/OrderAndCenter.lean", r"^def b9_standardizedAlwaysConnectedLiteral\b", None, 870),
]

lean_literal_b20_ref = [
    ("Chan/Audit/Literal/DynamicsAndAudit.lean", r"^structure NestLevelRecord\b", None, 60),
    ("Chan/Audit/Literal/DynamicsAndAudit.lean", r"^def b20_validMultiLevelNestChain\b", None, 99),
    ("Chan/Audit/Literal/DynamicsAndAudit.lean", r"^def b20_everyValidNestChainHasAllSameLevelDivProposal\b", None, 128),
]

parity_blocks = [
    ("CutRow", 13, 19),
    ("CutRow.items / CutRow.first / CutRow.last（辅助定义）", 23, 32),
    ("OddNonfinal", 34, 35),
    ("HullAtEnds", 37, 39),
    ("AllOdd（O4Witness 所引辅助定义）", 41, 42),
    ("O1", 112, 113),
    ("counterXs / counterCut / counterRow（O4Witness 所引见证对象）", 161, 185),
    ("O4Witness", 194, 195),
    ("O5", 248, 250),
]

# Section 5 verbatim extracts
yaml_path = f"{FM}/w2-toy-audit/src/L/formal_math/formalization.yaml"
sem_path = f"{FM}/2296-semantic-review-s7/s7/w2-2296-semantic.md"

yaml_b9 = extract_lean_block(yaml_path, 615, 702)
yaml_b21 = extract_lean_block(yaml_path, 1300, 1327)
sem_item4 = extract_lean_block(sem_path, 153, 215)

# ==============================================================================
# Assemble REPORT.md
# ==============================================================================
buf = []
w = buf.append

w("# #2296 第六节第 6 项前置清点报告：块极值不在两端的情形与小转大（台账 B-21 / B-9）")
w("")
w("- **任务性质**：前置取证与整理（只取证与整理，不裁定，不提出修订落点）。")
w("- **硬依据标尺**：博文正本 `docs/chanlun/text/blog/`（共 109 篇课文件：`000-序篇.md` 至 `108-第108课.md`，另含 `INDEX.md`）；每条引文标明 `课号:行号`、正文（`↑正文` 标记行之前）或答疑/解盘（`↑正文` 标记行之后，二级旁证），编纂者注/娇注/行内注单独标出。`docs/chanlun/text/chan99/` 与 `.chanlun/definitions/` 只作旁证。")
w("- **检索覆盖说明**：全部 109 篇课文件均已完成多轮全量检索，**无遗漏课文件**；所有引文行号均由脚本直接对照磁盘正本文件逐字核对（详见附录）。注：9 篇文件不含 `---------↑正文---------` 界标行（`000-序篇.md`、`001-第1课.md`～`006-第6课.md`、`046-第46课.md`、`085-第85课.md`），均为纯正文无答疑篇目，未命中本文核心条目。")
w("")

# --- SECTION 1 ---
w("## 1. 原文清点（小转大）")
w("")
w("全量检索 `docs/chanlun/text/blog/` 中「小转大」「小级别转大级别」「小级别变大级别」「小级别背驰引发大级别」「背驰级别小于」「小背驰-大转折」及同义表述的全部出现处。另注：`031:22`（正文）「如何把一个小级别的持有逐步转化为大级别的持有」谈仓位持有级别升级，非走势转折意义上的小转大，故不计入。")
w("")
w("### 1.1 正文区（`↑正文` 之前）——作者原文")
w("")
w("| # | 课号:行号 | 区域 | 把小转大说成什么 | 逐字原文 |")
w("|---:|---|---|---|---|")
for idx, (cite, role, _) in enumerate(s1_body_author, 1):
    bn, mk, sec, txt = get_blog_line(cite)
    w(f"| {idx} | `{cite}` | {sec}（界标 `:{mk}`） | {md_esc(role)} | {md_esc(txt)} |")
w("")
w("### 1.2 正文区内的编纂者注 / 娇注（非作者原文，单独标出）")
w("")
w("| # | 课号:行号 | 归属说明 | 逐字文本 |")
w("|---:|---|---|---|")
for idx, (cite, note_desc) in enumerate(s1_body_notes, 1):
    bn, mk, sec, txt = get_blog_line(cite)
    w(f"| {idx} | `{cite}` | {md_esc(note_desc)}（界标 `:{mk}`） | {md_esc(txt)} |")
w("")
w("### 1.3 答疑与解盘区（`↑正文` 之后，二级旁证）——作者原文")
w("")
w("| # | 课号:行号 | 区域 | 把小转大说成什么 | 逐字原文 |")
w("|---:|---|---|---|---|")
for idx, (cite, role) in enumerate(s1_qa_author, 1):
    bn, mk, sec, txt = get_blog_line(cite)
    w(f"| {idx} | `{cite}` | {sec}（界标 `:{mk}`） | {md_esc(role)} | {md_esc(txt)} |")
w("")
w("### 1.4 答疑区内的编纂者注 / 非作者整理附注（非作者原文，单独标出）")
w("")
w("| # | 课号:行号 | 归属说明 | 逐字文本 |")
w("|---:|---|---|---|")
for idx, (cite, note_desc) in enumerate(s1_qa_notes, 1):
    bn, mk, sec, txt = get_blog_line(cite)
    w(f"| {idx} | `{cite}` | {md_esc(note_desc)}（界标 `:{mk}`） | {md_esc(txt)} |")
w("")
w("*（另：读者提问/复述中提及小转大的行号有 `042:84`、`043:216`、`044:205`、`050:146`、`054:166`、`066:100`；图片标题含课名的有 `044:62`、`044:76`；`044:1`、`044:8` 为第 44 课标题「小级别背驰引发大级别转折」；`029:92` 为 029:256 的合行源文；`054:134` 为 `054:132` 加粗重复。）*")
w("")

# --- SECTION 2 ---
w("## 2. 原文清点（极值不在端点 / 标准化 / 结合律重组）")
w("")
w("全量检索 `docs/chanlun/text/blog/` 中关于线段或走势类型的最高、最低点不在起点或终点，以及「标准化为最高低点都在端点」「规范化」「结合律重新组合使高低点在开始或结束位置」等全部论述。")
w("")
w("### 2.1 正文区（`↑正文` 之前）——作者原文")
w("")
w("| # | 课号:行号 | 区域 | 论述要点与性质 | 逐字原文 |")
w("|---:|---|---|---|---|")
for idx, (cite, role) in enumerate(s2_body_author, 1):
    bn, mk, sec, txt = get_blog_line(cite)
    w(f"| {idx} | `{cite}` | {sec}（界标 `:{mk}`） | {md_esc(role)} | {md_esc(txt)} |")
w("")
w("### 2.2 答疑区（`↑正文` 之后，二级旁证）——作者原文与相关问答")
w("")
w("| # | 课号:行号 | 区域 | 论述要点与性质 | 逐字原文 |")
w("|---:|---|---|---|---|")
for idx, (cite, role) in enumerate(s2_qa_author, 1):
    bn, mk, sec, txt = get_blog_line(cite)
    w(f"| {idx} | `{cite}` | {sec}（界标 `:{mk}`） | {md_esc(role)} | {md_esc(txt)} |")
w("")
w("### 2.3 答疑区内的非作者整理文本（非作者原文，单独标出）")
w("")
w("| # | 课号:行号 | 归属说明 | 逐字文本 |")
w("|---:|---|---|---|")
for idx, (cite, note_desc) in enumerate(s2_qa_notes, 1):
    bn, mk, sec, txt = get_blog_line(cite)
    w(f"| {idx} | `{cite}` | {md_esc(note_desc)}（界标 `:{mk}`） | {md_esc(txt)} |")
w("")
w("*（另：`054:213`/`054:215` 谈「最低幅度」、`019:18` 谈波浪理论「把复杂的走势给标准化成某种固定的模式」、`078:266` 读者问买卖点在线段端点与滞后性、缠师答「请先去研究一下区间套定理」，均不直接讨论段内极值不在端点问题。）*")
w("")

# --- SECTION 3 ---
w("## 3. 原文里两者是否被放在一起说过")
w("")
w("**结论：未找到。**")
w("")
w("在 `docs/chanlun/text/blog/` 全部 109 篇课文件中，**没有任何一处**（无论是单行、相邻自然段还是问答对）把「线段或走势类型的极值不在起点/终点（或标准化/结合律重组使高低点在端点）」与「小转大（小级别转大级别 / 小级别背驰引发大级别转折）」直接联系起来。")
w("")
w("### 3.1 检索词与正则表达式清单")
w("")
w("- **概念 A（小转大）检索词**：`小转大`、`小级别转大级别`、`小级别变大级别`、`变大级别`、`转大级别`、`背驰级别小于`、`背弛级别小于`、`小背驰-大转折`、`小级别.{0,15}转[化变为成]?.{0,6}大级别`、`小级别.{0,15}背[弛驰].{0,20}大级别`、`小级别.{0,15}(引发|导致|演化|演变|积累|拓展|扩展).{0,15}大级别`、`低级别.{0,15}(转|引发|导致).{0,10}高级别`、`不破位.{0,20}(买点|卖点|反转|转折)`、`第二中枢.{0,20}第三类`、`最后一个次级别中枢.{0,20}第三类`。")
w("- **概念 B（极值不在端点 / 标准化 / 重组）检索词**：`标准化`、`规范化`、`端点`、`波动区域`、`首尾相连.{0,8}折线`、`没有内部结构`、`不在最低位`、`不在最高位`、`结束不在`、`段点`、`(最高|最低|高低点|高点|低点).{0,16}(不在|不是|并非|不一定|不绝对|未必).{0,12}(端点|起点|终点|开始|结束|位置)`、`(起点|终点|开始位置|结束位置|开始点|结束点|分段.{0,6}结束).{0,16}(不是|并非|不一定|不绝对|未必).{0,12}(最高|最低|高低|高点|低点)`、`结合律.{0,40}(高低|最高|最低|端点|线段|重新组合)`、`重新组合.{0,30}(高低点|最高|最低|端点|开始|结束)`。")
w("")
w("### 3.2 全库共现核实（单行 0 处；同课出现 3 课，逐一核实均无直接联系）")
w("")
w("1. **`052-第52课.md`**：`052:222`（2007-05-18 答疑，回答“无 1 分钟数据时小转大没法看”）与 `052:328`（2007-05-21 另一读者「缠途漫漫」提问 20 课公式与同级分解连接点、缠师答「通过结合律都可以归到连接点都是高、低点的标准形式」），相隔 106 行，不同日期、不同提问者、不同主题，无联系。")
w("2. **`053-第53课.md`**：`053:18`（正文第 3 段，「再者，关于级别的问题」，谈 5 分钟走势高低点不绝对在开始/结束位置及 1 分钟结合律重组与分笔失效）与 `053:28`（正文第 8 段，「至于第一、二、三买卖点」，谈小转大下无该级别一买/一卖、二买/二卖为最佳），两者在同一课正文内相隔 4 个自然段（`053:20`、`053:22`、`053:24`、`053:26`），分别讨论「级别显微镜」与「三类买卖点分工」，全文未将块/走势极值不在端点与小转大做任何对应或因果关联。（界标后的 `053:38-42` 为非作者整理附注，亦未提极值不在端点。）")
w("3. **`054-第54课.md`**：`054:54`（正文，把 1 分钟走势当线段、高低点即端点）与 `054:132,134,166`（答疑，回帖谈盘整背驰与小转大及读者引述 `053:28`），跨正文与答疑，无联系。")
w("4. **另注 `072:72` 与 `077:80`（正文）**：两处均在线段层提到「小级别转大级别」（称引入特征序列及第二种情况是为了「不希望在线段的层次上出现小级别转大级别这样不确定的情况」），但两处语境均在解释特征序列的线段破坏判定，未关联「线段最高/最低点不在端点」。")
w("5. **旁证源核查**：检索 `docs/chanlun/text/chan99/` 与 `.chanlun/definitions/` 全部文件，亦**未找到**将「块/段极值不在两端」与「小转大」直接对应的既有陈述。")
w("")

# --- SECTION 4 ---
w("## 4. Lean 清点")
w("")
w("### 4.1 `/Volumes/AgentStorage/fm/tmp/2296-new4/NEW4/` 主线与假设层相关声明")
w("")
for rel, pat, ds_o, se_o in lean_main_specs:
    relpath, ds, dl, se, doc, sig = find_decl(rel, pat, ds_o, se_o)
    name_line = read_lines(f"{NEW4}/{relpath}")[dl-1].strip()
    w(f"#### `{relpath}:{ds}-{se}`（声明行 `:{dl}`）")
    w("")
    w("```lean")
    if doc:
        w(doc)
    w(sig)
    w("```")
    w("")

w("### 4.2 `/Volumes/AgentStorage/fm/tmp/2296-new4/NEW4/Chan/Audit/Literal/` 中 B-9、B-17、B-21 对应声明")
w("")
w("- **B-17**：在 `Chan/Audit/Literal/` 全部 4 个文件中**未找到**对应声明（`formalization.yaml:1150` 记 `literal_lean_defs: []`；其待检条件命题 `DivReturnsToCenterStmt` 位于 `Chan/Hypotheses/Dynamics.lean:98-114`，已列于 4.1 节）。")
w("- **B-21**：在 `Chan/Audit/Literal/` 全部 4 个文件中**未找到**对应声明（`formalization.yaml:1326` 记 `literal_lean_defs: []`）。仅 B-20 区间套字面定义在 `Chan/Audit/Literal/DynamicsAndAudit.lean:45-128` 中包含字段 `turnedBySmallToLarge : Bool` 并引用 `056:66`（附列于下以备对照）。")
w("- **B-9**：位于 `Chan/Audit/Literal/OrderAndCenter.lean`，全部相关声明如下：")
w("")
for rel, pat, ds_o, se_o in lean_literal_b9_specs:
    relpath, ds, dl, se, doc, sig = find_decl(rel, pat, ds_o, se_o)
    w(f"#### `{relpath}:{ds}-{se}`（声明行 `:{dl}`）")
    w("")
    w("```lean")
    if doc:
        w(doc)
    w(sig)
    w("```")
    w("")

w("#### 附：B-20 中提及小转大的字面声明（`Chan/Audit/Literal/DynamicsAndAudit.lean`）")
w("")
for rel, pat, ds_o, se_o in lean_literal_b20_ref:
    relpath, ds, dl, se, doc, sig = find_decl(rel, pat, ds_o, se_o)
    w(f"##### `{relpath}:{ds}-{se}`（声明行 `:{dl}`）")
    w("")
    w("```lean")
    if doc:
        w(doc)
    w(sig)
    w("```")
    w("")

w("### 4.3 `/Volumes/AgentStorage/fm/tmp/2296-witness-r1/NEW2/ChanTest/Parity.lean` 逐字陈述")
w("")
for title, s_ln, e_ln in parity_blocks:
    w(f"#### `{title}`（`ChanTest/Parity.lean:{s_ln}-{e_ln}`）")
    w("")
    w("```lean")
    w(extract_lean_block(PARITY, s_ln, e_ln))
    w("```")
    w("")

# --- SECTION 5 ---
w("## 5. 台账与既有裁定")
w("")
w("### 5.1 `w2-toy-audit/src/L/formal_math/formalization.yaml` —— B-9 全文（`:615-702`）")
w("")
w("```yaml")
w(yaml_b9)
w("```")
w("")
w("### 5.2 `w2-toy-audit/src/L/formal_math/formalization.yaml` —— B-21 全文（`:1300-1327`）")
w("")
w("```yaml")
w(yaml_b21)
w("```")
w("")
w("### 5.3 `2296-semantic-review-s7/s7/w2-2296-semantic.md` —— 第 4 项全文（`:153-215`）")
w("")
w("```markdown")
w(sem_item4)
w("```")
w("")
w("### 5.4 三处文字中「已下结论」与「仅作登记」的区分")
w("")
w("| 来源 | 已对「块极值不在两端 / 极值不在端点」下的结论 | 仅作登记 / 明确未裁的内容 |")
w("|---|---|---|")
w("| `formalization.yaml` B-9（`:615-702`） | `history_revision` 给出主线抽象核输入架构改动结论：「直接修订抽象核输入结构——由“首尾相连的折线”改为“方向交替的闭区间序列”，仅依赖方向与值域 `[低, 高]`」，以消除线段独立标准化后可能断开的问题。 | `delivery_state: \"待证反例陈述\"`、`audit_status: null`、`target_audit_status: \"已否证\"`：对 `078:58,60` 字面折线连续性命题仅登记为「待下游 `Chan/Audit/Math` 证伪 `b9_standardizedStrokeSegsAlwaysConnectedLiteral` 与 `b9_standardizedAlwaysConnectedLiteral`」；全文讨论的是**线段（笔序列）层的独立标准化**，**未涉及高一级「块粗化」**，亦**未提及小转大**。 |")
w("| `formalization.yaml` B-21（`:1300-1327`） | `delivery_state: \"已转主线定义\"`，`history_revision` 定性两种语境定义不同并在主线先分立为两个独立谓词（台账名 `SmallToLarge` 与 `TrendEndByThirdBuy`；注：NEW4 实际代码名为 `SmallDivTriggersBigTurn` / `TurnWithoutSameLevelDiv` / `TrendEndCase.reverseThird`，未见台账中这两个标识符）。 | `audit_status: null`、`target_audit_status: \"已分离\"`、`literal_lean_defs: []`：明确登记「待后续形式化厘清其具体逻辑蕴含关系（不提前作无据的“互不蕴含”断言）」；全文**完全未提及「块极值不在两端」**。 |")
w("| `w2-2296-semantic.md` 第 4 项（`:153-215`） | 明确下了两条语义裁定：①「上一级把一个块当成一段时，这一段的值域取整块的凸包。NEW2 的 `BlockRule.coarsen` 已是如此，不改。」②「本包不设块的最高最低点必在其两端这样的公理，也不对任何固定的切法作这个要求。」并对 `053:18` 后半段明确表态「不在正文区准入表内，本文不以它为硬依据……本文不把它推广到本包的任意基底或任意层。」 | 仅以 `Parity.lean` 的 `O1`/`O4Witness`/`O5`、探索 `hullInvariant`/`noRepair147` 与枚举卡住读数作裁定依据；在第二节「本文不裁的事」（`:274`）登记「053:18 那段二级旁证是否提升为硬证据、走什么通道」未裁；**未对「块极值不在两端」的具体情形作逐类归类，也未涉及它与小转大的任何对应关系**。 |")
w("")

# --- SECTION 6 ---
w("## 6. 情形表（只做分类，不做判断）")
w("")
w("### 6.1 精确前提与分类口径")
w("")
w("- **底层输入与块**：连续段列 $s_0, s_1, \\dots, s_{n-1}$（$n \\ge 3$），在底层满足**方向交替**（`Alternating`：$s_i.\\text{dir} \\ne s_{i+1}.\\text{dir}$）、**端点相接**（`Joined`：$s_i.\\text{zigEnd} = s_{i+1}.\\text{zigStart}$，等价于由顶点链 $[p_0, p_1, \\dots, p_n]$ 生成，其中首端 $p_0 = s_0.\\text{zigStart}$，末端 $p_n = s_{n-1}.\\text{zigEnd}$，内部顶点 $p_1, \\dots, p_{n-1}$），且**含成核窗**（$\\exists k \\le n-3,\\ \\text{CanSeedCenter}(s, k)$，即存在连续三段闭区间公共交非空）。")
w("- **非退化口径**：按 `059:18`「线段不存在一条直线走平的可能」与 `078:20`「顶肯定要高于底」，主表在**每段严格非退化**（向上 $p_i < p_{i+1}$、向下 $p_i > p_{i+1}$）下分类；同时单列对 `Bar.lo ≤ Bar.hi` 允许单价退化平段（`Chan/Defs/Order/Bar.lean:11-16`）及「首端与末端并列达同一极值」的边界附注。")
w("- **凸包与极值位置**：整块凸包为 $[L, H]$，其中 $H = \\max_{0 \\le t \\le n} p_t$，$L = \\min_{0 \\le t \\le n} p_t$。位置三分：")
w("  - **首端**：极值在 $p_0$ 达到（主表取严格唯一端，不与末端并列）；")
w("  - **末端**：极值在 $p_n$ 达到（不与首端并列）；")
w("  - **内部**：极值仅在内部顶点 $\\{p_1, \\dots, p_{n-1}\\}$ 达到（$p_0, p_n$ 均严格未达该极值）。")
w("- **粗化结果**：`BlockRule.coarsen xs i j .firstSegment` 产出上层段 $u = \\langle s_0.\\text{dir}, [L, H], \\text{span} \\rangle$，收笔方向 `LevelTower.closingDir?` 为 $s_{n-1}.\\text{dir}$（奇数段同 $s_0.\\text{dir}$，偶数段为 $s_0.\\text{dir}.\\text{flip}$）。")
w("")
w("### 6.2 全部 36 种组合总表（$3 \\times 3 \\times 2 \\times 2 = 36$）")
w("")
w("按「严格非退化、方向交替、端点相接、$n \\ge 3$ 且含成核窗」检验：共 **22 种不可能出现**，**14 种可能出现**（全部 14 种均已由穷举脚本给出具体整数顶点链见证并核验成核窗非空）。")
w("")
w("| 编号 | 凸包最高点 | 凸包最低点 | 块段数奇偶 | 首段方向（末段方向） | 底层可出现？ | 不可能理由 / 最短见证（顶点链 $[p_0,\\dots,p_n]$）与 $p_0, p_n$ 关系 |")
w("|---:|---|---|---|---|---|---|")

# Generate all 36 rows systematically
rows36 = [
    # odd, up (末段 up): H != start (p0 < p1), L != end (p_{n-1} < pn)
    ("首端", "首端", "奇", "向上（末向上）", "不可能", "首段向上有 $p_0 < p_1 \\le H$，首端不可能为 $H$（且非退化下 $L < H$ 不可能同端达 $H,L$）"),
    ("首端", "末端", "奇", "向上（末向上）", "不可能", "首段向上 $p_0 < p_1 \\le H$（首端不可为 $H$）；末段向上 $L \\le p_{n-1} < p_n$（末端不可为 $L$）"),
    ("首端", "内部", "奇", "向上（末向上）", "不可能", "首段向上有 $p_0 < p_1 \\le H$，首端不可能为 $H$"),
    ("末端", "首端", "奇", "向上（末向上）", "**可能（标准）**", "见证 `[0, 2, 1, 3]`（$n=3$, 核 `[1,2]`）；恒有 $p_0 = L < H = p_n$（`HullAtEnds` 成立）"),
    ("末端", "末端", "奇", "向上（末向上）", "不可能", "末段向上有 $L \\le p_{n-1} < p_n$，末端不可能为 $L$（且非退化下 $L < H$）"),
    ("末端", "内部", "奇", "向上（末向上）", "**可能**", "见证 `[1, 2, 0, 3]`（$n=3$, 核 `[1,2]`）；恒有 $p_0 < H = p_n$"),
    ("内部", "首端", "奇", "向上（末向上）", "**可能**", "见证 `[0, 3, 1, 2]`（$n=3$, 核 `[1,2]`；即 `O4Witness` 首块）；恒有 $p_0 = L < p_n$"),
    ("内部", "末端", "奇", "向上（末向上）", "不可能", "末段向上有 $L \\le p_{n-1} < p_n$，末端不可能为 $L$"),
    ("内部", "内部", "奇", "向上（末向上）", "**可能**", "$n=3$ 含成核窗时必有 $p_0 \\le p_3$（见证 `[1, 3, 0, 2]` $p_0<p_3$、`[1, 2, 0, 1]` $p_0=p_3$）；$n \\ge 5$ 可逆向 $p_0 > p_n$（见证 `[2, 3, 0, 1, 0, 1]`，$n=5$, 后三段成核 `[0,1]`）"),
    # odd, down (末段 down): L != start (p0 > p1), H != end (p_{n-1} > pn)
    ("首端", "首端", "奇", "向下（末向下）", "不可能", "首段向下有 $p_0 > p_1 \\ge L$，首端不可能为 $L$（且非退化下 $L < H$）"),
    ("首端", "末端", "奇", "向下（末向下）", "**可能（标准）**", "见证 `[3, 1, 2, 0]`（$n=3$, 核 `[1,2]`）；恒有 $p_0 = H > L = p_n$（`HullAtEnds` 成立）"),
    ("首端", "内部", "奇", "向下（末向下）", "**可能**", "见证 `[3, 0, 2, 1]`（$n=3$, 核 `[1,2]`）；恒有 $p_0 = H > p_n$"),
    ("末端", "首端", "奇", "向下（末向下）", "不可能", "首段向下 $p_0 > p_1 \\ge L$（首端不可为 $L$）；末段向下 $H \\ge p_{n-1} > p_n$（末端不可为 $H$）"),
    ("末端", "末端", "奇", "向下（末向下）", "不可能", "末段向下有 $H \\ge p_{n-1} > p_n$，末端不可能为 $H$（且非退化下 $L < H$）"),
    ("末端", "内部", "奇", "向下（末向下）", "不可能", "末段向下有 $H \\ge p_{n-1} > p_n$，末端不可能为 $H$"),
    ("内部", "首端", "奇", "向下（末向下）", "不可能", "首段向下有 $p_0 > p_1 \\ge L$，首端不可能为 $L$"),
    ("内部", "末端", "奇", "向下（末向下）", "**可能**", "见证 `[2, 1, 3, 0]`（$n=3$, 核 `[1,2]`）；恒有 $p_0 > L = p_n$"),
    ("内部", "内部", "奇", "向下（末向下）", "**可能**", "$n=3$ 含成核窗时必有 $p_0 \\ge p_3$（见证 `[2, 0, 3, 1]` $p_0>p_3$、`[1, 0, 2, 1]` $p_0=p_3$）；$n \\ge 5$ 可逆向 $p_0 < p_n$（见证 `[1, 0, 1, 0, 3, 2]`，$n=5$, 前三段成核 `[0,1]`）"),
    # even, up (末段 down): H != start (p0 < p1) AND H != end (p_{n-1} > pn)
    ("首端", "首端", "偶", "向上（末向下）", "不可能", "首段向上有 $p_0 < p_1 \\le H$，首端不可能为 $H$"),
    ("首端", "末端", "偶", "向上（末向下）", "不可能", "首段向上有 $p_0 < p_1 \\le H$，首端不可能为 $H$"),
    ("首端", "内部", "偶", "向上（末向下）", "不可能", "首段向上有 $p_0 < p_1 \\le H$，首端不可能为 $H$"),
    ("末端", "首端", "偶", "向上（末向下）", "不可能", "末段向下有 $H \\ge p_{n-1} > p_n$，末端不可能为 $H$"),
    ("末端", "末端", "偶", "向上（末向下）", "不可能", "末段向下有 $H \\ge p_{n-1} > p_n$，末端不可能为 $H$"),
    ("末端", "内部", "偶", "向上（末向下）", "不可能", "末段向下有 $H \\ge p_{n-1} > p_n$，末端不可能为 $H$"),
    ("内部", "首端", "偶", "向上（末向下）", "**可能**", "见证 `[0, 2, 1, 2, 1]`（$n=4$, 核 `[1,2]`）；恒有 $p_0 = L < p_n$（若允许首末并列最低，见 `[0,1,0,1,0]` $p_0=p_n=L$）"),
    ("内部", "末端", "偶", "向上（末向下）", "**可能**", "见证 `[1, 2, 1, 2, 0]`（$n=4$, 核 `[1,2]`）；**恒逆向** $p_0 > L = p_n$"),
    ("内部", "内部", "偶", "向上（末向下）", "**可能**", "$n=4$ 即三态俱全：`[1, 2, 0, 3, 2]`（$p_0<p_4$）、`[1, 2, 0, 2, 1]`（$p_0=p_4$）、`[2, 3, 0, 2, 1]`（**逆向** $p_0>p_4$）"),
    # even, down (末段 up): L != start (p0 > p1) AND L != end (p_{n-1} < pn)
    ("首端", "首端", "偶", "向下（末向上）", "不可能", "首段向下有 $p_0 > p_1 \\ge L$，首端不可能为 $L$"),
    ("首端", "末端", "偶", "向下（末向上）", "不可能", "末段向上有 $L \\le p_{n-1} < p_n$，末端不可能为 $L$"),
    ("首端", "内部", "偶", "向下（末向上）", "**可能**", "见证 `[2, 0, 1, 0, 1]`（$n=4$, 核 `[0,1]`）；恒有 $p_0 = H > p_n$（若允许首末并列最高，见 `[1,0,1,0,1]` $p_0=p_n=H$）"),
    ("末端", "首端", "偶", "向下（末向上）", "不可能", "首段向下有 $p_0 > p_1 \\ge L$，首端不可能为 $L$"),
    ("末端", "末端", "偶", "向下（末向上）", "不可能", "末段向上有 $L \\le p_{n-1} < p_n$，末端不可能为 $L$"),
    ("末端", "内部", "偶", "向下（末向上）", "**可能**", "见证 `[1, 0, 1, 0, 2]`（$n=4$, 核 `[0,1]`）；**恒逆向** $p_0 < H = p_n$"),
    ("内部", "首端", "偶", "向下（末向上）", "不可能", "首段向下有 $p_0 > p_1 \\ge L$，首端不可能为 $L$"),
    ("内部", "末端", "偶", "向下（末向上）", "不可能", "末段向上有 $L \\le p_{n-1} < p_n$，末端不可能为 $L$"),
    ("内部", "内部", "偶", "向下（末向上）", "**可能**", "$n=4$ 即三态俱全：`[2, 0, 3, 0, 1]`（$p_0>p_4$）、`[1, 0, 2, 0, 1]`（$p_0=p_4$）、`[1, 0, 3, 0, 2]`（**逆向** $p_0<p_4$）"),
]
for i, r in enumerate(rows36, 1):
    w(f"| {i} | {r[0]} | {r[1]} | {r[2]} | {r[3]} | {r[4]} | {r[5]} |")
w("")
w("**边界附注（两项）**：")
w("1. **首末两端并列达同一极值**：仅在**偶数块**可出现（`[0, 1, 0, 1, 0]` 首段向上、$p_0 = p_4 = L$、$H$ 在内部；`[1, 0, 1, 0, 1]` 首段向下、$p_0 = p_4 = H$、$L$ 在内部）。奇数块因首末段同向，必有 $p_0 < p_1, p_{n-1} < p_n$（或反号），不可能首末同达 $H$ 或同达 $L$。")
w("2. **若允许 `Bar.lo = Bar.hi` 退化平段**：`Chan/Defs/Order/Bar.lean:11-16` 允许单价闭区间，此时上述由 $p_0 < p_1$ 或 $p_{n-1} < p_n$ 推出的排除不再成立（例如全块常数价 $c$ 使 $H=L=c$ 在首端、末端、内部同时达到）。")
w("")

w("### 6.3 14 种可行组合在 NEW4 现有声明中的表达能力对照")
w("")
w("先列出 NEW4 现有相关声明的结构能力特征，再逐一映射到 14 种可行组合：")
w("- **`BlockRule.coarsen`（`Rule.lean:46`） / `LevelTower`（`Tower.lean:43`） / `Stage.ascend`（`Tower.lean:24`）**：对任意非空合法块都产出 `Seg ⟨xs[i].dir, hullInterval, span⟩`；`LevelTower.closingDir?`（`Tower.lean:74`）可区分奇偶块（收笔方向 = 首段方向或反向）。**但全部不记录真实起止价 $(p_0, p_n)$，也不区分极值位于首端、末端还是内部。**")
w("- **`Seg.zigStart` / `Seg.zigEnd` / `Zigzag`（`Zigzag.lean:13-25`）与 `Parity.lean:HullAtEnds`（`:37-39`）**：仅当块满足 `u.zigStart = p_0 ∧ u.zigEnd = p_n` 时与真实端点一致；否则强行以凸包两端替代真实端点，可能导致上层 `¬ Joined`（`O4Witness`）。另外，非末块为偶数段时，上层相邻两块起笔同向，`Alternating` 亦不成立（`O1`）。")
w("- **`DirectedEndpoints`（`Phase.lean:21-26`）与 `StageLedger` / `Decomposition` / `DivFrame`（`Divergence.lean:46-59`）**：`DirectedEndpoints u` 虽允许真实起止价落在凸包内部（`entryInside` / `exitInside`），但强制 `directed : match u.dir with | .up => entry ≤ exit | .down => exit ≤ entry`；而 `DivFrame.observed` 将 `(entry, exit)` 锁死为底层价格前缀的首末值 `(p_0, p_n)`。因此：**只要粗化块真实起止价与首段方向严格逆向（`u.dir = .up` 而 $p_0 > p_n$，或 `u.dir = .down` 而 $p_0 < p_n$），就无法以真实起止价构造 `DirectedEndpoints`，进而无法作为单段载入 `StageLedger` / `Decomposition` / `DivFrame` 及全部下游信号与动力学声明（`firstPoint`、`thirdPoint`、`TrendDiv`、`ConsolDiv`、`SmallDivTriggersBigTurn`、`TurnWithoutSameLevelDiv`、`trendEndClassify`）！**")
w("- **`Segment` / `Segment.toSeg` / `standardizeSegment`（`Base/Segment.lean:167-198`）**：仅作用于基底笔→线段层；`Segment` 强制 `evenTail`（奇数笔）且 `forward`（严格起止同向），不能表达任何偶数块，也不能表达起止逆向或平端的双内部极值奇数块；`standardizeSegment` 输出 `(lo, hi)` 或 `(hi, lo)`，不保真实端点。")
w("- **`SmallDivTriggersBigTurn` / `TurnWithoutSameLevelDiv` / `TrendEndCase`（含 `.reverseThird`）（`Divergence.lean:341-516`）**：均刻画走势/中枢级转折机制，**无任何字段或谓词读取单块极值是在首端、末端还是内部**；且受 `DivFrame.observed` + `DirectedEndpoints` 制约，对真实端点逆向的粗化块根本不可载入。")
w("")
w("| 可行编号 | 组合（最高, 最低, 奇偶, 首向） | `BlockRule.coarsen` / `LevelTower` | `Zigzag` / `HullAtEnds`（保真实端点） | `DirectedEndpoints` / `Decomposition` / `DivFrame`（以真实 $(p_0,p_n)$） | `Segment`（基底同类笔结构） | `SmallDivTriggersBigTurn` / `TrendEndCase`（极值位置表达） |")
w("|---:|---|---|---|---|---|---|")

feas14 = [
    ("1", "（末端, 首端, 奇, 向上）", "能产出（丢弃极值位置信息）", "**能**（`HullAtEnds` 成立；若各块皆如此且非末皆奇，由 `O5` 保 `Alternating ∧ Joined`）", "**恒能**（$p_0=L < H=p_n$ 必满足 `entry ≤ exit`）", "能（若载体为满足三笔共交的笔列）", "可载入 `DivFrame`，但**不能**区分/表达本组合的极值位置"),
    ("2", "（末端, 内部, 奇, 向上）", "能产出（丢弃极值位置与 $p_0$）", "**不能**（`zigStart = L < p_0`，`HullAtEnds` 假）", "**恒能**（$p_0 < H = p_n$ 必满足 `entry ≤ exit`）", "能（若载体为笔列，$p_0 < p_n$ 满足 `forward`）", "可载入 `DivFrame`，但**不能**区分/表达本组合的极值位置"),
    ("3", "（内部, 首端, 奇, 向上）", "能产出（丢弃极值位置与 $p_n$）", "**不能**（`zigEnd = H > p_n`，`HullAtEnds` 假；`O4Witness` 即此型致 `¬ Joined`）", "**恒能**（$p_0 = L < p_n$ 必满足 `entry ≤ exit`）", "能（若载体为笔列，$p_0 < p_n$ 满足 `forward`）", "可载入 `DivFrame`，但**不能**区分/表达本组合的极值位置"),
    ("4", "（内部, 内部, 奇, 向上）", "能产出（丢弃极值位置与 $p_0,p_n$）", "**不能**（首末两端均不等凸包极值，`HullAtEnds` 假）", "**部分不能**：$n=3$ 或 $p_0 \\le p_n$ 时能；$n \\ge 5$ 逆向（如 `[2,3,0,1,0,1]`，$p_0 > p_n$）时**不能**", "**部分不能**：仅 $p_0 < p_n$ 时满足 `forward`；$p_0 \\ge p_n$ 不能", "仅 $p_0 \\le p_n$ 子类可载入；逆向子类**不可载入**；均**不能**表达极值位置"),
    ("5", "（首端, 末端, 奇, 向下）", "能产出（丢弃极值位置信息）", "**能**（`HullAtEnds` 成立；`O5` 对偶标准态）", "**恒能**（$p_0=H > L=p_n$ 必满足 `exit ≤ entry`）", "能（若载体为满足三笔共交的笔列）", "可载入 `DivFrame`，但**不能**区分/表达本组合的极值位置"),
    ("6", "（首端, 内部, 奇, 向下）", "能产出（丢弃极值位置与 $p_n$）", "**不能**（`zigEnd = L < p_n`，`HullAtEnds` 假）", "**恒能**（$p_0 = H > p_n$ 必满足 `exit ≤ entry`）", "能（若载体为笔列，$p_0 > p_n$ 满足 `forward`）", "可载入 `DivFrame`，但**不能**区分/表达本组合的极值位置"),
    ("7", "（内部, 末端, 奇, 向下）", "能产出（丢弃极值位置与 $p_0$）", "**不能**（`zigStart = H > p_0`，`HullAtEnds` 假）", "**恒能**（$p_0 > L = p_n$ 必满足 `exit ≤ entry`）", "能（若载体为笔列，$p_0 > p_n$ 满足 `forward`）", "可载入 `DivFrame`，但**不能**区分/表达本组合的极值位置"),
    ("8", "（内部, 内部, 奇, 向下）", "能产出（丢弃极值位置与 $p_0,p_n$）", "**不能**（首末两端均不等凸包极值，`HullAtEnds` 假）", "**部分不能**：$n=3$ 或 $p_n \\le p_0$ 时能；$n \\ge 5$ 逆向（如 `[1,0,1,0,3,2]`，$p_0 < p_n$）时**不能**", "**部分不能**：仅 $p_0 > p_n$ 时满足 `forward`；$p_0 \\le p_n$ 不能", "仅 $p_n \\le p_0$ 子类可载入；逆向子类**不可载入**；均**不能**表达极值位置"),
    ("9", "（内部, 首端, 偶, 向上）", "能产出（`closingDir?` 可记末向下，丢弃极值位置）", "**不能**（`zigEnd = H > p_n`；且作非末块时由 `O1` 破坏 `Alternating`）", "**恒能**（$p_0 = L < p_n$ 必满足 `entry ≤ exit`；但 `closingDir? = .down ≠ u.dir`）", "**不能**（`Segment.evenTail` 强制奇数笔）", "可载入 `DivFrame`（`divJudge` 读 `closingDir?`），但**不能**表达极值位置"),
    ("10", "（内部, 末端, 偶, 向上）", "能产出（`closingDir?` 可记末向下，丢弃极值位置）", "**不能**（两端皆不合 `HullAtEnds`；作非末块破坏 `Alternating`）", "**恒不能**（必有 $p_0 > L = p_n$，恒违反 `u.dir = .up → entry ≤ exit`）", "**不能**（偶数且逆向）", "**不可载入 `DivFrame`**，且无声明能表达"),
    ("11", "（内部, 内部, 偶, 向上）", "能产出（`closingDir?` 可记末向下，丢弃极值位置）", "**不能**（两端皆不合 `HullAtEnds`；作非末块破坏 `Alternating`）", "**部分不能**：$p_0 \\le p_n$ 时能；$p_0 > p_n$（如 `[2,3,0,2,1]`）时**不能**", "**不能**（偶数）", "逆向子类**不可载入 `DivFrame`**；均**不能**表达极值位置"),
    ("12", "（首端, 内部, 偶, 向下）", "能产出（`closingDir?` 可记末向上，丢弃极值位置）", "**不能**（`zigEnd = L < p_n`；且作非末块时由 `O1` 破坏 `Alternating`）", "**恒能**（$p_0 = H > p_n$ 必满足 `exit ≤ entry`；但 `closingDir? = .up ≠ u.dir`）", "**不能**（`Segment.evenTail` 强制奇数笔）", "可载入 `DivFrame`（`divJudge` 读 `closingDir?`），但**不能**表达极值位置"),
    ("13", "（末端, 内部, 偶, 向下）", "能产出（`closingDir?` 可记末向上，丢弃极值位置）", "**不能**（两端皆不合 `HullAtEnds`；作非末块破坏 `Alternating`）", "**恒不能**（必有 $p_0 < H = p_n$，恒违反 `u.dir = .down → exit ≤ entry`）", "**不能**（偶数且逆向）", "**不可载入 `DivFrame`**，且无声明能表达"),
    ("14", "（内部, 内部, 偶, 向下）", "能产出（`closingDir?` 可记末向上，丢弃极值位置）", "**不能**（两端皆不合 `HullAtEnds`；作非末块破坏 `Alternating`）", "**部分不能**：$p_n \\le p_0$ 时能；$p_0 < p_n$（如 `[1,0,3,0,2]`）时**不能**", "**不能**（偶数）", "逆向子类**不可载入 `DivFrame`**；均**不能**表达极值位置"),
]
for r in feas14:
    w(f"| {r[0]} | {r[1]} | {r[2]} | {r[3]} | {r[4]} | {r[5]} | {r[6]} |")
w("")

# --- SECTION 7 ---
w("## 7. 待裁问题清单")
w("")
w("要让 #2296 交付计划第六节第 6 项可裁，须逐一回答下列 10 个具体问题（每条一句，附指向依据，并标明哪些问题原文根本没有讲、只能作为本包的设计选择）：")
w("")
w("1. **【原文未讲，只能作本包设计选择】** 「块极值不在两端」与「小转大」之间是否不设结构对应关系、拆成两件彼此独立的问题分裁？（依据：第 3 节全量检索 109 篇博文未找到两者任何直接联系；第 1 节与第 2 节文本分属背驰/中枢转折与视图/标准化两个正交议题。）")
w("2. **【部分属本包设计选择】** 台账 B-21 登记的「小转大」两种原文语境（正文 `043:34`/`044:24,26` 的小级别背驰引发大级别转折 vs 解盘二级旁证 `105:452`/`106:186` 的第二中枢不破位直接反向三类点反转），在本包主线中是保持 `SmallDivTriggersBigTurn` 与 `TrendEndCase.reverseThird` 分立并显式补齐其逻辑关系命题，还是将二级旁证仅作对照？（依据：第 1 节 `043:34`、`044:24,26`、`105:452`、`106:186`；第 4 节 `Divergence.lean:341-379,487-515`；第 5 节 `formalization.yaml:1300-1327`。）")
w("3. **【需对照原文裁定】** 主线 `SmallDivTriggersBigTurn` 与 `TurnWithoutSameLevelDiv` 仅在 `oldTrend?`（已完成双中枢趋势）上定义、且后者对次级中枢放宽至普通反向离开（`thirdOnly = false`），这与正文 `056:64,66`（盘整背驰段内部小转大）及 `044:24,26`（必要条件为最后次级别中枢反向三类点）的口径差异应如何对齐？（依据：第 1 节 `044:24,26,30`、`056:64,66`；第 4 节 `Divergence.lean:457-515`。）")
w("4. **【原文未讲，只能作本包设计选择】** 对第 6 节中真实起止价 $(p_0, p_n)$ 与块首段方向 `u.dir` 严格逆向的粗化块（2 种必然逆向偶数块：可行 #10、#13；以及 4 种可逆向双内部极值块：可行 #4、#8、#11、#14），`DirectedEndpoints.directed`（`Phase.lean:26`）与 `DivFrame.observed`（`Divergence.lean:50-53`）之间存在结构性拒收冲突，本包应如何定义上层块的端点与方向契约？（依据：第 4 节 `Rule.lean:26-31,46-54`、`Phase.lean:21-26`、`Divergence.lean:50-53`；第 6 节 6.2/6.3 节枚举见证。）")
w("5. **【原文未讲，只能作本包设计选择】** 对不满足 `HullAtEnds` 的 12 种可行非标准块（6 种非标准奇数块与 6 种偶数块），在已裁「`BlockRule.coarsen` 取整块凸包、不设 `HullAtEnds` 公理」的前提下，是否还需要对这 12 种情形作进一步的语义归类或向下游信号/动力学层透传极值位置信息？（依据：第 5 节 `w2-2296-semantic.md` 第 4 项；第 4 节 `Parity.lean:37-39,112-250`；第 6 节 6.3 节。）")
w("6. **【原文未讲，只能作本包设计选择】** 当块为偶数段（可行 #9～#14）且作为非末块出现时，上层段列必然破坏 `Alternating`（`Parity.lean:O1`），且块首段方向与收笔方向相反，下游哪些谓词应读 `Seg.dir`、哪些应读 `closingDir?`？（依据：第 4 节 `Tower.lean:71-80`、`CarryNine.lean:94-99`、`Divergence.lean:202-213`、`Parity.lean:112-136`；第 6 节 6.3 节。）")
w("7. **【部分属本包设计选择】** `053:18` 后半段（「按 1 分钟结合律重组总能让高低点在开始或结束位置，但分笔又不行」）与 `052:328-330` 答疑，是否按 `w2-2296-semantic.md` 第 4 项保持不提升为硬证据、亦不纳入任意层公理，还是需要进入 `GlobalPref` 离线偏好视图？（依据：第 2 节 `053:18`、`052:320-330`；第 5 节 `w2-2296-semantic.md:163,274` 及探索 `noRepair147`、枚举卡住统计。）")
w("8. **【原文未讲，只能作本包设计选择】** 台账 B-9（基底「笔→线段」层 `078:58,60` 独立标准化致折线断开）与高一级「段列→块」层的 12 种非 `HullAtEnds` 情形，在交付归类上应严格分层（对照 `064:468`「线段只针对最低级别，把次级别当线段只能看成是比喻」）还是合并到同一条条目？（依据：第 2 节 `064:468`、`070:48`、`078:42,58,60`；第 4 节 `Base/Segment.lean:188-198`、`OrderAndCenter.lean:789-870`；第 5 节 `formalization.yaml:615-702`。）")
w("9. **【原文未讲，只能作本包设计选择】** 台账 B-21 与 B-17 在 `Chan/Audit/Literal/` 当前均无声明（`literal_lean_defs: []`），是否需要按台账补建 B-21（及/或 B-17）的审计字面层定义与分离见证，还是以现有主线 `Divergence.lean` 与 `Hypotheses/Dynamics.lean` 结项？（依据：第 4 节 4.2 节检索结果与 `Hypotheses/Dynamics.lean:98-114`；第 5 节 `formalization.yaml:1094-1150,1300-1327`。）")
w("10. **【原文未讲，只能作本包设计选择】** 第 6 节情形表的两个数学边角——底层 `Bar` 是否允许 `lo = hi` 退化平段（`Bar.lean:11-16` vs `059:18`/`078:20`），以及偶数块中首末两端并列达到同一极值（`[0,1,0,1,0]`、`[1,0,1,0,1]`）应单列还是并入「首端/末端」——本包采用哪一口径？（依据：第 2 节 `059:18`、`078:20`；第 4 节 `Bar.lean:11-16`；第 6 节 6.2 节附注。）")
w("")

# --- APPENDIX ---
w("## 附录：检索命令、核对状态与产物摘要")
w("")
w("### A. 检索范围与行号核对状态")
w("- **已检索课文件**：`docs/chanlun/text/blog/` 下全部 109 篇课文件（`000-序篇.md` 至 `108-第108课.md`），**无未检索到的课**。")
w("- **无 `↑正文` 界标文件（9 篇）**：" + "、".join(f"`{x}`" for x in no_marker_files) + "（均为无答疑全文正文，已检索，未命中核心条目）。")
w("- **引文行号核对状态**：本报告第 1、2 节全部博文引文（含正文与答疑/编者注）均已通过 `extract_verified_quotes.py` / `build_report.py` 直接从 `docs/chanlun/text/blog/` 实时读取并核对精确行号与 `↑正文` 界标，**无未核对行号的引文**。第 4、5 节全部 Lean 源码、YAML 台账与语义裁定摘录均直接从只读目标文件按精确行号提取，逐字一致。")
w("- **例外注明**：`025:322` 答疑中读者转引的「601333……注意，在30分钟看，第三段的结束不在最低位，因为第三段的中枢在下面」一句，在 `docs/chanlun/text/blog/` 其余 108 篇文件中未检索到原出处，本报告仅据 `025:322` 实际文本记录，未作补全。")
w("")
w("### B. 主要检索与验证命令")
w("```bash")
w("# 1. 核对正文界标并全量扫描小转大 / 极值不在端点 / 标准化")
w("python3 /Volumes/AgentStorage/fm/tmp/fm-pre-block-extreme/scan_blog.py")
w("# 2. 第二轮超宽补漏扫描（规范化、小级别变大级别、波动区域、结合律等）")
w("python3 /Volumes/AgentStorage/fm/tmp/fm-pre-block-extreme/scan_blog_round2.py")
w("# 3. 精准核查 NEW4 与 Chan/Audit/Literal 声明")
w("grep -rnE 'SmallDivTriggersBigTurn|reverseThird|departureIndex|coarsen|toSeg|standardizeSegment|B-9|B-17|B-21|b9_|b17_|b21_|SmallToLarge|TrendEndByThirdBuy|小转大|小级别转大' /Volumes/AgentStorage/fm/tmp/2296-new4/NEW4/")
w("grep -rnE 'B-17|b17|B-21|b21' /Volumes/AgentStorage/fm/tmp/2296-new4/NEW4/Chan/Audit/Literal/")
w("# 4. 第 6 节 36 种组合穷举见证与 DirectedEndpoints 兼容性验证")
w("python3 /Volumes/AgentStorage/fm/tmp/fm-pre-block-extreme/verify_cases.py")
w("python3 /Volumes/AgentStorage/fm/tmp/fm-pre-block-extreme/verify_endpoints.py")
w("# 5. 逐字核对引文并生成本报告")
w("python3 /Volumes/AgentStorage/fm/tmp/fm-pre-block-extreme/build_report.py")
w("```")
w("")
w("### C. `/Volumes/AgentStorage/fm/tmp/fm-pre-block-extreme/` 目录产物摘要")
w("- `REPORT.md`：本前置清点完整报告（第 1～7 节 + 附录）。")
w("- `scan_blog.py` / `search_raw.json` / `hits_summary.txt`：第一轮全量博文扫描脚本、原始命中 JSON 与可读摘要。")
w("- `scan_blog_round2.py` / `round2_extra.txt`：第二轮超宽补漏扫描脚本与新增命中清单。")
w("- `extract_verified_quotes.py` / `verified_quotes.txt`：全部博文引文逐行核对脚本与逐字原文快照。")
w("- `verify_cases.py` / `verify_endpoints.py`：第 6 节 36 种组合穷举搜索与 `DirectedEndpoints` 兼容性验证脚本。")
w("- `build_report.py`：从只读源文件直接抽取逐字引文/Lean 声明/YAML/语义裁定生成 `REPORT.md` 的脚本。")

with open(OUT, "w", encoding="utf-8") as fh:
    fh.write("\n".join(buf) + "\n")

print(f"Wrote {OUT}, lines={len(buf)}, bytes={os.path.getsize(OUT)}")
