#!/usr/bin/env python3
"""Validate all replacement entries: exact count==1, zero overlap, verbatim blog match, zero em-dashes."""
import json
import re
import sys
from pathlib import Path

REPO = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-close-2323-audit/build/repo")
BLOG_DIR = REPO / "docs/chanlun/text/blog"


def load_blog():
    lessons = {}
    for p in sorted(BLOG_DIR.glob("*.md")):
        m = re.match(r"^(\d{3})-", p.name)
        if m:
            lessons[m.group(1)] = p.read_text(encoding="utf-8").splitlines()
    return lessons


# Each entry: id, category, file, old, new, blog_refs (list of "NNN:L"), check_verbatim (list of (ref, substr)), note
REPLACEMENTS = [
    # === A. 三处硬差异 ===
    {
        "id": "R-01",
        "category": "硬差异（指定引文）",
        "file": "formal_math/formalization.yaml",
        "old": '      admit_id: 137\n      quote: "这里有一个递归的问题，就是这次级别不能无限下去，就像有些半吊子哲学胡诌什么，而“分”不是无限的，按照量子力学，物质之分是有极限的，同样，级别之次也不可能无限，在实际之中，对最后不能分解的级别，其缠中说禅走势中枢就不能用“至少三个连续次级别走势类型所重叠”定义，而定义为至少三个该级别单位K线重叠部分。"',
        "new": '      admit_id: 137\n      quote: "按照量子力学，物质之分是有极限的，同样，级别之次也不可能无限，在实际之中，对最后不能分解的级别，其缠中说禅走势中枢就不能用“至少三个连续次级别走势类型所重叠”定义，而定义为至少三个该级别单位K线重叠部分。"',
        "blog_refs": ["017:40"],
        "check_verbatim": [
            ("017:40", "按照量子力学，物质之分是有极限的，同样，级别之次也不可能无限，在实际之中，对最后不能分解的级别，其缠中说禅走势中枢就不能用“至少三个连续次级别走势类型所重叠”定义，而定义为至少三个该级别单位K线重叠部分。")
        ],
        "note": "原引文跳过 017:40 作者所驳第三人言“一分为二”把前后两段拼成一句；改摘同句单段连续作者区间 [89,191]（完全落于准入 id 137 的 author_spans [78,191] 内），完整保留不可分解级别以三根单位K线重叠定义中枢的核心论点。",
    },
    {
        "id": "R-02",
        "category": "硬差异（指定引文）",
        "file": "formal_math/formalization.yaml",
        "old": '      admit_id: 877\n      quote: "注意，并不是说一定要形成该级别第三类卖点后才能大幅度下跌，完全可以用该级别以下小级别的第三类卖点就突破中枢，但有一点是肯定的，就是只要足够长时间，该级别的这第三类卖点一定会出现的，当然，在最极端的情况下，这个卖点离中枢很远的位置了，但有一点是肯定的，就是该卖点后一定继续向下。"',
        "new": '      admit_id: 877\n      quote: "并不是说一定要形成该级别第三类卖点后才能大幅度下跌，完全可以用该级别以下小级别的第三类卖点就突破中枢，但有一点是肯定的，就是只要足够长时间，该级别的这第三类卖点一定会出现的，当然，在最极端的情况下，这个卖点离中枢很远的位置了，但有一点是肯定的，就是该卖点后一定继续向下。"',
        "blog_refs": ["054:60"],
        "check_verbatim": [
            ("054:60", "并不是说一定要形成该级别第三类卖点后才能大幅度下跌，完全可以用该级别以下小级别的第三类卖点就突破中枢，但有一点是肯定的，就是只要足够长时间，该级别的这第三类卖点一定会出现的，当然，在最极端的情况下，这个卖点离中枢很远的位置了，但有一点是肯定的，就是该卖点后一定继续向下。")
        ],
        "note": "正本 054:60 为“注意，*并不是说……”，原引文删去星号拼接两段；改从“并不是说”连续摘取（恰好对应准入 id 877 的单段 author_spans [4,139]），语义不变。",
    },
    {
        "id": "R-03",
        "category": "硬差异（指定引文）",
        "file": "formal_math/Chan/Audit/Literal/SignalsAndLevels.lean",
        "old": '引文：[054:60]「注意，并不是说一定要形成该级别第三类卖点后才能大幅度下跌，完全可以用该级别以下小级别的第三类卖点就突破中枢，但有一点是肯定的，就是只要足够长时间，该级别的这第三类卖点一定会出现的，当然，在最极端的情况下，这个卖点离中枢很远的位置了，但有一点是肯定的，就是该卖点后一定继续向下。」',
        "new": '引文：[054:60]「并不是说一定要形成该级别第三类卖点后才能大幅度下跌，完全可以用该级别以下小级别的第三类卖点就突破中枢，但有一点是肯定的，就是只要足够长时间，该级别的这第三类卖点一定会出现的，当然，在最极端的情况下，这个卖点离中枢很远的位置了，但有一点是肯定的，就是该卖点后一定继续向下。」',
        "blog_refs": ["054:60"],
        "check_verbatim": [
            ("054:60", "并不是说一定要形成该级别第三类卖点后才能大幅度下跌，完全可以用该级别以下小级别的第三类卖点就突破中枢，但有一点是肯定的，就是只要足够长时间，该级别的这第三类卖点一定会出现的，当然，在最极端的情况下，这个卖点离中枢很远的位置了，但有一点是肯定的，就是该卖点后一定继续向下。")
        ],
        "note": "仅修改 b14_nextLegBreaksPriorLow 前的文档串引文，与 R-02 同步，不动声明陈述与定义体。",
    },

    # === B-a. 叙述引号片段 (a) 类：仅差空格或标点形态 ===
    {
        "id": "R-04",
        "category": "叙述引号 (a) 类",
        "file": "formal_math/formalization.yaml",
        "old": '正文 020:60 对第三类买点字面写作“低点不跌破 ZG”',
        "new": '正文 020:60 对第三类买点字面写作“低点不跌破ZG”',
        "blog_refs": ["020:60"],
        "check_verbatim": [("020:60", "低点不跌破ZG")],
        "note": "去掉“ZG”前的半角空格以与 020:60 原文一致。",
    },
    {
        "id": "R-05",
        "category": "叙述引号 (a) 类",
        "file": "formal_math/formalization.yaml",
        "old": '并仍称“按哪种精度都没有任何实质影响”',
        "new": '并仍称“按哪种精度，都没有任何实质影响”',
        "blog_refs": ["059:36"],
        "check_verbatim": [("059:36", "按哪种精度，都没有任何实质影响")],
        "note": "补回 059:36 原句中的全角逗号。",
    },
    {
        "id": "R-06",
        "category": "叙述引号 (a) 类",
        "file": "formal_math/formalization.yaml",
        "old": '将早期“100% 获利”及操作性收益断言',
        "new": '将早期“100%获利”及操作性收益断言',
        "blog_refs": ["053:151"],
        "check_verbatim": [("053:151", "100%获利")],
        "note": "去掉“100%”与“获利”之间的半角空格以与 053:151 原文一致。",
    },
    {
        "id": "R-07",
        "category": "叙述引号 (a) 类",
        "file": "formal_math/HISTORY.md",
        "old": '将早期“100% 获利”及操作性收益断言',
        "new": '将早期“100%获利”及操作性收益断言',
        "blog_refs": ["053:151"],
        "check_verbatim": [("053:151", "100%获利")],
        "note": "与 R-06 同步（HISTORY.md:16，B-12）。",
    },
    {
        "id": "R-08",
        "category": "叙述引号 (a) 类",
        "file": "formal_math/formalization.yaml",
        "old": '同课已准入正文 103:32 明确给出“技术高点完全可以在背驰的情况下介入”的操作例外',
        "new": '同课已准入正文 103:32 明确给出“技术高点，完全可以在背驰的情况下介入”的操作例外',
        "blog_refs": ["103:32"],
        "check_verbatim": [("103:32", "技术高点，完全可以在背驰的情况下介入")],
        "note": "补回 103:32 原句中的全角逗号。",
    },
    {
        "id": "R-09",
        "category": "叙述引号 (a) 类",
        "file": "formal_math/formalization.yaml",
        "old": '与 108:192（“基本就是必然的，至少 90% 多以上的把握”）',
        "new": '与 108:192（“基本就是必然的，至少90%多以上的把握”）',
        "blog_refs": ["108:192"],
        "check_verbatim": [("108:192", "基本就是必然的，至少90%多以上的把握")],
        "note": "去掉“90%”前后的半角空格以与 108:192 原文一致。",
    },
    {
        "id": "R-10",
        "category": "叙述引号 (a) 类",
        "file": "formal_math/Chan/Audit/Literal/OrderAndCenter.lean",
        "old": '用于精确刻画答疑 `019:1058` 所举的“N 字”三段',
        "new": '用于精确刻画答疑 `019:1058` 所举的“N字”三段',
        "blog_refs": ["019:1058"],
        "check_verbatim": [("019:1058", "N字")],
        "note": "仅修改文档串，去掉“N”与“字”之间的半角空格以与 019:1058 原文一致。",
    },

    # === B-b. 叙述引号片段 (b) 类：缩写、改写或拼接 ===
    {
        "id": "R-11",
        "category": "叙述引号 (b) 类",
        "file": "formal_math/formalization.yaml",
        "old": 'history_revision: "答疑 019:1058“三段相连必有重叠”与正文 067:16',
        "new": 'history_revision: "答疑 019:1058“三段是互相连着的，三段必然有重叠”与正文 067:16',
        "blog_refs": ["019:1058"],
        "check_verbatim": [("019:1058", "三段是互相连着的，三段必然有重叠")],
        "note": "替换为 019:1058 连续原话。",
    },
    {
        "id": "R-12",
        "category": "叙述引号 (b) 类",
        "file": "formal_math/HISTORY.md",
        "old": '- **B-2**（#2323）：答疑 019:1058“三段相连必有重叠”与正文 067:16',
        "new": '- **B-2**（#2323）：答疑 019:1058“三段是互相连着的，三段必然有重叠”与正文 067:16',
        "blog_refs": ["019:1058"],
        "check_verbatim": [("019:1058", "三段是互相连着的，三段必然有重叠")],
        "note": "与 R-11 同步（HISTORY.md:6，B-2）。",
    },
    {
        "id": "R-13",
        "category": "叙述引号 (b) 类",
        "file": "formal_math/Chan/Audit/Literal/OrderAndCenter.lean",
        "old": '/-! ### B-2：答疑 `019:1058`“三段相连必有重叠”字面断言与 `067:16` 真实同线段前提分离 -/',
        "new": '/-! ### B-2：答疑 `019:1058`“三段是互相连着的，三段必然有重叠”字面断言与 `067:16` 真实同线段前提分离 -/',
        "blog_refs": ["019:1058"],
        "check_verbatim": [("019:1058", "三段是互相连着的，三段必然有重叠")],
        "note": "仅修改模块小节注释，替换为 019:1058 连续原话。",
    },
    {
        "id": "R-14",
        "category": "叙述引号 (b) 类",
        "file": "formal_math/formalization.yaml",
        "old": '且“如何设计都不影响唯一分解证明”省略了基底自身必须满足唯一性与方向交替前提',
        "new": '且 101:58“如何设计都不会影响到唯一分解定理的证明”省略了基底自身必须满足唯一性与方向交替前提',
        "blog_refs": ["101:58"],
        "check_verbatim": [("101:58", "如何设计都不会影响到唯一分解定理的证明")],
        "note": "替换为 101:58 连续原话并标明课行号。",
    },
    {
        "id": "R-15",
        "category": "叙述引号 (b) 类",
        "file": "formal_math/formalization.yaml",
        "old": '“笔作基底稳定性极差”亦未给出稳定性度量。',
        "new": '083:14 评述用笔作最小中枢零件时称“其稳定性极差”亦未给出稳定性度量。',
        "blog_refs": ["083:14"],
        "check_verbatim": [("083:14", "其稳定性极差")],
        "note": "去掉改写引号，仅保留 083:14 连续原话“其稳定性极差”并注明出处。",
    },
    {
        "id": "R-16",
        "category": "叙述引号 (b) 类",
        "file": "formal_math/formalization.yaml",
        "old": '013:26 在女上位第一吻该缠绕上下文（isFemaleFirstKiss = true）中规定“跌破前面男上位最低位则在反弹中出清”，属操作退出保护',
        "new": '013:26 在女上位第一吻该缠绕上下文（isFemaleFirstKiss = true）中规定（大意为跌破前面男上位的最低位则在反弹中出清），属操作退出保护',
        "blog_refs": ["013:26"],
        "check_verbatim": [],
        "note": "013:26 原文中间嵌有行内注“（注：创新低）”，故去引号并标明为大意概括，避开行内注且不改句意。",
    },
    {
        "id": "R-17",
        "category": "叙述引号 (b) 类",
        "file": "formal_math/formalization.yaml",
        "old": '086:80 则明确将“不破第一类买点就介入”定性为稳妥操作办法',
        "new": '086:80 则明确将“只要不破第一类买点的位置，就介入”定性为稳妥操作办法',
        "blog_refs": ["086:80"],
        "check_verbatim": [("086:80", "只要不破第一类买点的位置，就介入")],
        "note": "替换为 086:80 连续原话。",
    },
    {
        "id": "R-18",
        "category": "叙述引号 (b) 类",
        "file": "formal_math/formalization.yaml",
        "old": '且 053:30“必成更大中枢”在版本四下需补重叠前提。',
        "new": '且 053:30“必然要形成更大级别的中枢”在版本四下需补重叠前提。',
        "blog_refs": ["053:30"],
        "check_verbatim": [("053:30", "必然要形成更大级别的中枢")],
        "note": "替换为 053:30 连续原话。",
    },
    {
        "id": "R-19",
        "category": "叙述引号 (b) 类",
        "file": "formal_math/formalization.yaml",
        "old": '086:80 稳妥策略分离；“必成更大级别中枢”改写为带重叠前提的条件定理。',
        "new": '086:80 稳妥策略分离；053:30“必然要形成更大级别的中枢”改写为带重叠前提的条件定理。',
        "blog_refs": ["053:30"],
        "check_verbatim": [("053:30", "必然要形成更大级别的中枢")],
        "note": "替换为 053:30 连续原话并标明课行号（formalization.yaml:798，B-10）。",
    },
    {
        "id": "R-20",
        "category": "叙述引号 (b) 类",
        "file": "formal_math/HISTORY.md",
        "old": '`086:80` 稳妥策略分离；“必成更大级别中枢”改写为带重叠前提的条件定理。',
        "new": '`086:80` 稳妥策略分离；`053:30`“必然要形成更大级别的中枢”改写为带重叠前提的条件定理。',
        "blog_refs": ["053:30"],
        "check_verbatim": [("053:30", "必然要形成更大级别的中枢")],
        "note": "与 R-19 同步（HISTORY.md:14，B-10）。",
    },
    {
        "id": "R-21",
        "category": "叙述引号 (b) 类",
        "file": "formal_math/formalization.yaml",
        "old": '同时完备性未说明相对何种结构集合及为何附带“必然赢利”',
        "new": '同时完备性未说明相对何种结构集合及为何附带“必然产生赢利”',
        "blog_refs": ["021:62"],
        "check_verbatim": [("021:62", "必然产生赢利")],
        "note": "替换为 021:62 连续原话“必然产生赢利”。",
    },
    {
        "id": "R-22",
        "category": "叙述引号 (b) 类",
        "file": "formal_math/formalization.yaml",
        "old": '分列 027:44,46 存在性“可以通过逐级定位”与强全称“每层必背驰”',
        "new": '分列 027:44,46 存在性“可以通过”逐级收缩定位与强全称“每层必背驰”',
        "blog_refs": ["027:44"],
        "check_verbatim": [("027:44", "可以通过")],
        "note": "引号收缩到 027:44 连续原话“可以通过”，与同条目 title 及 exact_proposition 写法统一（formalization.yaml:1340，B-20）。",
    },
    {
        "id": "R-23",
        "category": "叙述引号 (b) 类",
        "file": "formal_math/HISTORY.md",
        "old": '分列 `027:44,46` 存在性“可以通过逐级定位”与强全称“每层必背驰”',
        "new": '分列 `027:44,46` 存在性“可以通过”逐级收缩定位与强全称“每层必背驰”',
        "blog_refs": ["027:44"],
        "check_verbatim": [("027:44", "可以通过")],
        "note": "与 R-22 同步（HISTORY.md:24，B-20）。",
    },
    {
        "id": "R-24",
        "category": "叙述引号 (b) 类",
        "file": "formal_math/formalization.yaml",
        "old": '099:30“至少大一级别中枢震荡”显式声明依赖活性公理',
        "new": '099:30“至少大一级别的中枢震荡”显式声明依赖活性公理',
        "blog_refs": ["099:30"],
        "check_verbatim": [("099:30", "至少大一级别的中枢震荡")],
        "note": "补回 099:30 原句中的“的”字（formalization.yaml:1503，B-23）。",
    },
    {
        "id": "R-25",
        "category": "叙述引号 (b) 类",
        "file": "formal_math/HISTORY.md",
        "old": '`099:30`“至少大一级别中枢震荡”显式声明依赖活性公理',
        "new": '`099:30`“至少大一级别的中枢震荡”显式声明依赖活性公理',
        "blog_refs": ["099:30"],
        "check_verbatim": [("099:30", "至少大一级别的中枢震荡")],
        "note": "与 R-24 同步（HISTORY.md:27，B-23）。",
    },
    {
        "id": "R-26",
        "category": "叙述引号 (b) 类",
        "file": "formal_math/formalization.yaml",
        "old": '二级旁证 102:346 又称之为“60 分钟图上连 1 分钟中枢都没形成”',
        "new": '二级旁证 102:346 又称之为“连一个1分钟的中枢都没形成，注意，这是60分钟图上的1分钟中枢”',
        "blog_refs": ["102:346"],
        "check_verbatim": [("102:346", "连一个1分钟的中枢都没形成，注意，这是60分钟图上的1分钟中枢")],
        "note": "替换为 102:346 连续原话。",
    },
    {
        "id": "R-27",
        "category": "叙述引号 (b) 类",
        "file": "formal_math/formalization.yaml",
        "old": '  title: "自称“纯公理化类几何系统”却缺显式公理表（修正 105:436,438 对象归属）"',
        "new": '  title: "自称“纯公理化的类几何系统”却缺显式公理表（修正 105:436,438 对象归属）"',
        "blog_refs": ["105:622"],
        "check_verbatim": [("105:622", "纯公理化的类几何系统")],
        "note": "补回 105:622 原句中的“的”字（B-30 title）。",
    },
    {
        "id": "R-28",
        "category": "叙述引号 (b) 类",
        "file": "formal_math/formalization.yaml",
        "old": '之后紧接明列顶分型后“1、形成笔；2、不形成笔”，并未承诺此后不创新高',
        "new": '之后紧接明列顶分型后两种选择（大意为 1、形成笔；2、不形成笔），并未承诺此后不创新高',
        "blog_refs": ["080:30"],
        "check_verbatim": [],
        "note": "080:30 两项间夹有说明句，去引号并标明为大意概括（formalization.yaml:2131，B-36）。",
    },
    {
        "id": "R-29",
        "category": "叙述引号 (b) 类",
        "file": "formal_math/Chan/Audit/Literal/PenAndSegment.lean",
        "old": '注：`080:30` 后句明列“1、形成笔；2、不形成笔”，故不为其建价格上界反驳',
        "new": '注：`080:30` 后句明列两种选择（大意为 1、形成笔；2、不形成笔），故不为其建价格上界反驳',
        "blog_refs": ["080:30"],
        "check_verbatim": [],
        "note": "仅修改文档串，与 R-28 同步（PenAndSegment.lean:480）。",
    },
    {
        "id": "R-30",
        "category": "叙述引号 (b) 类",
        "file": "formal_math/formalization.yaml",
        "old": '主线将 080:28“所有顶点必然是顶分型”仅作顶点与顶分型的必要条件',
        "new": '主线将 080:28“所有的顶点都必然是顶分型”仅作顶点与顶分型的必要条件',
        "blog_refs": ["080:28"],
        "check_verbatim": [("080:28", "所有的顶点都必然是顶分型")],
        "note": "替换为 080:28 连续原话（formalization.yaml:2164，B-36）。",
    },
    {
        "id": "R-31",
        "category": "叙述引号 (b) 类",
        "file": "formal_math/HISTORY.md",
        "old": '主线将 `080:28`“所有顶点必然是顶分型”仅作顶点与顶分型的必要条件',
        "new": '主线将 `080:28`“所有的顶点都必然是顶分型”仅作顶点与顶分型的必要条件',
        "blog_refs": ["080:28"],
        "check_verbatim": [("080:28", "所有的顶点都必然是顶分型")],
        "note": "与 R-30 同步（HISTORY.md:36，B-36）。",
    },
    {
        "id": "R-32",
        "category": "叙述引号 (b) 类",
        "file": "formal_math/formalization.yaml",
        "old": '声称认购与认沽行权价差价构成认购权证“最安全的底线 / 几乎绝对安全的标准”',
        "new": '声称认购与认沽行权价差价构成认购权证“最安全的底线”与“几乎绝对安全的标准”',
        "blog_refs": ["006:22", "006:42"],
        "check_verbatim": [("006:22", "最安全的底线"), ("006:42", "几乎绝对安全的标准")],
        "note": "拆分为两处独立引号，各自精确匹配 006:22 与 006:42 连续原话。",
    },
    {
        "id": "R-33",
        "category": "叙述引号 (b) 类",
        "file": "formal_math/formalization.yaml",
        "old": '052:22“背驰级别不小于转折级别”订正为“转折级别不小于背驰级别”。',
        "new": '052:22“背驰的级别一定不小于转折的级别”订正为“转折级别不小于背驰级别”。',
        "blog_refs": ["052:22"],
        "check_verbatim": [("052:22", "背驰的级别一定不小于转折的级别")],
        "note": "替换为 052:22 连续原话（formalization.yaml:2510，B-42）。",
    },
    {
        "id": "R-34",
        "category": "叙述引号 (b) 类",
        "file": "formal_math/HISTORY.md",
        "old": '`052:22`“背驰级别不小于转折级别”订正为“转折级别不小于背驰级别”。',
        "new": '`052:22`“背驰的级别一定不小于转折的级别”订正为“转折级别不小于背驰级别”。',
        "blog_refs": ["052:22"],
        "check_verbatim": [("052:22", "背驰的级别一定不小于转折的级别")],
        "note": "与 R-33 同步（HISTORY.md:39，B-42）。",
    },
    {
        "id": "R-35",
        "category": "叙述引号 (b) 类",
        "file": "formal_math/Chan/Audit/Literal/DynamicsAndAudit.lean",
        "old": '若删去 `092:22`“超过 9 次即升级切换”与活性公理',
        "new": '若删去 `092:22` 升级切换规则（大意为超过 9 个数据即升级）与活性公理',
        "blog_refs": ["092:22"],
        "check_verbatim": [],
        "note": "仅修改文档串，去引号并标明为大意概括（092:22 原文为“不会超过9个数据，超过了，次级别就要升级了”）。",
    },
    {
        "id": "R-36",
        "category": "叙述引号 (b) 类",
        "file": "formal_math/Chan/Audit/Literal/OrderAndCenter.lean",
        "old": '答疑 `019:1058` 宣称“三段是互相连着的，三段必然有重叠”“画一个 N 字无论怎么画都画不出一个没重合的”',
        "new": '答疑 `019:1058` 宣称“三段是互相连着的，三段必然有重叠”“你自己画一个N字，上、下、上，无论你怎么画都画不出一个没重合的。”',
        "blog_refs": ["019:1058"],
        "check_verbatim": [("019:1058", "你自己画一个N字，上、下、上，无论你怎么画都画不出一个没重合的。")],
        "note": "仅修改文档串，替换为 019:1058 连续原话。",
    },
    {
        "id": "R-37",
        "category": "叙述引号 (b) 类（报告漏报补齐）",
        "file": "formal_math/formalization.yaml",
        "old": '均属作者在二级旁证 080:314/096:174/105:566 自认的“非本 ID 理论 / 经验预测辅助”，全部排除出主线 Defs。',
        "new": '均属作者在二级旁证 080:314/096:174/105:566 自认的（大意为非本理论体系的经验预测辅助），全部排除出主线 Defs。',
        "blog_refs": ["080:314", "096:174", "105:566"],
        "check_verbatim": [],
        "note": "盘点报告漏报的作者归属引号转述（formalization.yaml:2648，B-46）；三行原句分述“没有用本ID的理论分析”“点位和时间涉及预测”“都是一些经验性的东西，和本ID的理论没什么关系，但可以辅助性应用”，去引号标明大意概括。",
    },
    {
        "id": "R-38",
        "category": "叙述引号 (b) 类（报告漏报补齐）",
        "file": "formal_math/formalization.yaml",
        "old": '此处仅作作者本人关于“公理化是纯数学证明前提”的方法论旁证，不混同对象归属。',
        "new": '此处仅作作者本人关于公理化系纯数学证明前提的方法论旁证（大意，原句见 105:438「没有数学公理化，哪里会有什么纯数学的证明？」），不混同对象归属。',
        "blog_refs": ["105:438"],
        "check_verbatim": [("105:438", "没有数学公理化，哪里会有什么纯数学的证明？")],
        "note": "盘点报告漏报的作者归属引号转述（formalization.yaml:1846，B-30）；去转述引号并附 105:438 连续原句。",
    },

    # === C. 过时句子与时态问题 ===
    {
        "id": "R-39",
        "category": "过时句子（B-21）",
        "file": "formal_math/formalization.yaml",
        "old": '二者语义定义不同，主线先分立为两个独立谓词，待后续形式化厘清其具体逻辑蕴含关系（不提前作无据的“互不蕴含”断言）。',
        "new": '二者语义定义不同，主线 Chan/Defs/Dynamics/Divergence.lean 已分立落为 SmallDivTriggersBigTurn 与 trendEndClassify 的 .reverseThird 路径；#2479 在抽象分析器上已证得二者相交且互不蕴含（同一行情经现行规则生成两层规范塔的情形尚待核实）。',
        "blog_refs": [],
        "check_verbatim": [],
        "note": "对应主干 Chan/Defs/Dynamics/Divergence.lean:390,490 与同条目修订段 formalization.yaml:1369（#2479）。",
    },
    {
        "id": "R-40",
        "category": "时态问题（B-4）",
        "file": "formal_math/formalization.yaml",
        "old": '固定规则下规范分解的存在性与唯一性仍须独立证明，在线确认与离线全局偏好亦须分离。',
        "new": '固定规则下规范分解的存在性与切点唯一性须依各自前提独立证明（主干 Chan/Proofs/CanonicalTowerExistence.lean 及后续新增规则证明已在 #2475/#2486/#2490/#2515/#2539 为现行具体规则给出对应定理），在线确认与离线全局偏好亦已在主线分离。',
        "blog_refs": [],
        "check_verbatim": [],
        "note": "对应主干 Chan/Proofs/CanonicalTowerExistence.lean:222-335、CleanSplitLaws.lean:550、SameLevelSearchLead.lean:596 与同条目修订段 formalization.yaml:279。",
    },
    {
        "id": "R-41",
        "category": "时态问题（B-11）",
        "file": "formal_math/formalization.yaml",
        "old": '106:236 又收紧为最多类似于三买卖，需在主线中统一收束并与 BreakoutRetest 分离，且明确同侧结构事件 Center.thirdAt 与正式信号 isThirdBuy/isThirdSell 不全域同判。',
        "new": '106:236 又收紧为最多类似于三买卖；主线已在 Chan/Defs/Center/Center.lean 与 Chan/Defs/Signal/Points.lean 中统一收束并与 BreakoutRetest 分离，同时明确同侧结构事件 Center.thirdAt 与正式信号 isThirdBuy/isThirdSell 不全域同判。',
        "blog_refs": [],
        "check_verbatim": [],
        "note": "对应主干 Center.lean:122-152、Points.lean:35-186 与同条目修订段 formalization.yaml:899（#2296）。",
    },
    {
        "id": "R-42",
        "category": "时态问题（B-1 实例计数）",
        "file": "formal_math/formalization.yaml",
        "old": '统一高一级中枢定义为三个连续本级别走势类型存在公共重叠，并在主线保留三套独立 BlockRule 实例（carryNineRule、noCapRule、sameLevelRule）',
        "new": '统一高一级中枢定义为三个连续本级别走势类型存在公共重叠，并在 #2296 冻结时保留三套基础 BlockRule 实例（carryNineRule、noCapRule、sameLevelRule；后续依 #2515 与 #2539 并列新增 cleanSplitRule 与 sameLevelSearchLeadRule）',
        "blog_refs": [],
        "check_verbatim": [],
        "note": "对应主干 Chan/Defs/Level/CleanSplit.lean:158 与 SameLevelSearchLead.lean:21，避免“三套”被误读为当前主干实例总数（formalization.yaml:87，B-1）。",
    },
    {
        "id": "R-43",
        "category": "时态问题（B-1 实例计数）",
        "file": "formal_math/HISTORY.md",
        "old": '- **B-1**（#2323，#2296 修订）：统一高一级中枢定义为三个连续本级别走势类型存在公共重叠，并在主线保留三套独立 BlockRule 实例（carryNineRule、noCapRule、sameLevelRule）',
        "new": '- **B-1**（#2323，#2296 修订）：统一高一级中枢定义为三个连续本级别走势类型存在公共重叠，并在 #2296 冻结时保留三套基础 BlockRule 实例（carryNineRule、noCapRule、sameLevelRule；后续依 #2515 与 #2539 并列新增 cleanSplitRule 与 sameLevelSearchLeadRule）',
        "blog_refs": [],
        "check_verbatim": [],
        "note": "与 R-42 同步（HISTORY.md:5，B-1）。",
    },
    {
        "id": "R-44",
        "category": "过时小标题（B-1）",
        "file": "formal_math/formalization.yaml",
        "old": '未裁事项登记（本次不改代码）：（3）规范塔存在性需要什么前提',
        "new": '#2296 冻结时未裁事项登记（下列三项均已结项）：（3）规范塔存在性需要什么前提',
        "blog_refs": [],
        "check_verbatim": [],
        "note": "项（3）（7）（9）已分别由 #2475/#2486/#2487、#2477、#2480/PR #2501 结项（formalization.yaml:87，B-1）。",
    },
    {
        "id": "R-45",
        "category": "过时小标题（B-1）",
        "file": "formal_math/HISTORY.md",
        "old": '未裁事项登记（本次不改代码）：（3）规范塔存在性需要什么前提',
        "new": '#2296 冻结时未裁事项登记（下列三项均已结项）：（3）规范塔存在性需要什么前提',
        "blog_refs": [],
        "check_verbatim": [],
        "note": "与 R-44 同步（HISTORY.md:5，B-1）。",
    },
    {
        "id": "R-46",
        "category": "过时小标题（B-11）",
        "file": "formal_math/formalization.yaml",
        "old": '未裁事项登记（本次不改代码）：（2）中枢破坏与正式信号不全域同判',
        "new": '#2296 冻结时遗留事项登记（语义已裁定，教义正本同步留待 FM-73）：（2）中枢破坏与正式信号不全域同判',
        "blog_refs": [],
        "check_verbatim": [],
        "note": "项（2）语义已按 #2296 裁定，与待办教义同步区分标示（formalization.yaml:899，B-11）。",
    },
    {
        "id": "R-47",
        "category": "过时小标题（B-11）",
        "file": "formal_math/HISTORY.md",
        "old": '未裁事项登记（本次不改代码）：（2）中枢破坏与正式信号不全域同判',
        "new": '#2296 冻结时遗留事项登记（语义已裁定，教义正本同步留待 FM-73）：（2）中枢破坏与正式信号不全域同判',
        "blog_refs": [],
        "check_verbatim": [],
        "note": "与 R-46 同步（HISTORY.md:15，B-11）。",
    },
    {
        "id": "R-48",
        "category": "过时小标题（B-38）",
        "file": "formal_math/formalization.yaml",
        "old": '未裁事项登记（本次不改代码）：（7）无上限规则在不保证交替或共端的上层段列上的三处（k = z.stop',
        "new": '#2296 冻结时未裁事项登记（下列两项均已结项，项（8）已由 #2481 改入文档串）：（7）无上限规则在不保证交替或共端的上层段列上的三处（k = z.stop',
        "blog_refs": [],
        "check_verbatim": [],
        "note": "项（7）已由 #2477 结论，项（8）已由 #2481 实际修改 Center.lean 文档串（formalization.yaml:2290，B-38）。",
    },
    {
        "id": "R-49",
        "category": "过时小标题（B-38）",
        "file": "formal_math/HISTORY.md",
        "old": '未裁事项登记（本次不改代码）：（7）无上限规则在不保证交替或共端的上层段列上的三处（k = z.stop',
        "new": '#2296 冻结时未裁事项登记（下列两项均已结项，项（8）已由 #2481 改入文档串）：（7）无上限规则在不保证交替或共端的上层段列上的三处（k = z.stop',
        "blog_refs": [],
        "check_verbatim": [],
        "note": "与 R-48 同步（HISTORY.md:38，B-38）。",
    },
    {
        "id": "R-50",
        "category": "时态问题（B-24）",
        "file": "formal_math/formalization.yaml",
        "old": '明确区分已在所列模块定义的 Lean 规格命题（均非已证定理）与仅具原典或项目规则依据',
        "new": '明确区分已在所列模块定义的 Lean 规格命题（其本身为 Defs 层的命题定义，其中 CanonicalUniqueSpec 已在 Chan/Proofs/ 为多套具体规则证出实例）与仅具原典或项目规则依据',
        "blog_refs": [],
        "check_verbatim": [],
        "note": "对应主干 Chan/Defs/Limits/Liveness.lean:41,52,65 及 Chan/Proofs/CanonicalTowerExistence.lean:293-335、CleanSplitLaws.lean:550、SameLevelSearchLead.lean:596（formalization.yaml:1559，B-24）。",
    },
    {
        "id": "R-51",
        "category": "时态问题（B-24）",
        "file": "formal_math/HISTORY.md",
        "old": '明确区分已在所列模块定义的 Lean 规格命题（均非已证定理）与仅具原典或项目规则依据',
        "new": '明确区分已在所列模块定义的 Lean 规格命题（其本身为 Defs 层的命题定义，其中 CanonicalUniqueSpec 已在 Chan/Proofs/ 为多套具体规则证出实例）与仅具原典或项目规则依据',
        "blog_refs": [],
        "check_verbatim": [],
        "note": "与 R-50 同步（HISTORY.md:28，B-24）。",
    },
]


def main():
    blog = load_blog()
    file_texts = {}
    errors = []

    for r in REPLACEMENTS:
        fp = REPO / r["file"]
        if r["file"] not in file_texts:
            file_texts[r["file"]] = fp.read_text(encoding="utf-8")
        txt = file_texts[r["file"]]
        cnt = txt.count(r["old"])
        r["count"] = cnt
        if cnt != 1:
            errors.append(f"{r['id']}: count={cnt} in {r['file']}")
        else:
            pos = txt.find(r["old"])
            r["line"] = txt.count("\n", 0, pos) + 1
            r["span"] = (pos, pos + len(r["old"]))
        # Check em-dash in new text or note
        for field in ("new", "note"):
            if "—" in r[field] or "–" in r[field]:
                errors.append(f"{r['id']}: forbidden dash in {field}")
        # Check verbatim substrings against blog
        for ref, substr in r["check_verbatim"]:
            les, ln = ref.split(":")
            raw = blog[les][int(ln) - 1]
            if substr not in raw:
                errors.append(f"{r['id']}: verbatim check FAILED for {ref}: {substr}")

    # Check non-overlap within each file and simulate applying all replacements
    by_file = {}
    for r in REPLACEMENTS:
        by_file.setdefault(r["file"], []).append(r)

    for fname, items in by_file.items():
        spans = sorted((it["span"][0], it["span"][1], it["id"]) for it in items if "span" in it)
        for i in range(len(spans) - 1):
            if spans[i][1] > spans[i + 1][0]:
                errors.append(f"OVERLAP in {fname}: {spans[i][2]} and {spans[i+1][2]}")

    print(f"Total replacement items: {len(REPLACEMENTS)}")
    if errors:
        print("ERRORS:")
        for e in errors:
            print("  ", e)
        sys.exit(1)

    # Simulate applying all replacements in memory and check YAML parses cleanly
    patched = dict(file_texts)
    for r in REPLACEMENTS:
        assert patched[r["file"]].count(r["old"]) == 1, f"Post-step count != 1 for {r['id']}"
        patched[r["file"]] = patched[r["file"]].replace(r["old"], r["new"], 1)

    import yaml
    entries = yaml.safe_load(patched["formal_math/formalization.yaml"])
    assert len(entries) == 46, f"Expected 46 entries, got {len(entries)}"
    # Verify all 379 YAML citations are now contiguous substrings!
    yaml_fails = 0
    for e in entries:
        for c in e.get("citations") or []:
            les, ln = c["cite"].split(":")
            if c["quote"] not in blog[les][int(ln) - 1]:
                yaml_fails += 1
                print("POST-PATCH YAML FAIL:", e["id"], c["cite"])
    # Verify all 294 Lean citations are now contiguous substrings!
    lean_fails = 0
    for lf in ["DynamicsAndAudit.lean", "OrderAndCenter.lean", "PenAndSegment.lean", "SignalsAndLevels.lean"]:
        rel = f"formal_math/Chan/Audit/Literal/{lf}"
        txt = patched.get(rel, (REPO / rel).read_text(encoding="utf-8"))
        for dm in re.finditer(r"/--(.*?)-/", txt, re.S):
            for qm in re.finditer(r"\[(\d{3}:\d+)\]「([^」]*)」", dm.group(1)):
                les, ln = qm.group(1).split(":")
                if qm.group(2) not in blog[les][int(ln) - 1]:
                    lean_fails += 1
                    print("POST-PATCH LEAN FAIL:", lf, qm.group(1))

    # Also verify HISTORY.md and YAML history_revision still match 35/35 after stripping backticks/bold!
    hist_map = {}
    for l in patched["formal_math/HISTORY.md"].splitlines():
        m = re.match(r"^- \*\*(B-\d+)\*\*（[^）]+）：(.*)$", l)
        if m:
            hist_map[m.group(1)] = m.group(2)
    hist_mismatch = []
    for e in entries:
        hr = e.get("history_revision")
        if hr is None:
            continue
        n1 = re.sub(r"`|\*\*", "", hr)
        n2 = re.sub(r"`|\*\*", "", hist_map[e["id"]])
        if n1 != n2:
            hist_mismatch.append((e["id"], n1[:80], n2[:80]))

    print(f"Validation PASSED! yaml_fails={yaml_fails}, lean_fails={lean_fails}, hist_norm_mismatch={len(hist_mismatch)}")
    if yaml_fails or lean_fails or hist_mismatch:
        print("MISMATCHES:", hist_mismatch)
        sys.exit(1)

    # Check if Lean files still compile after patched docstrings!
    import subprocess, tempfile
    lean_bin = Path.home() / ".elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
    with tempfile.TemporaryDirectory() as td:
        tdp = Path(td)
        for lf in ["DynamicsAndAudit.lean", "OrderAndCenter.lean", "PenAndSegment.lean", "SignalsAndLevels.lean"]:
            rel = f"formal_math/Chan/Audit/Literal/{lf}"
            if rel in patched:
                out_f = tdp / lf
                out_f.write_text(patched[rel], encoding="utf-8")
                res = subprocess.run([str(lean_bin), str(out_f)], capture_output=True, text=True)
                print(f"Lean compile patched {lf}: exit={res.returncode}")
                if res.returncode != 0:
                    print(res.stdout, res.stderr)
                    sys.exit(1)

    # Save validated metadata
    out_json = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-close-2323-audit/logs/replacements_validated.json")
    out_json.write_text(json.dumps(REPLACEMENTS, ensure_ascii=False, indent=2), encoding="utf-8")


if __name__ == "__main__":
    main()
