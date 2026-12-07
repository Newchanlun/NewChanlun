#!/usr/bin/env python3
"""在临时副本运行 #2336 发布检查器，复现 R1 假绿和应保留的正例。"""

from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[3]
BLOG = Path("docs/chanlun/text/blog")
HERE = Path("formal_math/sources/admit-tier2")
CHECKER = HERE / "check_tier2.py"
BATCH = HERE / "batch-0001.jsonl"
TIER1 = Path("formal_math/sources/admit/candidate/tier1_candidate.jsonl")
PIN = Path("formal_math/verification/gate11/admit_identity.pin")
SHA_PIN = PIN.with_name("pinned_admit.sha256")
EXPECTED = [("025", 284), ("029", 328), ("041", 259), ("052", 516),
            ("081", 110), ("081", 160), ("105", 518)]


def marker(kind, line, text):
    return {"kind": kind, "line": line, "text": text}


def update_marker(row, kind, **changes):
    row = deepcopy(row)
    item, = [m for m in row["context"]["markers"] if m["kind"] == kind]
    item.update(changes)
    return row


def excerpt(row, lesson, line, zone, first, last, markers, demand):
    path, = (ROOT / BLOG).glob(f"{lesson}-*.md")
    text = path.read_bytes().split(b"\n")[line - 1].decode("utf-8")
    quote = demand["quote"]
    start = text.index(quote)
    span = [start, start + len(quote)]
    return dict(row, lesson=lesson, line=line, zone=zone,
                context={"start_line": first, "end_line": last, "markers": markers},
                speaker_basis="只测试机检结构，不作为实际送审的归属说明。",
                quote_spans=[span], author_spans=[span],
                author_text_sha256=sha256(quote.encode("utf-8")).hexdigest(), demands=[demand])


def run_suite(root):
    results = []

    def run(name, rows, expected=0, diagnostic=None):
        raw = "".join(json.dumps(row, ensure_ascii=False) + "\n" for row in rows)
        (root / BATCH).write_bytes(raw.encode("utf-8"))
        result = subprocess.run([sys.executable, "-I", str(root / CHECKER)],
                                capture_output=True, encoding="utf-8")
        ok = result.returncode == expected and (diagnostic is None or diagnostic in result.stderr)
        output = (result.stderr or result.stdout).strip()
        print(f"{'相符' if ok else '失败'}：{name} rc={result.returncode}（预期 {expected}） {output}")
        results.append(ok)

    rows = [json.loads(line) for line in (ROOT / BATCH).read_bytes().split(b"\n")[:-1]]
    if [(r["lesson"], r["line"]) for r in rows] != EXPECTED:
        raise ValueError("首批不是约定的 R1 七条逐行通过子集")
    run("七条合批", rows)
    for row in rows:
        run(f"{row['lesson']}:{row['line']} 单条", [row])

    qa, split, touchnet = rows[:3]
    # R1 的 054:178 用真实 FM60A-028 引文及原帖锚点；只动送审单，不动原文。
    case_demand, = [d for d in rows[4]["demands"] if d["kind"] == "kernel_case"]
    demand = dict(case_demand, case_id="FM60A-028", cite_index=9,
                  statement_ids=["AS10"], quote="次级别离开，次级别返回不重回中枢。")
    old_round = [marker("author_byline", 158, "缠中说禅："), marker("date", 160, "2007-05-24 15:58:51"),
                 marker("questioner", 162, "雪狼"), marker("answer_separator", 168, "=="),
                 marker("next_boundary", 180, "缠中说禅：")]
    mixed = excerpt(qa, "054", 178, "qa", 158, 178, old_round, demand)
    run("054:178 早先分隔符不能掩盖问答同行", [mixed], 1, "问答同行")
    run("029:328 不能沿用问者内部的更早横隔",
        [update_marker(split, "answer_separator", line=322)], 1, "当前问答轮")
    run("041:259 问者的普通词不是分隔符",
        [update_marker(touchnet, "answer_separator", line=255, text="对不起")], 1, "问答分隔符")
    run("041:259 问者续文不能冒充当前问者起点",
        [update_marker(touchnet, "questioner", line=255, text="对不起")], 1, "当前问答轮")
    shrunk_start = deepcopy(touchnet)
    shrunk_start["context"]["start_line"] = 255
    for m in shrunk_start["context"]["markers"]:
        if m["kind"] in ("author_byline", "date"):
            m["kind"] = "corroboration"
        if m["kind"] == "questioner":
            m.update(line=255, text="对不起")
    run("R2：041:259 缩短申报窗口仍不能用续文 255 冒充问者起点", [shrunk_start], 1, "当前问答轮")
    shrunk_end = deepcopy(rows[4])
    shrunk_end["context"]["end_line"] = 110
    run("R2：081:110 不得将上下文末行从 116 中途截短至 110", [shrunk_end], 1, "完整覆盖至本单元末行（第 116 行）")

    # R2：031:738 同行续排读者帖头；测试真边界 738、越界 742、跨界借 734 收 740 问句、借 738 冒充独立帖、以及 744 合法同行问者。
    s720 = (ROOT / BLOG / "031-第31课.md").read_bytes().split(b"\n")[719].decode("utf-8")
    s738_head = (ROOT / BLOG / "031-第31课.md").read_bytes().split(b"\n")[737].decode("utf-8").split("[匿名]")[0].rstrip()
    m31 = [marker("author_byline", 720, s720),
           marker("date", 720, s720.split("：")[1]),
           marker("questioner", 722, "[匿名]"),
           marker("answer_separator", 734, "========"),
           marker("next_boundary", 738, s738_head)]
    good_736 = excerpt(qa, "031", 736, "qa", 720, 736, m31,
                       dict(qa["demands"][0], package="B-41", source_line=2389,
                            quote="周线中枢，首先要形成一个日线中枢，然后扩张开去，严格说，目前只是第一段里面的第三小段。"))
    run("R2：031:736 同行续排新帖 738 为正确下一边界", [good_736])
    run("R2：031:736 不得越过 738 指到 742",
        [update_marker(good_736, "next_boundary", line=742, text="========")], 1, "首个边界（第 738 行）")
    bad_740 = excerpt(qa, "031", 740, "qa", 720, 740,
                      m31[:-1] + [marker("next_boundary", 742, "========")],
                      dict(qa["demands"][0], quote="先有蛋还是先有鸡的矛盾"))
    run("R2：031:740 不得跨越 738 沿用 734 收录读者提问", [bad_740], 1, "较近的帖头")
    bad_740_interlude = excerpt(qa, "031", 740, "interlude", 738, 740,
                                [marker("post_header", 738, s738_head),
                                 marker("date", 738, s738_head.split("：")[1]),
                                 marker("author_byline", 738, s738_head),
                                 marker("next_boundary", 742, "========")],
                                dict(qa["demands"][0], quote="先有蛋还是先有鸡的矛盾"))
    run("R2：031:740 不得以 738 冒充独立帖绕过同行读者头", [bad_740_interlude], 1, "独立帖日期")
    s746_head = (ROOT / BLOG / "031-第31课.md").read_bytes().split(b"\n")[745].decode("utf-8")[:len(s738_head)]
    good_744 = excerpt(qa, "031", 744, "qa", 738, 744,
                       [marker("author_byline", 738, s738_head),
                        marker("date", 738, s738_head.split("：")[1]),
                        marker("questioner", 738, "[匿名]\xa0中间体"),
                        marker("answer_separator", 742, "========"),
                        marker("next_boundary", 746, s746_head)],
                       dict(qa["demands"][0], quote="如果是不形成中枢的，那就不会出现任何的背弛"))
    run("R2：031:744 合法接受 738 同行署名与读者头并止于 746", [good_744])
    run("R2：031:744 不得以 738 行首作者署名冒充同行问者",
        [update_marker(good_744, "questioner", text="缠中说禅")], 1, "questioner")

    # R3：三类原语料边界反例与正例（039 带冒号读者署名、034/044/046 署名与时间戳冒充问者、022 答后时间不误切标题）。
    def blog_line(lesson, num):
        p, = (ROOT / BLOG).glob(f"{lesson}-*.md")
        return p.read_bytes().split(b"\n")[num - 1].decode("utf-8")

    r39_169 = excerpt(qa, "039", 169, "qa", 159, 169,
                      [marker("author_byline", 159, "缠中说禅："),
                       marker("date", 161, "2007-03-23 15:53:51"),
                       marker("questioner", 163, "[匿名]"),
                       marker("answer_separator", 167, "=="),
                       marker("next_boundary", 171, "新浪网友：")],
                      dict(qa["demands"][0], quote="先下，再见。"))
    run("R3：039:169 应在带冒号读者署名 171 闭合", [r39_169])
    r39_overrun = update_marker(r39_169, "next_boundary", line=195, text=blog_line("039", 195))
    r39_overrun["context"]["end_line"] = 193
    run("R3：039:169 不得越过 171 延至 195", [r39_overrun], 1, "首个边界（第 171 行）")
    r39_175 = excerpt(qa, "039", 175, "qa", 159, 189,
                      [marker("author_byline", 159, "缠中说禅："),
                       marker("questioner", 163, "[匿名]"),
                       marker("answer_separator", 167, "=="),
                       marker("next_boundary", 191, "大盘：")],
                      dict(qa["demands"][0], quote="找到一个旧帖"))
    run("R3：039:175 即使把下界改为 191 仍不得跨越 171 把读者话归入上一轮答语", [r39_175], 1, "当前问答轮")
    r39_175_skip = update_marker(r39_175, "next_boundary", line=195, text=blog_line("039", 195))
    r39_175_skip["context"]["end_line"] = 193
    run("R3：039:175 跨过 191 大盘：指到 195 也必须拒收", [r39_175_skip], 1, "首个边界（第 191 行）")

    r34_68 = excerpt(qa, "034", 68, "qa", 60, 68,
                     [marker("author_byline", 60, "缠中说禅："),
                      marker("date", 62, blog_line("034", 62)),
                      marker("questioner", 60, "缠中说禅"),
                      marker("answer_separator", 68, "=="),
                      marker("next_boundary", 70, blog_line("034", 70).split("\xa0")[0])],
                     dict(qa["demands"][0], quote="对不起，有一个笔误，是2858"))
    run("R3：034:68 不得以作者帖头 60 冒充问者", [r34_68], 1, "作者帖头")
    run("R3：034:68 不得以单独时间戳 62 冒充问者",
        [update_marker(r34_68, "questioner", line=62, text=blog_line("034", 62))], 1, "时间戳")

    r44_278 = excerpt(qa, "044", 278, "qa", 266, 278,
                      [marker("author_byline", 266, "缠中说禅："),
                       marker("date", 270, "2007-04-11\xa015:50:15"),
                       marker("questioner", 268, blog_line("044", 268)),
                       marker("answer_separator", 278, "=="),
                       marker("next_boundary", 280, "缠中说禅：")],
                      dict(qa["demands"][0], quote="对不起，问题太多，没看到。"))
    run("R3：044:278 合法接受 268 缺左括号的匿名读者起点", [r44_278])
    run("R3：044:278 不得以续文 276 冒充问者",
        [update_marker(r44_278, "questioner", line=276, text="妹妹别不理我")], 1, "当前问答轮")
    run("R3：044:278 不得以作者署名 266 冒充问者",
        [update_marker(r44_278, "questioner", line=266, text="缠中说禅")], 1, "作者帖头")

    r46_130 = excerpt(qa, "046", 130, "qa", 124, 130,
                      [marker("body_boundary", 36, "每日解盘(2007-04-18 15:38:33)"),
                       marker("author_byline", 124, "缠中说禅："),
                       marker("date", 126, "2007-04-18 16:01:15"),
                       marker("questioner", 126, "[匿名] 新浪网友"),
                       marker("answer_separator", 130, "=="),
                       marker("next_boundary", 132, blog_line("046", 132))],
                      dict(qa["demands"][0], quote="这翻倍了，第一批都是元旦前说的"))
    run("R4：046:130 应在新提问 132 处收尾", [r46_130])
    r46_130_overrun = update_marker(r46_130, "next_boundary", line=134, text="==")
    r46_130_overrun["context"]["end_line"] = 132
    run("R4：046:130 不得把新提问 132 并入旧答语窗口", [r46_130_overrun], 1, "首个边界（第 132 行）")
    r46_132_bad = excerpt(qa, "046", 132, "qa", 124, 132,
                          [marker("body_boundary", 36, "每日解盘(2007-04-18 15:38:33)"),
                           marker("author_byline", 124, "缠中说禅："),
                           marker("questioner", 126, "[匿名] 新浪网友"),
                           marker("answer_separator", 130, "=="),
                           marker("next_boundary", 134, "==")],
                          dict(qa["demands"][0], quote="缠主，现在还可以买000778吗？"))
    run("R4：046:132 不得把读者新提问摘作旧轮作者答语", [r46_132_bad], 1, "当前问答轮")
    r46_134_ok = excerpt(qa, "046", 134, "qa", 124, 134,
                         [marker("body_boundary", 36, "每日解盘(2007-04-18 15:38:33)"),
                          marker("author_byline", 124, "缠中说禅："),
                          marker("questioner", 132, blog_line("046", 132)),
                          marker("answer_separator", 134, "=="),
                          marker("next_boundary", 136, blog_line("046", 136).split("[匿名]")[0].rstrip())],
                         dict(qa["demands"][0], quote="本ID只建议在买点买股票。"))
    run("R4：046:134 合法以 132 为新一轮问者并止于 136", [r46_134_ok])
    run("R4：046:134 不得沿用前轮 126 读者冒充本轮问者",
        [update_marker(r46_134_ok, "questioner", line=126, text="[匿名] 新浪网友")], 1, "当前问答轮")
    run("R3：046:130 不得以 126 行首时间戳冒充问者",
        [update_marker(r46_130, "questioner", line=126, text="2007-04-18 16:01:15")], 1, "questioner")
    run("R3：046:130 不得以 124 作者署名冒充问者",
        [update_marker(r46_130, "questioner", line=124, text="缠中说禅")], 1, "作者帖头")

    # R4：087:164 日期后先放配图的独立帖标题，上下午两帖必须分开。
    def post87(target, header, end, nb):
        quote = blog_line("087", target).split("。")[0] + "。"
        nb_text = "EOF" if nb > 194 else blog_line("087", nb).strip()
        return excerpt(qa, "087", target, "commentary", header, end,
                       [marker("post_header", header, blog_line("087", header)),
                        marker("date", header + 2, blog_line("087", header + 2)),
                        marker("corroboration", 174, "本ID"),
                        marker("next_boundary", nb, nb_text)],
                       dict(qa["demands"][0], quote=quote))
    run("R4：087:160 上午帖应在下午带图帖 164 前收尾", [post87(160, 138, 162, 164)])
    run("R4：087:160 不得跨过 164 延至 EOF", [post87(160, 138, 194, 195)], 1, "首个边界（第 164 行）")
    run("R4：087:170 下午帖合法锚定 164 标题与 166 日期", [post87(170, 164, 194, 195)])
    run("R4：087:170 不得改绑上午帖 138 标题", [post87(170, 138, 194, 195)], 1, "较近的帖头")

    # R5：009:636 答语后紧跟日期和配图不判为新标题；023:1114 本轮新读者重置问答状态，转帖内横线不作新问者。
    r09_636 = excerpt(qa, "009", 636, "qa", 630, 642,
                      [marker("corroboration", 342, "缠中说禅"),
                       marker("date", 630, "2006-11-23 19:30:47"),
                       marker("questioner", 630, blog_line("009", 630)),
                       marker("answer_separator", 634, blog_line("009", 634)),
                       marker("next_boundary", 644, blog_line("009", 644))],
                      dict(qa["demands"][0], quote=blog_line("009", 636)))
    run("R5：009:636 答语后紧跟日期和配图仍属本轮答语", [r09_636])
    r23_1114 = excerpt(qa, "023", 1114, "qa", 1096, 1118,
                       [marker("corroboration", 1046, "缠中说禅"),
                        marker("date", 1096, "2007-01-16 21:49:29"),
                        marker("questioner", 1096, blog_line("023", 1096)),
                        marker("answer_separator", 1112, blog_line("023", 1112)),
                        marker("next_boundary", 1120, blog_line("023", 1120))],
                       dict(qa["demands"][0], quote=blog_line("023", 1114)))
    run("R5：023:1114 合法从真正问者 1096 起读（转帖末行 1110 不作新问者）", [r23_1114])
    r23_bad = update_marker(r23_1114, "questioner", line=1110, text=blog_line("023", 1110))
    r23_bad = update_marker(r23_bad, "date", line=1116, text="(2007-01-16 22:09:27)")
    r23_bad["context"]["start_line"] = 1110
    run("R5：023:1114 不得以转帖末行 1110 冒充问者起点", [r23_bad], 1, "当前问答轮")
    r67_206_bad = excerpt(qa, "067", 206, "commentary", 206, 220,
                          [marker("post_header", 206, blog_line("067", 206)),
                           marker("date", 208, blog_line("067", 208)),
                           marker("corroboration", 206, "特征序列"),
                           marker("next_boundary", 222, "每日解盘(2007-08-01 15:33:01)")],
                          dict(qa["demands"][0], quote="特征序列和实际走势是相反的。"))
    run("R5：067:206 答语带日期和双配图不得判为独立帖标题", [r67_206_bad], 1, "问答同行")

    # R6/R7：合并边界/明确读者不得混入解盘、带标签的同行/分行帖头必须切帖、问者转引旧答不触发答语态。
    r47_76_nb80 = excerpt(qa, "047", 76, "commentary", 62, 78,
                          [marker("post_header", 62, "每日解盘"),
                           marker("date", 62, "(2007-04-23 15:19:01)"),
                           marker("corroboration", 80, "缠中说禅："),
                           marker("next_boundary", 80, "缠中说禅：")],
                          dict(qa["demands"][0], quote="ＭＭ给调整定的时间是三天？为什么"))
    run("R6：047:76 读者问题不得挂在 62 解盘下（下界 80）", [r47_76_nb80], 1, "较近的帖头或区段起点")
    r47_76_nb78 = excerpt(qa, "047", 76, "commentary", 62, 76,
                          [marker("post_header", 62, "每日解盘"),
                           marker("date", 62, "(2007-04-23 15:19:01)"),
                           marker("corroboration", 80, "缠中说禅："),
                           marker("next_boundary", 78, blog_line("047", 78))],
                          dict(qa["demands"][0], quote="ＭＭ给调整定的时间是三天？为什么"))
    run("R6：047:76 即使对齐下界 78 仍不得把合并边界行作解盘", [r47_76_nb78], 1, "较近的帖头或区段起点")
    r48_76_bad = excerpt(qa, "048", 76, "commentary", 64, 78,
                         [marker("post_header", 64, "每日解盘"),
                          marker("date", 64, "(2007-04-25 15:25:17)"),
                          marker("corroboration", 66, "本ID"),
                          marker("next_boundary", 80, "==")],
                         dict(qa["demands"][0], quote="禅MM，有个问题困扰我很久了："))
    run("R6：048:76 股虱提问不得跨过 74 合并读者头归入 64 解盘", [r48_76_bad], 1, "较近的帖头或区段起点")
    r48_80_bad = excerpt(qa, "048", 80, "qa", 74, 80,
                         [marker("corroboration", 66, "本ID"),
                          marker("questioner", 74, "[匿名]\xa0股虱"),
                          marker("answer_separator", 80, "=="),
                          marker("next_boundary", 82, "==")],
                         dict(qa["demands"][0], quote="在该级别不背驰"))
    run("R7：048:80 含合并换轮边界的原行不得直接进入作者区间", [r48_80_bad], 1, "较近的帖头或区段起点")
    r25_80_bad = excerpt(qa, "025", 80, "commentary", 74, 84,
                         [marker("post_header", 74, "每日解盘"),
                          marker("date", 74, "(2007-01-24 15:40:48)"),
                          marker("corroboration", 76, "摇头丸"),
                          marker("next_boundary", 86, "缠中说禅：2007-01-24 16:03:11")],
                         dict(qa["demands"][0], quote="今天的药不用说了，大家都看到了"))
    run("R7：025:80 裸时间戳读者留言不得混入 74 每日解盘（下界 86）", [r25_80_bad], 1, "首个边界（第 82 行）")
    r25_80_nb82 = excerpt(qa, "025", 80, "commentary", 74, 80,
                          [marker("post_header", 74, "每日解盘"),
                           marker("date", 74, "(2007-01-24 15:40:48)"),
                           marker("corroboration", 76, "摇头丸"),
                           marker("next_boundary", 82, blog_line("025", 82))],
                          dict(qa["demands"][0], quote="今天的药不用说了，大家都看到了"))
    run("R7：025:80 即使对齐下界 82 仍不得跨过 78 裸时间戳混入解盘", [r25_80_nb82], 1, "可见问答轮或合并边界")

    r105_468_old = excerpt(qa, "105", 468, "commentary", 458, 472,
                           [marker("post_header", 458, blog_line("105", 458)),
                            marker("date", 460, blog_line("105", 460)),
                            marker("corroboration", 472, "说阉割吧"),
                            marker("next_boundary", 474, blog_line("105", 474))],
                           dict(qa["demands"][0], quote="中线已经进入6124点下来大调整的最后阶段"))
    run("R6：105:468 不得跨过 466 带标签同行帖头借用 458 旧帖", [r105_468_old], 1, "较近的帖头")
    r105_468_ok = excerpt(qa, "105", 468, "commentary", 466, 472,
                          [marker("post_header", 466, "阉割"),
                           marker("date", 466, "(2008-06-23 18:52:18)"),
                           marker("corroboration", 472, "说阉割吧"),
                           marker("next_boundary", 474, blog_line("105", 474))],
                          dict(qa["demands"][0], quote="中线已经进入6124点下来大调整的最后阶段"))
    run("R6：105:468 合法绑定 466 带标签同行帖头与 6 月 23 日期", [r105_468_ok])
    r105_464_ok = excerpt(qa, "105", 464, "commentary", 458, 464,
                          [marker("post_header", 458, blog_line("105", 458)),
                           marker("date", 460, blog_line("105", 460)),
                           marker("corroboration", 464, "本ID"),
                           marker("next_boundary", 466, blog_line("105", 466))],
                          dict(qa["demands"][0], quote="操作是一种精细的活"))
    run("R6：105:464 应在 466 带标签新帖前收尾", [r105_464_ok])
    r105_464_over = excerpt(qa, "105", 464, "commentary", 458, 472,
                            [marker("post_header", 458, blog_line("105", 458)),
                             marker("date", 460, blog_line("105", 460)),
                             marker("corroboration", 464, "本ID"),
                             marker("next_boundary", 474, blog_line("105", 474))],
                            dict(qa["demands"][0], quote="操作是一种精细的活"))
    run("R6：105:464 不得跨过 466 延至 474", [r105_464_over], 1, "首个边界（第 466 行）")
    r105_178_ok = excerpt(qa, "105", 178, "commentary", 174, 190,
                          [marker("post_header", 174, blog_line("105", 174)),
                           marker("date", 176, "(2008-04-22 18:20:45)"),
                           marker("corroboration", 176, "缠中说禅"),
                           marker("next_boundary", 192, blog_line("105", 192))],
                          dict(qa["demands"][0], quote="3085点的突破确认了分型的成立"))
    run("R7：105:178 合法绑定 174 分行标题与 176 带标签日期行", [r105_178_ok])

    r44_234_ok = excerpt(qa, "044", 234, "qa", 223, 234,
                         [marker("author_byline", 223, "缠中说禅："),
                          marker("date", 225, blog_line("044", 225)),
                          marker("questioner", 227, blog_line("044", 227)),
                          marker("answer_separator", 234, "=="),
                          marker("next_boundary", 236, "缠中说禅：")],
                         dict(qa["demands"][0], package="B-15", source_line=1078,
                              quote="创新高或新低才有背驰或盘整背驰的可能。"))
    run("R6：044:234 合法绑定真问者 227（229 转引旧答不触发答语态）", [r44_234_ok])
    run("R6：044:234 不得以追问横线行 232 顶替真问者 227",
        [update_marker(r44_234_ok, "questioner", line=232, text=blog_line("044", 232))], 1, "当前问答轮")
    r44_234_trunc = excerpt(qa, "044", 234, "qa", 232, 234,
                            [marker("corroboration", 223, "缠中说禅："),
                             marker("questioner", 232, blog_line("044", 232)),
                             marker("answer_separator", 234, "=="),
                             marker("next_boundary", 236, "缠中说禅：")],
                            dict(qa["demands"][0], package="B-15", source_line=1078,
                                 quote="创新高或新低才有背驰或盘整背驰的可能。"))
    run("R6：044:234 缩短窗口到 232 仍不得截掉 227 问者署名", [r44_234_trunc], 1, "当前问答轮")
    r81_366_src = (ROOT / BLOG / "081-第81课.md").read_text(encoding="utf-8").splitlines()
    r67_206_src = (ROOT / BLOG / "067-第67课.md").read_text(encoding="utf-8").splitlines()
    import importlib.util
    spec = importlib.util.spec_from_file_location("check_tier2_under_test", root / CHECKER)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    for label, ok in [
        ("R5：067:206 post_head 必须为 False（答语附图不作新帖）", mod.post_head(r67_206_src, 206) is False),
        ("R7：081:366 缠中说禅技术基地 reader_head 必须为 True", mod.reader_head(r81_366_src, 366) is True),
        ("R7：081:364 的 next_boundary 必须止于 366 缠中说禅技术基地",
         mod.next_boundary(r81_366_src, 364) == (366, blog_line("081", 366))),
        ("R8：048:90 带收尾时间的长答语 post_head 必须为 False",
         mod.post_head((ROOT / BLOG / "048-第48课.md").read_text(encoding="utf-8").splitlines(), 90) is False),
        ("R8：008:58 后的无头分隔横线 60 必须为 next_boundary",
         mod.next_boundary((ROOT / BLOG / "008-第8课.md").read_text(encoding="utf-8").splitlines(), 56)[0] == 60),
        ("R9：025:88 与 025:86 不同秒不得视为 repeated_post_stamp_line",
         mod.repeated_post_stamp_line((ROOT / BLOG / "025-第25课.md").read_text(encoding="utf-8").splitlines(), 88) is False),
    ]:
        results.append(ok)
        print(f"{'相符' if ok else '失败'}：{label}")

    # R7/R8 统一边界回归：067 B-6、025:76 对称收尾、035:52 空格时间帖头、055:46 带图同秒正文与前导时间扣除、105:176 元数据拒绝、048:62 合并行尾问者。
    r67_192_bad = excerpt(qa, "067", 192, "qa", 146, 192,
                          [marker("corroboration", 142, "缠中说禅："),
                           marker("questioner", 146, blog_line("067", 146)),
                           marker("answer_separator", 168, "=="),
                           marker("next_boundary", 194, "==")],
                          dict(qa["demands"][0], quote="1120那里好像构不成一笔"))
    run("R7：067:192 石头叁提问不得跨 172/186 收作旧答语", [r67_192_bad], 1, "较近的帖头或区段起点")
    b6_quote = "还是没搞清楚，这里是第一种情况，不存在特征序列的缺口，这种情况，任何三笔其实都构成对前面线段的破坏。"
    r67_194_ok = excerpt(qa, "067", 194, "qa", 188, 196,
                         [marker("corroboration", 142, "缠中说禅："),
                          marker("date", 190, "2007-08-16\xa016:45:56"),
                          marker("questioner", 188, blog_line("067", 188)),
                          marker("answer_separator", 194, "=="),
                          marker("next_boundary", 198, blog_line("067", 198))],
                         dict(qa["demands"][0], package="B-6", source_line=431, quote=b6_quote))
    run("R7：067:194 B-6 合法绑定当轮问者 188 石头叁", [r67_194_ok])
    r67_194_old = excerpt(qa, "067", 194, "qa", 146, 196,
                          [marker("corroboration", 142, "缠中说禅："),
                           marker("questioner", 146, blog_line("067", 146)),
                           marker("answer_separator", 194, "=="),
                           marker("next_boundary", 198, blog_line("067", 198))],
                          dict(qa["demands"][0], package="B-6", source_line=431, quote=b6_quote))
    run("R7：067:194 B-6 不得跨 186 改绑三天前 146 深潜江湖", [r67_194_old], 1, "较近的帖头或区段起点")

    r25_76_ok = excerpt(qa, "025", 76, "commentary", 74, 76,
                        [marker("post_header", 74, "每日解盘"),
                         marker("date", 74, "(2007-01-24 15:40:48)"),
                         marker("corroboration", 70, "本ID"),
                         marker("next_boundary", 78, blog_line("025", 78))],
                        dict(qa["demands"][0], quote="特别好玩，刚上来看到有人这样写："))
    run("R7：025:76 解盘应在 78 裸时间戳读者留言前闭合", [r25_76_ok])
    r25_76_over = excerpt(qa, "025", 76, "commentary", 74, 84,
                          [marker("post_header", 74, "每日解盘"),
                           marker("date", 74, "(2007-01-24 15:40:48)"),
                           marker("corroboration", 70, "本ID"),
                           marker("next_boundary", 86, "缠中说禅：2007-01-24 16:03:11")],
                          dict(qa["demands"][0], quote="特别好玩，刚上来看到有人这样写："))
    run("R7：025:76 不得吞并 78–84 读者留言延至 86", [r25_76_over], 1, "首个边界（第 78 行）")

    r105_176_date = excerpt(qa, "105", 176, "commentary", 174, 190,
                            [marker("post_header", 174, blog_line("105", 174)),
                             marker("date", 176, "(2008-04-22 18:20:45)"),
                             marker("corroboration", 176, "缠中说禅"),
                             marker("next_boundary", 192, blog_line("105", 192))],
                            dict(qa["demands"][0], quote="(2008-04-22 18:20:45)"))
    run("R7：105:176 独立日期行不得收作作者原话", [r105_176_date], 1, "独立日期或元数据行")
    r105_176_meta = excerpt(qa, "105", 176, "commentary", 174, 190,
                            [marker("post_header", 174, blog_line("105", 174)),
                             marker("date", 176, "(2008-04-22 18:20:45)"),
                             marker("corroboration", 176, "缠中说禅"),
                             marker("next_boundary", 192, blog_line("105", 192))],
                            dict(qa["demands"][0], quote="股票分类：时政经济"))
    run("R7：105:176 分类标签元数据不得收作作者原话", [r105_176_meta], 1, "独立日期或元数据行")
    r105_370_ok = excerpt(qa, "105", 370, "commentary", 366, 402,
                          [marker("post_header", 366, blog_line("105", 366)),
                           marker("date", 368, "(2008-06-10 22:23:19)"),
                           marker("corroboration", 370, "本ID"),
                           marker("next_boundary", 404, blog_line("105", 404))],
                          dict(qa["demands"][0], quote="现在可能出现的情况"))
    run("R7：105:370 分行带标签新帖合法通过", [r105_370_ok])

    r48_62_ok = excerpt(qa, "048", 62, "qa", 58, 62,
                        [marker("questioner", 58, "[匿名]\xa0你的样子"),
                         marker("date", 60, "2007-04-24 21:39:37"),
                         marker("answer_separator", 62, "=="),
                         marker("corroboration", 66, "本ID"),
                         marker("next_boundary", 64, blog_line("048", 64))],
                        dict(qa["demands"][0], quote="其实有效跌破与否与有没有第三类卖点是一个意思"))
    run("R7：048:62 合法绑定 58 合并行尾问者", [r48_62_ok])
    r48_62_old = excerpt(qa, "048", 62, "qa", 52, 62,
                         [marker("questioner", 52, "[匿名]\xa0技术学习ing"),
                          marker("answer_separator", 62, "=="),
                          marker("corroboration", 66, "本ID"),
                          marker("next_boundary", 64, blog_line("048", 64))],
                         dict(qa["demands"][0], quote="其实有效跌破与否与有没有第三类卖点是一个意思"))
    run("R7：048:62 不得跨 58 回退 52 旧问者", [r48_62_old], 1, "较近的帖头或区段起点")

    r55_34_ok = excerpt(qa, "055", 34, "commentary", 32, 40,
                        [marker("post_header", 32, "每日解盘"),
                         marker("date", 32, "（2007-05-28 15:37:32）"),
                         marker("corroboration", 38, "本ID"),
                         marker("next_boundary", 42, blog_line("055", 42))],
                        dict(qa["demands"][0], quote="周末没什么消息"))
    run("R7：055:34 无图同帖同秒重复时间后正文合法通过", [r55_34_ok])
    r55_46_ok = excerpt(qa, "055", 46, "commentary", 42, 56,
                        [marker("post_header", 42, "每日解盘"),
                         marker("date", 42, "（2007-05-29 15:31:36）"),
                         marker("corroboration", 48, "本ID"),
                         marker("next_boundary", 57, "EOF")],
                        dict(qa["demands"][0], quote="离月线收盘还有两天"))
    run("R7：055:46 隔配图同帖同秒重复时间后正文合法通过", [r55_46_ok])
    r55_46_ts = excerpt(qa, "055", 46, "commentary", 42, 56,
                        [marker("post_header", 42, "每日解盘"),
                         marker("date", 42, "（2007-05-29 15:31:36）"),
                         marker("corroboration", 48, "本ID"),
                         marker("next_boundary", 57, "EOF")],
                        dict(qa["demands"][0], quote="2007-05-29 15:31:36"))
    run("R8：055:46 行首重复时间戳不得收入作者区间", [r55_46_ts], 1, "排除文字重叠")
    r55_48_ok = excerpt(qa, "055", 48, "commentary", 42, 56,
                        [marker("post_header", 42, "每日解盘"),
                         marker("date", 42, "（2007-05-29 15:31:36）"),
                         marker("corroboration", 50, "本ID"),
                         marker("next_boundary", 57, "EOF")],
                        dict(qa["demands"][0], quote="本ID的剧本是3之3"))
    run("R7：055:48 隔配图同帖后续正文合法通过", [r55_48_ok])

    r35_46_ok = excerpt(qa, "035", 46, "commentary", 44, 50,
                        [marker("post_header", 44, "每日解盘"),
                         marker("date", 44, "(2007-03-09 11:51:34)"),
                         marker("corroboration", 46, "本ID必须参加"),
                         marker("next_boundary", 52, blog_line("035", 52))],
                        dict(qa["demands"][0], quote="先把帖子放上来"))
    run("R7：035:46 三月九日解盘应在 52 含空格时间解盘前闭合", [r35_46_ok])
    r35_46_over = excerpt(qa, "035", 46, "commentary", 44, 66,
                          [marker("post_header", 44, "每日解盘"),
                           marker("date", 44, "(2007-03-09 11:51:34)"),
                           marker("corroboration", 46, "本ID必须参加"),
                           marker("next_boundary", 68, blog_line("035", 68))],
                          dict(qa["demands"][0], quote="先把帖子放上来"))
    run("R7：035:46 不得跨过 52 三月十二日解盘延至 68", [r35_46_over], 1, "首个边界（第 52 行）")

    # R8/R9：无头横隔双向截断（009:714）与编辑回执元数据排除（021:92、023:28）。
    def qa09(target, ask, sep, end, nb, quote, dt=None):
        marks = [marker("corroboration", 720, "本ID对套牢者的问题总要优先回答"),
                 marker("questioner", ask, blog_line("009", ask)),
                 marker("answer_separator", sep, blog_line("009", sep)),
                 marker("next_boundary", nb, blog_line("009", nb))]
        if dt is not None:
            marks.append(marker("date", dt[0], dt[1]))
        return excerpt(qa, "009", target, "qa", ask, end, marks,
                       dict(qa["demands"][0], quote=quote))
    run("R8：009:710 酸辣粉轮应在 714 无头横隔前收尾",
        [qa09(710, 704, 708, 712, 714, "首先不用考虑顶的问题", (712, "(2006-11-23 21:51:08)"))])
    run("R8：009:716 新读者求助不得跨 714 沿用 704/708 冒作作者答语",
        [qa09(716, 704, 708, 716, 718, "希望楼主帮我分析我该如何运作尽量减少亏损")], 1, "较近的帖头或区段起点")
    run("R8：009:720 合法从 714 后本轮首问句 716 起读",
        [qa09(720, 716, 718, 728, 730, "本ID对套牢者的问题总要优先回答")])
    run("R8：009:720 不得跨 714 回退借用旧问者 704",
        [qa09(720, 704, 718, 728, 730, "本ID对套牢者的问题总要优先回答")], 1, "较近的帖头或区段起点")

    r21_92_bad = excerpt(qa, "021", 92, "commentary", 92, 96,
                         [marker("post_header", 92, "每日解盘"),
                          marker("date", 92, "（2007-01-09 15:13:32\xa0）"),
                          marker("author_byline", 94, "缠中说禅："),
                          marker("next_boundary", 98, "缠中说禅：")],
                         dict(qa["demands"][0], quote="本帖最后由 旁观者"))
    run("R8：021:92 旁观者编辑回执后缀不得收入作者原话", [r21_92_bad], 1, "仅可扣除同行解盘")
    r23_28_bad = excerpt(qa, "023", 28, "commentary", 26, 28,
                         [marker("post_header", 26, "每日解盘"),
                          marker("date", 26, "(2007-01-15 16:08:06 )"),
                          marker("corroboration", 30, "缠中说禅："),
                          marker("next_boundary", 30, "缠中说禅：2007-01-14 15:16:32")],
                         dict(qa["demands"][0], quote="本帖最后由 旁观者"))
    run("R9：023:28 独立旁观者编辑回执行不得收入作者原话", [r23_28_bad], 1, "编者编辑回执行")

    # R9/R10：回溯未命中边界不得误放无问者图解（067:100）、答后独立横线后的读者追问（026:525/527、031:732）、独立分类/标签元数据行（081:102、086:90 等）。
    r67_100_bad = excerpt(qa, "067", 100, "qa", 96, 100,
                          [marker("questioner", 96, blog_line("067", 96)),
                           marker("answer_separator", 98, blog_line("067", 98)),
                           marker("corroboration", 92, "仅把缠师在8月13日在博后的答复附上"),
                           marker("next_boundary", 102, blog_line("067", 102))],
                          dict(qa["demands"][0], quote="第一种情况（标准的第１种情况）"))
    run("R9：067:100 回溯未命中真实横隔时不得把图解标题 96 当问者", [r67_100_bad], 1, "当前问答轮")

    for target, q in [(525, "2）您说没有趋势没有背离"), (527, "今日在低位买了点格力电器")]:
        r26_bad = excerpt(qa, "026", target, "qa", 511, 527,
                          [marker("author_byline", 511, "缠中说禅"),
                           marker("questioner", 513, "[匿名]\xa0小丸子"),
                           marker("answer_separator", 519, "========"),
                           marker("next_boundary", 529, "========")],
                          dict(qa["demands"][0], quote=q))
        run(f"R9：026:{target} 答后独立横线 523 后的读者追问不得归入 519 旧答语", [r26_bad], 1, "当前问答轮")
    r26_521_ok = excerpt(qa, "026", 521, "qa", 511, 521,
                         [marker("author_byline", 511, "缠中说禅"),
                          marker("date", 513, "2007-02-01\xa021:50:29"),
                          marker("questioner", 513, "[匿名]\xa0小丸子"),
                          marker("answer_separator", 519, "========"),
                          marker("next_boundary", 523, blog_line("026", 523))],
                         dict(qa["demands"][0], quote="回抽0轴说的当然是黄白线"))
    run("R10：026:521 首答应在答后独立横线 523 前闭合", [r26_521_ok])

    r31_732_bad = excerpt(qa, "031", 732, "qa", 720, 732,
                          [marker("author_byline", 720, "缠中说禅"),
                           marker("questioner", 722, "[匿名]\xa0缠文观止"),
                           marker("answer_separator", 724, "========"),
                           marker("next_boundary", 734, "========")],
                          dict(qa["demands"][0], quote="124－206第一段，不是5分钟下跌趋势吗"))
    run("R9：031:732 答后独立横线 728 后的读者追问不得归入 724 旧答语", [r31_732_bad], 1, "当前问答轮")
    r31_736_ok = excerpt(qa, "031", 736, "qa", 720, 736,
                         [marker("author_byline", 720, "缠中说禅"),
                          marker("date", 720, "2007-02-27\xa017:18:33"),
                          marker("questioner", 722, "[匿名]\xa0缠文观止"),
                          marker("answer_separator", 734, "========"),
                          marker("next_boundary", 738, blog_line("031", 738).split("[匿名]")[0].rstrip())],
                         dict(qa["demands"][0], quote="你说的对，上面说的不太严谨"))
    run("R9：031:736 换用当轮分隔 734 合法通过", [r31_736_ok])

    r81_102_bad = excerpt(qa, "081", 102, "interlude", 100, 116,
                          [marker("post_header", 100, "忽闻台风可休市，聊赋七律说《风灾》"),
                           marker("date", 100, "(2007-09-18 22:53:57)"),
                           marker("author_byline", 102, "缠中说禅"),
                           marker("next_boundary", 118, blog_line("081", 118))],
                          dict(qa["demands"][0], quote="分类：诗词曲赋"))
    run("R9：081:102 独立分类元数据行不得收入作者原话", [r81_102_bad], 1, "独立标签或分类元数据行")
    r86_90_bad = excerpt(qa, "086", 90, "commentary", 86, 118,
                         [marker("post_header", 86, blog_line("086", 86)),
                          marker("date", 88, blog_line("086", 88)),
                          marker("author_byline", 90, "缠中说禅"),
                          marker("next_boundary", 120, blog_line("086", 120))],
                         dict(qa["demands"][0], quote="标签：证券/理财"))
    run("R9：086:90 独立标签元数据行不得收入作者原话", [r86_90_bad], 1, "独立标签或分类元数据行")
    r86_94_ok = excerpt(qa, "086", 94, "commentary", 86, 118,
                        [marker("post_header", 86, blog_line("086", 86)),
                         marker("date", 88, blog_line("086", 88)),
                         marker("author_byline", 90, "缠中说禅"),
                         marker("next_boundary", 120, blog_line("086", 120))],
                        dict(qa["demands"][0], quote="宏观调控"))
    run("R9：086:94 同帖正文合法通过", [r86_94_ok])

    # R10/R11：独立编者注/娇注行（含「娇：」「【注：」「娇加注：」「加注：」「备注：」「改：」）、图片标记行与纯编者分区标题（同时作可见区界）不得收入作者原话；同帖真正文对照通过。
    r72_corr = next(j for j in range(1, 80) if "缠中说禅" in blog_line("072", j))
    r72_marks = [marker("post_header", 82, blog_line("072", 82)),
                 marker("date", 84, blog_line("072", 84)),
                 marker("corroboration", r72_corr, "缠中说禅"),
                 marker("next_boundary", 110, blog_line("072", 110))]
    r72_102_bad = excerpt(qa, "072", 102, "commentary", 82, 108, r72_marks,
                          dict(qa["demands"][0], quote="非禅师解盘内容"))
    run("R10：072:102 独立编者注行不得收入作者原话", [r72_102_bad], 1, "编者注或旁观者注行")
    r72_104_bad = excerpt(qa, "072", 104, "commentary", 82, 108, r72_marks,
                          dict(qa["demands"][0], quote="![缠论第72课"))
    run("R10：072:104 图片标记行不得收入作者原话", [r72_104_bad], 1, "图片标记或纯横隔行")
    r72_marks_swallow = [marker("post_header", 82, blog_line("072", 82)),
                         marker("date", 84, blog_line("072", 84)),
                         marker("corroboration", r72_corr, "缠中说禅"),
                         marker("next_boundary", 112, blog_line("072", 112))]
    r72_110_bad = excerpt(qa, "072", 110, "commentary", 82, 110, r72_marks_swallow,
                          dict(qa["demands"][0], quote="72课缠师的解盘及回帖整理"))
    run("R10：072:110 编者回帖整理分区标题不得收入上一帖作者原话", [r72_110_bad], 1, "已有较近的帖头或区段起点")
    r72_106_swallow = excerpt(qa, "072", 106, "commentary", 82, 110, r72_marks_swallow,
                              dict(qa["demands"][0], quote="预测这种东西，不过是按一个模子照套"))
    run("R11：072:106 不得越过编者分区标题 110 延至 112", [r72_106_swallow], 1, "首个边界（第 110 行）")
    r72_106_ok = excerpt(qa, "072", 106, "commentary", 82, 108, r72_marks,
                         dict(qa["demands"][0], quote="预测这种东西，不过是按一个模子照套"))
    run("R11：072:106 同帖真正文于 110 编者分区标题前闭合通过", [r72_106_ok])

    # R11：答疑/课间/解盘中的独立「娇：」「【注：」等编者注均拒收，同窗真正文对照通过。
    r76_marks = [marker("author_byline", 176, "缠中说禅"),
                 marker("date", 178, "2007-09-05 17:13:18"),
                 marker("questioner", 180, blog_line("076", 180)),
                 marker("answer_separator", 184, "=="),
                 marker("next_boundary", 191, "EOF")]
    r76_190_bad = excerpt(qa, "076", 190, "qa", 176, 190, r76_marks,
                          dict(qa["demands"][0], quote="AD也不是一笔"))
    run("R11：076:190 答疑区独立娇注行不得收入作者原话", [r76_190_bad], 1, "编者注或旁观者注行")
    r76_186_ok = excerpt(qa, "076", 186, "qa", 176, 190, r76_marks,
                         dict(qa["demands"][0], quote="AB肯定不是一笔，BC也不是"))
    run("R11：076:186 同轮真答语对照通过", [r76_186_ok])

    r15_456_bad = excerpt(qa, "015", 456, "qa", 444, 462,
                          [marker("questioner", 444, blog_line("015", 444)),
                           marker("answer_separator", 448, "==========="),
                           marker("corroboration", 450, "个股问题，本ID是不回答了"),
                           marker("next_boundary", 464, "[匿名]\xa0摄影之友")],
                          dict(qa["demands"][0], quote="小级别背驰在30分图上的反应看红绿柱子"))
    run("R11：015:456 答疑区括号娇注行不得收入作者原话", [r15_456_bad], 1, "编者注或旁观者注行")
    r17_406_bad = excerpt(qa, "017", 406, "qa", 388, 410,
                          [marker("questioner", 388, blog_line("017", 388)),
                           marker("answer_separator", 398, "======="),
                           marker("corroboration", 400, "你看到ID文中的作业没有"),
                           marker("next_boundary", 412, blog_line("017", 412))],
                          dict(qa["demands"][0], quote="盘整维持需次级别离开次级别返回"))
    run("R11：017:406 答疑区方头括号编者注行不得收入作者原话", [r17_406_bad], 1, "编者注或旁观者注行")

    r69_marks = [marker("post_header", 427, "教你打坐3：打坐前的基本功夫"),
                 marker("date", 427, "(2007-08-14 22:42:24)"),
                 marker("corroboration", 449, "先解答一个和打坐有关的疑问"),
                 marker("next_boundary", 445, blog_line("069", 445))]
    r69_443_bad = excerpt(qa, "069", 443, "interlude", 427, 443, r69_marks,
                          dict(qa["demands"][0], quote="显微镜倍数不同的关系"))
    run("R11：069:443 课间区全角括号娇注行不得收入作者原话", [r69_443_bad], 1, "编者注或旁观者注行")
    r69_441_ok = excerpt(qa, "069", 441, "interlude", 427, 443, r69_marks,
                         dict(qa["demands"][0], quote="还有一个问题请思考"))
    run("R11：069:441 课间区同帖正文对照通过", [r69_441_ok])

    r97_marks = [marker("post_header", 228, blog_line("097", 228)),
                 marker("date", 230, blog_line("097", 230)),
                 marker("corroboration", 234, "本ID再明确地预先告知各位"),
                 marker("next_boundary", 267, "EOF")]
    r97_238_bad = excerpt(qa, "097", 238, "commentary", 228, 266, r97_marks,
                          dict(qa["demands"][0], quote="1分类型构成线段类背驰在15分图上明显"))
    run("R11：097:238 解盘区独立娇注行不得收入作者原话", [r97_238_bad], 1, "编者注或旁观者注行")
    r97_236_ok = excerpt(qa, "097", 236, "commentary", 228, 266, r97_marks,
                         dict(qa["demands"][0], quote="该是哪两段比较力度"))
    run("R11：097:236 解盘区同帖正文对照通过", [r97_236_ok])

    # R11：独立编者导航标题（90课（回复）、102课（回复））作可见区界且不可作作者原话。
    r90_marks_ok = [marker("post_header", 116, "周底分型构成待确立"),
                    marker("date", 116, "(2007-12-14 15:48:40)"),
                    marker("corroboration", 140, "中字头：中驴、中国人兽"),
                    marker("next_boundary", 142, blog_line("090", 142))]
    r90_marks_swallow = [marker("post_header", 116, "周底分型构成待确立"),
                         marker("date", 116, "(2007-12-14 15:48:40)"),
                         marker("corroboration", 140, "中字头：中驴、中国人兽"),
                         marker("next_boundary", 144, blog_line("090", 144))]
    r90_142_bad = excerpt(qa, "090", 142, "commentary", 116, 142, r90_marks_swallow,
                          dict(qa["demands"][0], quote="90课（回复）"))
    run("R11：090:142 独立编者分区标题不得收入上一帖作者原话", [r90_142_bad], 1, "已有较近的帖头或区段起点")
    r90_142_self = excerpt(qa, "090", 142, "commentary", 142, 142,
                           [marker("post_header", 142, blog_line("090", 142)),
                            marker("date", 146, blog_line("090", 146)),
                            marker("corroboration", 140, "中字头：中驴、中国人兽"),
                            marker("next_boundary", 144, blog_line("090", 144))],
                           dict(qa["demands"][0], quote="90课（回复）"))
    run("R11：090:142 独立编者分区标题即使作起点也不得收入作者原话", [r90_142_self], 1)
    r90_140_swallow = excerpt(qa, "090", 140, "commentary", 116, 142, r90_marks_swallow,
                              dict(qa["demands"][0], quote="中字头：中驴、中国人兽"))
    run("R11：090:140 不得越过 142 编者分区标题延至 144", [r90_140_swallow], 1, "首个边界（第 142 行）")
    r90_140_ok = excerpt(qa, "090", 140, "commentary", 116, 140, r90_marks_ok,
                         dict(qa["demands"][0], quote="中字头：中驴、中国人兽"))
    run("R11：090:140 于 142 编者分区标题前闭合对照通过", [r90_140_ok])

    r102_marks_ok = [marker("post_header", 156, blog_line("102", 156)),
                     marker("date", 158, blog_line("102", 158)),
                     marker("corroboration", 178, "我们要用一切的努力"),
                     marker("next_boundary", 180, blog_line("102", 180))]
    r102_marks_swallow = [marker("post_header", 156, blog_line("102", 156)),
                          marker("date", 158, blog_line("102", 158)),
                          marker("corroboration", 178, "我们要用一切的努力"),
                          marker("next_boundary", 182, blog_line("102", 182))]
    r102_180_bad = excerpt(qa, "102", 180, "interlude", 156, 180, r102_marks_swallow,
                           dict(qa["demands"][0], quote="102课（回复）"))
    run("R11：102:180 独立编者分区标题不得收入上一帖作者原话", [r102_180_bad], 1, "已有较近的帖头或区段起点")
    r102_178_swallow = excerpt(qa, "102", 178, "interlude", 156, 180, r102_marks_swallow,
                               dict(qa["demands"][0], quote="造一个中国资本市场的大锅"))
    run("R11：102:178 不得越过 180 编者分区标题延至 182", [r102_178_swallow], 1, "首个边界（第 180 行）")
    r102_178_ok = excerpt(qa, "102", 178, "interlude", 156, 178, r102_marks_ok,
                          dict(qa["demands"][0], quote="造一个中国资本市场的大锅"))
    run("R11：102:178 于 180 编者分区标题前闭合对照通过", [r102_178_ok])

    # R11：答后纯横线紧接显式新界时作排版分隔，后界取显式新界（成对校验 015:56 与 022:686）。
    r15_56_ok = excerpt(qa, "015", 56, "qa", 52, 58,
                        [marker("author_byline", 52, "缠中说禅"),
                         marker("date", 52, "2006-12-11 15:25:14"),
                         marker("questioner", 52, "[匿名]"),
                         marker("answer_separator", 54, "============="),
                         marker("next_boundary", 60, "回复：")],
                        dict(qa["demands"][0], quote="12月要出现大幅震荡"))
    run("R11：015:56 答后纯横线 58 紧接显式界 60 时后界取 60", [r15_56_ok])
    r15_56_bad = excerpt(qa, "015", 56, "qa", 52, 56,
                         [marker("author_byline", 52, "缠中说禅"),
                          marker("questioner", 52, "[匿名]"),
                          marker("answer_separator", 54, "============="),
                          marker("next_boundary", 58, blog_line("015", 58))],
                         dict(qa["demands"][0], quote="12月要出现大幅震荡"))
    run("R11：015:56 不得把紧接显式界 60 的排版横线 58 报作 next_boundary", [r15_56_bad], 1, "首个边界（第 60 行）")

    # R12：导航/标题/注者三角色一致（031:258/260、084:388/398、104:202/204/206/210、084:416/418/424）及帖头紧后标题复排排除（073:122/124/126、080:216/218/220、105:286/288，保留诗句 037:74）。
    r31_258_ok = excerpt(qa, "031", 258, "qa", 252, 258,
                         [marker("author_byline", 252, "缠中说禅"),
                          marker("date", 252, "2007-02-16 16:22:11"),
                          marker("questioner", 254, blog_line("031", 254).split("2007")[0].rstrip()),
                          marker("answer_separator", 256, blog_line("031", 256)),
                          marker("next_boundary", 260, blog_line("031", 260))],
                         dict(qa["demands"][0], quote=blog_line("031", 258)[:14]))
    run("R12：031:258 真答语于 260 编者导航前闭合通过", [r31_258_ok])
    r31_258_swallow = excerpt(qa, "031", 258, "qa", 252, 260,
                              [marker("author_byline", 252, "缠中说禅"),
                               marker("questioner", 254, blog_line("031", 254).split("2007")[0].rstrip()),
                               marker("answer_separator", 256, blog_line("031", 256)),
                               marker("next_boundary", 262, blog_line("031", 262))],
                              dict(qa["demands"][0], quote=blog_line("031", 258)[:14]))
    run("R12：031:258 不得吞入 260 编者导航延至 262", [r31_258_swallow], 1, "首个边界（第 260 行）")
    r31_260_bad = excerpt(qa, "031", 260, "qa", 252, 260,
                          [marker("author_byline", 252, "缠中说禅"),
                           marker("questioner", 254, blog_line("031", 254).split("2007")[0].rstrip()),
                           marker("answer_separator", 256, blog_line("031", 256)),
                           marker("next_boundary", 262, blog_line("031", 262))],
                          dict(qa["demands"][0], quote="教你炒股票31:回复"))
    run("R12：031:260 编者导航行不得收入作者原话", [r31_260_bad], 1, "已有较近的帖头或区段起点")

    r84_388_ok = excerpt(qa, "084", 388, "commentary", 354, 396,
                         [marker("post_header", 354, blog_line("084", 354)),
                          marker("date", 356, blog_line("084", 356)),
                          marker("corroboration", 388, "先下，再见。"),
                          marker("next_boundary", 398, blog_line("084", 398))],
                         dict(qa["demands"][0], quote="先下，再见。"))
    run("R12：084:388 解盘末句于 398 编者导航前闭合通过", [r84_388_ok])
    r84_388_swallow = excerpt(qa, "084", 388, "commentary", 354, 398,
                              [marker("post_header", 354, blog_line("084", 354)),
                               marker("date", 356, blog_line("084", 356)),
                               marker("corroboration", 388, "先下，再见。"),
                               marker("next_boundary", 400, blog_line("084", 400))],
                              dict(qa["demands"][0], quote="先下，再见。"))
    run("R12：084:388 不得吞入 398 编者导航延至 400", [r84_388_swallow], 1, "首个边界（第 398 行）")
    r84_398_bad = excerpt(qa, "084", 398, "commentary", 354, 398,
                          [marker("post_header", 354, blog_line("084", 354)),
                           marker("date", 356, blog_line("084", 356)),
                           marker("corroboration", 388, "先下，再见。"),
                           marker("next_boundary", 400, blog_line("084", 400))],
                          dict(qa["demands"][0], quote="教你炒股票84：回复（二）"))
    run("R12：084:398 编者导航行不得收入作者原话", [r84_398_bad], 1, "已有较近的帖头或区段起点")

    r84_416_ok = excerpt(qa, "084", 416, "commentary", 400, 416,
                         [marker("post_header", 400, blog_line("084", 400)),
                          marker("date", 402, blog_line("084", 402)),
                          marker("corroboration", 416, "经济的调控"),
                          marker("next_boundary", 418, blog_line("084", 418))],
                         dict(qa["demands"][0], quote="节奏第一"))
    run("R12：084:416 上一帖于隔图标题 418 前闭合通过", [r84_416_ok])
    r84_424_ok = excerpt(qa, "084", 424, "commentary", 418, 440,
                         [marker("post_header", 418, blog_line("084", 418)),
                          marker("date", 422, blog_line("084", 422)),
                          marker("corroboration", 424, "今天站上6100点"),
                          marker("next_boundary", 442, blog_line("084", 442))],
                         dict(qa["demands"][0], quote="今天站上6100点"))
    run("R12：084:424 隔图标题 418 配 422 日期合法通过", [r84_424_ok])

    r104_202_ok = excerpt(qa, "104", 202, "commentary", 168, 202,
                          [marker("post_header", 168, blog_line("104", 168)),
                           marker("date", 170, blog_line("104", 170)),
                           marker("corroboration", 202, "先下，再见。"),
                           marker("next_boundary", 204, blog_line("104", 204))],
                          dict(qa["demands"][0], quote="先下，再见。"))
    run("R12：104:202 上一帖于隔娇注标题 204 前闭合通过", [r104_202_ok])
    r104_204_bad = excerpt(qa, "104", 204, "commentary", 168, 204,
                           [marker("post_header", 168, blog_line("104", 168)),
                            marker("date", 170, blog_line("104", 170)),
                            marker("corroboration", 202, "先下，再见。"),
                            marker("next_boundary", 206, blog_line("104", 206))],
                           dict(qa["demands"][0], quote="3613点成中短线关键位置"))
    run("R12：104:204 新帖标题不得收入上一帖作者原话", [r104_204_bad], 1, "已有较近的帖头或区段起点")
    r104_210_fake = excerpt(qa, "104", 210, "commentary", 206, 232,
                            [marker("post_header", 206, blog_line("104", 206)),
                             marker("date", 208, blog_line("104", 208)),
                             marker("corroboration", 218, "3613点已经成为中短线关键位置"),
                             marker("next_boundary", 234, blog_line("104", 234))],
                            dict(qa["demands"][0], quote=blog_line("104", 210)[:14]))
    run("R12：104:210 娇注 206 不得充当 post_header", [r104_210_fake], 1, "可见帖头")
    r104_210_ok = excerpt(qa, "104", 210, "commentary", 204, 232,
                          [marker("post_header", 204, blog_line("104", 204)),
                           marker("date", 208, blog_line("104", 208)),
                           marker("corroboration", 218, "3613点已经成为中短线关键位置"),
                           marker("next_boundary", 234, blog_line("104", 234))],
                          dict(qa["demands"][0], quote=blog_line("104", 210)[:14]))
    run("R12：104:210 真标题 204 配隔娇注日期 208 合法通过", [r104_210_ok])

    r73_marks = [marker("post_header", 120, "冲动的惩罚，基金将成为毁掉市场的那只手"),
                 marker("date", 120, "(2007-08-27 20:45:41)"),
                 marker("corroboration", 126, "本ID说请先听听"),
                 marker("next_boundary", 150, "解盘及回帖")]
    for ln, q in [(122, "冲动的惩罚"), (124, "基金将成为毁掉市场的那只手")]:
        r73_rep = excerpt(qa, "073", ln, "commentary", 120, 148, r73_marks, dict(qa["demands"][0], quote=q))
        run(f"R12：073:{ln} 帖头紧后拆分复排标题不得收入作者原话", [r73_rep], 1, "标题复排或拆分标题行")
    r73_126_ok = excerpt(qa, "073", 126, "commentary", 120, 148, r73_marks,
                         dict(qa["demands"][0], quote="上周末，本ID说请先听听"))
    run("R12：073:126 真正文对照通过", [r73_126_ok])

    r80_marks = [marker("post_header", 212, "各位注意，严重更正"),
                 marker("date", 212, "(2007-09-13 20:55:15)"),
                 marker("author_byline", 214, "缠中说禅"),
                 marker("next_boundary", 234, "[匿名]\xa0赚到了")]
    for ln, q in [(216, "各位注意"), (218, "严重更正")]:
        r80_rep = excerpt(qa, "080", ln, "commentary", 212, 232, r80_marks, dict(qa["demands"][0], quote=q))
        run(f"R12：080:{ln} 帖头紧后拆分复排标题不得收入作者原话", [r80_rep], 1, "标题复排或拆分标题行")
    r80_220_ok = excerpt(qa, "080", 220, "commentary", 212, 232, r80_marks,
                         dict(qa["demands"][0], quote="今天收盘后事情不断"))
    run("R12：080:220 真正文对照通过", [r80_220_ok])

    r105_286_bad = excerpt(qa, "105", 286, "commentary", 282, 294,
                           [marker("post_header", 282, blog_line("105", 282)),
                            marker("date", 284, blog_line("105", 284)),
                            marker("corroboration", 292, "现在已经在全亚洲设备"),
                            marker("next_boundary", 296, blog_line("105", 296))],
                           dict(qa["demands"][0], quote="3840点成中线关键"))
    run("R12：105:286 帖头紧后复排标题不得收入作者原话", [r105_286_bad], 1, "标题复排或拆分标题行")
    r37_74_ok = excerpt(qa, "037", 74, "interlude", 70, 90,
                        [marker("post_header", 70, "神州自有中天日，万国衣冠舞九韶"),
                         marker("date", 70, "(2007-03-19 08:52:42)"),
                         marker("corroboration", 76, "以美欧日为动力源"),
                         marker("next_boundary", 92, "每日解盘（2007-03-20 15:24:15\xa0）")],
                        dict(qa["demands"][0], quote="神州自有中天日，万国衣冠舞九韶。"))
    run("R12：037:74 诗句正文不误判为标题复排", [r37_74_ok])

    # R13：答疑入口执行导航/注者角色限制与分区分角色标记约束（028:782、076:186、086:94），并保留明确分隔后带句末时间的真答语（023:1414、010:352，自动扣除句末括号时间）。
    r28_782_ok = excerpt(qa, "028", 782, "qa", 778, 786,
                         [marker("questioner", 778, blog_line("028", 778)),
                          marker("date", 780, "2007-02-06\xa022:30:40"),
                          marker("answer_separator", 782, "=="),
                          marker("corroboration", 782, "5分钟没背驰"),
                          marker("next_boundary", 788, blog_line("028", 788))],
                         dict(qa["demands"][0], quote="5分钟没背驰，是1号的1分钟背驰造成本次上涨的"))
    run("R13：028:782 从真问者 778 起读合法通过", [r28_782_ok])
    r28_782_nav = excerpt(qa, "028", 782, "qa", 774, 786,
                          [marker("questioner", 778, blog_line("028", 778)),
                           marker("answer_separator", 782, "=="),
                           marker("corroboration", 782, "5分钟没背驰"),
                           marker("next_boundary", 788, blog_line("028", 788))],
                          dict(qa["demands"][0], quote="5分钟没背驰，是1号的1分钟背驰造成本次上涨的"))
    run("R13：028:782 不得以编者导航 774 作答疑起点", [r28_782_nav], 1, "从本轮所属帖头或问者起始")
    r28_782_ph = excerpt(qa, "028", 782, "qa", 774, 786,
                         [marker("post_header", 774, blog_line("028", 774)),
                          marker("questioner", 778, blog_line("028", 778)),
                          marker("answer_separator", 782, "=="),
                          marker("corroboration", 782, "5分钟没背驰"),
                          marker("next_boundary", 788, blog_line("028", 788))],
                         dict(qa["demands"][0], quote="5分钟没背驰，是1号的1分钟背驰造成本次上涨的"))
    run("R13：028:782 答疑不得声明 post_header 标记", [r28_782_ph], 1, "答疑不得声明 post_header")
    r76_186_ph = excerpt(qa, "076", 186, "qa", 176, 190,
                         [marker("author_byline", 176, "缠中说禅"),
                          marker("questioner", 180, blog_line("076", 180)),
                          marker("answer_separator", 184, "=="),
                          marker("post_header", 190, blog_line("076", 190)),
                          marker("next_boundary", 191, "EOF")],
                         dict(qa["demands"][0], quote="AB肯定不是一笔，BC也不是"))
    run("R13：076:186 答疑不得混入指向娇注 190 的 post_header", [r76_186_ph], 1, "答疑不得声明 post_header")
    r86_94_q = excerpt(qa, "086", 94, "commentary", 86, 118,
                       [marker("post_header", 86, blog_line("086", 86)),
                        marker("date", 88, blog_line("086", 88)),
                        marker("author_byline", 90, "缠中说禅"),
                        marker("questioner", 92, blog_line("086", 92)),
                        marker("next_boundary", 120, blog_line("086", 120))],
                       dict(qa["demands"][0], quote="宏观调控"))
    run("R13：086:94 独立帖不得混入 questioner 标记", [r86_94_q], 1, "独立帖不得声明 questioner")

    r23_1414_ok = excerpt(qa, "023", 1414, "qa", 1408, 1414,
                          [marker("questioner", 1408, blog_line("023", 1408)),
                           marker("answer_separator", 1412, "==="),
                           marker("date", 1414, "(2007-01-17 15:52:40)"),
                           marker("corroboration", 1418, "本ID先下"),
                           marker("next_boundary", 1416, blog_line("023", 1416))],
                          dict(qa["demands"][0], quote="还不明显？左边趋势对应的面积比右边的大那么明显，肉眼都可以看出来。"))
    run("R13：023:1414 独行等号后带收尾时间的真答语合法通过", [r23_1414_ok])
    r23_1414_ts = excerpt(qa, "023", 1414, "qa", 1408, 1414,
                          [marker("questioner", 1408, blog_line("023", 1408)),
                           marker("answer_separator", 1412, "==="),
                           marker("date", 1414, "(2007-01-17 15:52:40)"),
                           marker("corroboration", 1418, "本ID先下"),
                           marker("next_boundary", 1416, blog_line("023", 1416))],
                          dict(qa["demands"][0], quote="肉眼都可以看出来。(2007-01-17 15:52:40)"))
    run("R13：023:1414 句末收尾括号时间不得进入作者区间", [r23_1414_ts], 1, "作者区间与标出的排除文字重叠")
    r10_352_ok = excerpt(qa, "010", 352, "qa", 346, 354,
                         [marker("questioner", 346, blog_line("010", 346)),
                          marker("answer_separator", 350, "=========="),
                          marker("date", 352, "(2006-11-24 21:16:36)"),
                          marker("corroboration", 358, "全中国没有比本ID更权威的"),
                          marker("next_boundary", 356, blog_line("010", 356))],
                         dict(qa["demands"][0], quote="你的不对，找找原因，另外，年线一般用250天。"))
    run("R13：010:352 独行等号后带收尾时间的真答语合法通过", [r10_352_ok])

    # R14：author_byline 与答疑 date 须绑定本轮合法角色位置（拒绝图片说明 019:972、问者正文 025:282、读者转引旧署名/旧时间 031:722）；同秒拆行署名归属同一解盘单元（021:92/94/96、030:42/44/46、048:34/36/38/40）。
    r19_970_img = excerpt(qa, "019", 970, "qa", 964, 974,
                          [marker("questioner", 964, blog_line("019", 964)),
                           marker("answer_separator", 968, blog_line("019", 968)),
                           marker("author_byline", 972, "缠中说禅"),
                           marker("next_boundary", 976, "------")],
                          dict(qa["demands"][0], quote=blog_line("019", 970)[:12]))
    run("R14：019:970 不得以图片说明 972 中的作者词充当 author_byline", [r19_970_img], 1, "author_byline")
    r25_284_qby = deepcopy(qa)
    r25_284_qby["context"]["markers"] = [
        marker("author_byline", 282, "缠中说禅") if m["kind"] == "author_byline" else m
        for m in r25_284_qby["context"]["markers"]
    ]
    run("R14：025:284 不得以读者问句 282 中的作者词充当 author_byline", [r25_284_qby], 1, "author_byline")
    r31_736_qby = excerpt(qa, "031", 736, "qa", 720, 736,
                          [marker("author_byline", 722, "缠中说禅"),
                           marker("questioner", 722, "[匿名]\xa0缠文观止"),
                           marker("answer_separator", 734, "========"),
                           marker("next_boundary", 738, blog_line("031", 738).split("[匿名]")[0].rstrip())],
                          dict(qa["demands"][0], quote="你说的对，上面说的不太严谨"))
    run("R14：031:736 不得以读者转引旧署名 722 充当 author_byline", [r31_736_qby], 1, "author_byline")
    r31_736_qdt = excerpt(qa, "031", 736, "qa", 720, 736,
                          [marker("author_byline", 720, "缠中说禅"),
                           marker("questioner", 722, "[匿名]\xa0缠文观止"),
                           marker("date", 722, "2007-02-27\xa016:17:45"),
                           marker("answer_separator", 734, "========"),
                           marker("next_boundary", 738, blog_line("031", 738).split("[匿名]")[0].rstrip())],
                          dict(qa["demands"][0], quote="你说的对，上面说的不太严谨"))
    run("R14：031:736 不得以读者转引旧时间 722 充当答疑 date", [r31_736_qdt], 1, "答疑 date")
    r31_736_qdt_ok = excerpt(qa, "031", 736, "qa", 720, 736,
                             [marker("author_byline", 720, "缠中说禅"),
                              marker("questioner", 722, "[匿名]\xa0缠文观止"),
                              marker("date", 722, "2007-02-27\xa017:06:13"),
                              marker("answer_separator", 734, "========"),
                              marker("next_boundary", 738, blog_line("031", 738).split("[匿名]")[0].rstrip())],
                             dict(qa["demands"][0], quote="你说的对，上面说的不太严谨"))
    run("R14：031:736 当前问者提问时间 722 合法通过", [r31_736_qdt_ok])

    r21_96_ok = excerpt(qa, "021", 96, "commentary", 92, 96,
                        [marker("post_header", 92, "每日解盘"),
                         marker("date", 92, "（2007-01-09 15:13:32\xa0）"),
                         marker("author_byline", 94, "缠中说禅："),
                         marker("next_boundary", 98, "缠中说禅：")],
                        dict(qa["demands"][0], quote="大盘没什么可说的，人寿开在40附近"))
    run("R14：021:96 题头 92 与同秒拆行署名 94 及复写时间正文 96 合并通过", [r21_96_ok])
    r30_46_ok = excerpt(qa, "030", 46, "commentary", 42, 50,
                        [marker("post_header", 42, "每日解盘"),
                         marker("date", 42, "（2007-02-13 15:09:43 )"),
                         marker("author_byline", 44, "缠中说禅：2007-02-13 15:09:43"),
                         marker("next_boundary", 52, "每日解盘（2007-02-14 15:13:25 )")],
                        dict(qa["demands"][0], quote="大盘在前面强调的2850压力下"))
    run("R14：030:46 题头 42 与同秒拆行署名 44 合并通过", [r30_46_ok])
    r48_40_ok = excerpt(qa, "048", 40, "commentary", 34, 50,
                        [marker("post_header", 34, "每日解盘"),
                         marker("date", 34, "(2007-04-24 15:23:54)"),
                         marker("author_byline", 36, "缠中说禅："),
                         marker("next_boundary", 52, "[匿名]\xa0技术学习ing")],
                        dict(qa["demands"][0], quote="今天大盘在昨天的一个小中枢3688到3692受到支持"))
    run("R14：048:40 题头 34 与同秒拆行署名 36 及同秒时间行 38 合并通过", [r48_40_ok])

    # R15：合并同秒带时纯署名不可摘作原话（030:44）；元数据行中的分类值/标签值不得充当署名（086:94、105:370）；问者已有时间时跨行旧时间不得充当 date（029:292）；紧随无时间作者署名的同行作者时间应放行（046:130）。
    r30_44_bad = excerpt(qa, "030", 44, "commentary", 42, 50,
                         [marker("post_header", 42, "每日解盘"),
                          marker("date", 42, "（2007-02-13 15:09:43 )"),
                          marker("author_byline", 44, "缠中说禅：2007-02-13 15:09:43"),
                          marker("next_boundary", 52, "每日解盘（2007-02-14 15:13:25 )")],
                         dict(qa["demands"][0], quote="缠中说禅：2007-02-13 15:09:43"))
    run("R15：030:44 同秒带时纯署名行不得收入作者原话", [r30_44_bad], 1, "独立标签或分类元数据行")
    r86_94_cat = excerpt(qa, "086", 94, "commentary", 86, 118,
                         [marker("post_header", 86, blog_line("086", 86)),
                          marker("date", 88, blog_line("086", 88)),
                          marker("author_byline", 90, "（缠中说禅经济学）"),
                          marker("next_boundary", 120, blog_line("086", 120))],
                         dict(qa["demands"][0], quote="宏观调控"))
    run("R15：086:94 分类字段中的作者词不得充当 author_byline", [r86_94_cat], 1, "author_byline")
    r105_370_tag = excerpt(qa, "105", 370, "commentary", 366, 402,
                           [marker("post_header", 366, blog_line("105", 366)),
                            marker("date", 368, "(2008-06-10 22:23:19)"),
                            marker("author_byline", 368, "标签：缠中说禅"),
                            marker("next_boundary", 404, blog_line("105", 404))],
                           dict(qa["demands"][0], quote="现在可能出现的情况"))
    run("R15：105:370 标签字段中的作者词不得充当唯一 author_byline", [r105_370_tag], 1, "author_byline")

    r29_base = [marker("author_byline", 274, "缠中说禅"),
                marker("questioner", 276, "[匿名]\xa0温柔的股客"),
                marker("answer_separator", 290, "=="),
                marker("next_boundary", 294, "缠中说禅：2007-02-12 16:12:08")]
    r29_292_ok_a = excerpt(qa, "029", 292, "qa", 274, 292,
                           r29_base + [marker("date", 274, "2007-02-12 16:07:02")],
                           dict(qa["demands"][0], quote="中枢和多少根K线没什么关系"))
    run("R15：029:292 本轮作者时间 274 合法通过", [r29_292_ok_a])
    r29_292_ok_q = excerpt(qa, "029", 292, "qa", 274, 292,
                           r29_base + [marker("date", 276, "2007-02-12\xa015:43:32")],
                           dict(qa["demands"][0], quote="中枢和多少根K线没什么关系"))
    run("R15：029:292 当前问者时间 276 合法通过", [r29_292_ok_q])
    r29_292_old = excerpt(qa, "029", 292, "qa", 274, 292,
                          r29_base + [marker("date", 278, "2007-02-12\xa015:17:41")],
                          dict(qa["demands"][0], quote="中枢和多少根K线没什么关系"))
    run("R15：029:292 问者已有时间时跨行旧时间 278 不得充当 date", [r29_292_old], 1, "答疑 date")

    r46_base = [marker("body_boundary", 36, "每日解盘(2007-04-18 15:38:33)"),
                marker("author_byline", 124, "缠中说禅："),
                marker("questioner", 126, "[匿名] 新浪网友"),
                marker("answer_separator", 130, "=="),
                marker("next_boundary", 132, blog_line("046", 132))]
    r46_130_ad = excerpt(qa, "046", 130, "qa", 124, 130,
                         r46_base + [marker("date", 126, "2007-04-18 16:01:15")],
                         dict(qa["demands"][0], quote="这翻倍了，第一批都是元旦前说的"))
    run("R15：046:130 紧随无时间作者署名的同行作者时间 126 合法通过", [r46_130_ad])
    r46_130_qd = excerpt(qa, "046", 130, "qa", 124, 130,
                         r46_base + [marker("date", 128, "2007-04-18 15:58:26")],
                         dict(qa["demands"][0], quote="这翻倍了，第一批都是元旦前说的"))
    run("R15：046:130 无时间问者后的跨行问者时间 128 合法通过", [r46_130_qd])

    # R16/R17：按轮归属答疑日期与直接署名（010:500 封堵已结旧帖头 464 作直接署名/起点，以及 486/468/464 旧时间；014:296 封堵已结旧帖 268 作直接署名）；识别单行/分行/非紧邻/含旧作者署名的嵌套转引并绑定外层真问者（039:98、067:376、019:344、052:124、019:958/954、021:210、033:491）；排除「如下：」引文提示语误作问者（023:828）；无时作者署名后的前导时间与起点无关（046:130 从 126 起读）；机检落实窗口内可见答疑日期必填（052:516、025:284、046:130，同时保留真无时轮 046:134/009:720）；封堵首个收尾后新帖文字归入旧答语（016:634）、合并界旧时（048:58）与带句号引用标题误作读者（052:162）。
    r10_500_ok_base = [marker("corroboration", 464, "缠中说禅"),
                       marker("questioner", 490, "[匿名]"),
                       marker("answer_separator", 498, "=============="),
                       marker("next_boundary", 508, blog_line("010", 508))]
    run("R16/R17：010:500 从真问者 490 起读配本轮问者时间 490 合法通过",
        [excerpt(qa, "010", 500, "qa", 490, 506, r10_500_ok_base + [marker("date", 490, "2006-11-24 21:42:35")],
                 dict(qa["demands"][0], quote="关键是她自己的兴趣"))])
    run("R16/R17：010:500 从真问者 490 起读配本轮答语收尾时间 504 合法通过",
        [excerpt(qa, "010", 500, "qa", 490, 506, r10_500_ok_base + [marker("date", 504, "2006-11-24 21:57:10")],
                 dict(qa["demands"][0], quote="关键是她自己的兴趣"))])
    r10_500_old_byline = [marker("author_byline", 464, "缠中说禅"),
                          marker("questioner", 490, "[匿名]"),
                          marker("answer_separator", 498, "=============="),
                          marker("next_boundary", 508, blog_line("010", 508))]
    run("R17：010:500 正确提问时间 490 不能使已结旧帖头 464 的直接署名有效",
        [excerpt(qa, "010", 500, "qa", 464, 506, r10_500_old_byline + [marker("date", 490, "2006-11-24 21:42:35")],
                 dict(qa["demands"][0], quote="关键是她自己的兴趣"))], 1, "author_byline")
    run("R17：010:500 改用佐证仍不得把已结旧帖头 464 作为本轮 start_line",
        [excerpt(qa, "010", 500, "qa", 464, 506, r10_500_ok_base + [marker("date", 490, "2006-11-24 21:42:35")],
                 dict(qa["demands"][0], quote="关键是她自己的兴趣"))], 1, "不得借用已闭合旧帖头")
    r10_src = (ROOT / BLOG / "010-第10课.md").read_text(encoding="utf-8").splitlines()
    for bad_ln, bad_ts, desc in [
        (486, "2006-11-24 21:49:57", "上轮收尾时间 486"),
        (468, "2006-11-24 21:46:39", "上帖收尾时间 468"),
        (464, "2006-11-24 15:00:18", "已结旧帖头时间 464"),
    ]:
        ok_dt = mod.valid_qa_date(r10_src, bad_ln, bad_ts, 464, 1, 490, 498) is False
        results.append(ok_dt)
        print(f"{'相符' if ok_dt else '失败'}：R16/R17：010:500 {desc} valid_qa_date 必须为 False")
        run(f"R16/R17：010:500 {desc} 与已结旧帖 464 组合拒收",
            [excerpt(qa, "010", 500, "qa", 464, 506, r10_500_old_byline + [marker("date", bad_ln, bad_ts)],
                     dict(qa["demands"][0], quote="关键是她自己的兴趣"))], 1)

    r39_98_nb = blog_line("039", 100).split("\xa0")[0].rstrip()
    for q_ln, d_ln, d_ts, exp, diag, desc in [
        (84, 86, "2007-03-23\xa015:22:35", 0, None, "外层真问者 84 与其跨行时间 86 通过"),
        (84, 82, "2007-03-23 15:27:33", 0, None, "外层真问者 84 与本轮作者时间 82 通过"),
        (86, 88, "2007-03-23\xa015:17:25", 1, "当前问答轮", "被引内层读者 86 与旧时间 88 拒收"),
        (86, 86, "2007-03-23\xa015:22:35", 1, "当前问答轮", "被引内层读者 86 与外层时间 86 拒收"),
        (84, 88, "2007-03-23\xa015:17:25", 1, "答疑 date", "真问者 84 不得借用被引内层旧时间 88"),
    ]:
        r39_case = excerpt(qa, "039", 98, "qa", 80, 98,
                           [marker("author_byline", 80, "缠中说禅"),
                            marker("questioner", q_ln, "[匿名]"),
                            marker("answer_separator", 98, "=="),
                            marker("date", d_ln, d_ts),
                            marker("next_boundary", 100, r39_98_nb)],
                           dict(qa["demands"][0], quote="只要你不是买到最低那一笔"))
        run(f"R16：039:98 {desc}", [r39_case], exp, diag)

    r67_376_bad = excerpt(qa, "067", 376, "qa", 360, 378,
                          [marker("author_byline", 360, "缠中说禅"),
                           marker("questioner", 366, "[匿名]"),
                           marker("answer_separator", 376, "===="),
                           marker("date", 368, "2007-08-02\xa016:34:23"),
                           marker("next_boundary", 380, "缠中说禅：")],
                          dict(qa["demands"][0], quote="60分钟黄白线还没回抽零轴呢。这是我的理解。"))
    run("R16：067:376 被引内层读者 366 与旧时间 368 不得冒充本轮问者", [r67_376_bad], 1, "当前问答轮")

    r19_344_ok = excerpt(qa, "019", 344, "qa", 332, 350,
                         [marker("corroboration", 328, "(2006-12-28 16:05:28)"),
                          marker("questioner", 332, "[匿名]\xa0学习"),
                          marker("date", 332, "2006-12-28 15:52:51"),
                          marker("answer_separator", 342, "==="),
                          marker("next_boundary", 352, blog_line("019", 352))],
                         dict(qa["demands"][0], quote="中枢是以前三个次级别运动为准的"))
    run("R16：019:344 嵌套转引外层真问者 332 与时间 15:52:51 合法通过", [r19_344_ok])
    r19_344_inner = excerpt(qa, "019", 344, "qa", 334, 350,
                            [marker("corroboration", 328, "(2006-12-28 16:05:28)"),
                             marker("questioner", 334, "[匿名] aa"),
                             marker("date", 334, "2006-12-28 15:36:45"),
                             marker("answer_separator", 342, "==="),
                             marker("next_boundary", 352, blog_line("019", 352))],
                            dict(qa["demands"][0], quote="中枢是以前三个次级别运动为准的"))
    run("R16：019:344 嵌套转引更早内层读者 334 不得顶替外层问者 332", [r19_344_inner], 1, "当前问答轮")

    r46_126_base = [marker("body_boundary", 36, "每日解盘(2007-04-18 15:38:33)"),
                    marker("corroboration", 124, "缠中说禅"),
                    marker("questioner", 126, "[匿名] 新浪网友"),
                    marker("answer_separator", 130, "=="),
                    marker("next_boundary", 132, blog_line("046", 132))]
    run("R16：046:130 从问者 126 起读仍合法接受 126 行首真作者时间 16:01:15",
        [excerpt(qa, "046", 130, "qa", 126, 130, r46_126_base + [marker("date", 126, "2007-04-18 16:01:15")],
                 dict(qa["demands"][0], quote="这翻倍了，第一批都是元旦前说的"))])
    run("R16：046:130 从问者 126 起读仍合法接受 128 问者时间 15:58:26",
        [excerpt(qa, "046", 130, "qa", 126, 130, r46_126_base + [marker("date", 128, "2007-04-18 15:58:26")],
                 dict(qa["demands"][0], quote="这翻倍了，第一批都是元旦前说的"))])
    run("R16：046:130 窗口内存在可见时间时不得省略 date",
        [excerpt(qa, "046", 130, "qa", 124, 130, r46_base,
                 dict(qa["demands"][0], quote="这翻倍了，第一批都是元旦前说的"))], 1, "可见日期时间")

    r52_no_dt = deepcopy(rows[3])
    r52_no_dt["context"]["markers"] = [m for m in r52_no_dt["context"]["markers"] if m["kind"] != "date"]
    run("R16：052:516 删除可见问者时间 508 必须拒收", [r52_no_dt], 1, "可见日期时间")
    r25_no_dt = deepcopy(qa)
    r25_no_dt["context"]["markers"] = [m for m in r25_no_dt["context"]["markers"] if m["kind"] != "date"]
    run("R16：025:284 删除可见作者与问者时间必须拒收", [r25_no_dt], 1, "可见日期时间")

    run("R16：048:62 不得借用合并边界 58 星号前旧帖收尾时间 21:15:49",
        [update_marker(r48_62_ok, "date", line=58, text="2007-04-24 21:15:49")], 1, "答疑 date")

    r52_168_ok = excerpt(qa, "052", 168, "qa", 154, 168,
                         [marker("author_byline", 154, "缠中说禅："),
                          marker("date", 156, "2007-05-18 15:57:36"),
                          marker("questioner", 158, "[匿名]\xa0新浪网友"),
                          marker("answer_separator", 166, "="),
                          marker("next_boundary", 170, "缠中说禅：")],
                         dict(qa["demands"][0], quote="可以，但比例关系不一定一样。"))
    run("R16：052:168 含句号的引用标题 162 不误判为新读者头，外层问者 158 通过", [r52_168_ok])
    run("R16：052:168 不得以引用标题行 162 冒充问者",
        [update_marker(r52_168_ok, "questioner", line=162, text="大牛市的序幕，还未真正拉开。")], 1, "当前问答轮")

    r16_628_base = [marker("corroboration", 614, "相关问题，请到新帖子继续讨论"),
                    marker("questioner", 622, "小明2006-12-15 12:18:37"),
                    marker("answer_separator", 626, "="),
                    marker("next_boundary", 638, "------")]
    run("R16：016:628 首个收尾时间 630 合法通过",
        [excerpt(qa, "016", 628, "qa", 622, 636, r16_628_base + [marker("date", 630, "(2006-12-15 12:19:51)")],
                 dict(qa["demands"][0], quote="谢谢，改了。"))])
    run("R16：016:628 首个收尾 630 之后的后帖时间 636 不得冒充本轮 date",
        [excerpt(qa, "016", 628, "qa", 622, 636, r16_628_base + [marker("date", 636, "(2006-12-15 12:26:08)")],
                 dict(qa["demands"][0], quote="谢谢，改了。"))], 1, "答疑 date")
    run("R17：016:634 首个收尾 630 之后的后帖公告文字不得归入上一答（报 630）",
        [excerpt(qa, "016", 634, "qa", 622, 636, r16_628_base + [marker("date", 630, "(2006-12-15 12:19:51)")],
                 dict(qa["demands"][0], quote="别真把这里搞成股票论坛了"))], 1, "首个收尾时间戳之后的新内容")
    run("R17：016:634 首个收尾 630 之后的后帖公告文字不得归入上一答（报 636）",
        [excerpt(qa, "016", 634, "qa", 622, 636, r16_628_base + [marker("date", 636, "(2006-12-15 12:26:08)")],
                 dict(qa["demands"][0], quote="别真把这里搞成股票论坛了"))], 1, "首个收尾时间戳之后的新内容")

    # R17：分行嵌套转引（052:124）、引文旧作者署名（019:958/954）、引文提示语「如下：」（023:828）、已结旧帖署名（014:296）及非紧邻同日早时嵌套转引（021:210、033:491）。
    for q_ln, q_txt, d_ln, d_ts, exp, diag, desc in [
        (102, "[匿名]\xa0墨香小老虎", 104, "2007-05-18\xa015:35:32", 0, None, "分行嵌套外层问者 102 配时间 104 通过"),
        (102, "[匿名]\xa0墨香小老虎", 100, "2007-05-18 15:47:39", 0, None, "分行嵌套外层问者 102 配作者时间 100 通过"),
        (106, "两只老虎", 108, "2007-05-18\xa015:14:59", 1, "当前问答轮", "分行嵌套内层被引者 106 配旧时间 108 拒收"),
        (102, "[匿名]\xa0墨香小老虎", 108, "2007-05-18\xa015:14:59", 1, "答疑 date", "外层问者 102 不得借用内层旧时间 108"),
    ]:
        r52_124 = excerpt(qa, "052", 124, "qa", 98, 124,
                          [marker("author_byline", 98, "缠中说禅"),
                           marker("questioner", q_ln, q_txt),
                           marker("answer_separator", 122, "="),
                           marker("date", d_ln, d_ts),
                           marker("next_boundary", 126, "缠中说禅：")],
                          dict(qa["demands"][0], quote="应该把做错的原因找出来"))
        run(f"R17：052:124 {desc}", [r52_124], exp, diag)

    run("R17：019:958 引文旧作者署名 938 不截断真问者 936",
        [excerpt(qa, "019", 958, "qa", 936, 962,
                 [marker("corroboration", 920, "(2007-01-04 16:01:37)"),
                  marker("questioner", 936, "[匿名]"),
                  marker("date", 936, "2007-01-04 16:12:14"),
                  marker("answer_separator", 956, "===="),
                  marker("next_boundary", 964, blog_line("019", 964))],
                 dict(qa["demands"][0], quote="千万要养成好习惯"))])
    run("R17：019:958 引文内层读者 940 配旧时间不得顶替真问者 936",
        [excerpt(qa, "019", 958, "qa", 938, 962,
                 [marker("corroboration", 920, "(2007-01-04 16:01:37)"),
                  marker("questioner", 940, "[匿名]"),
                  marker("date", 940, "2007-01-04 15:55:13"),
                  marker("answer_separator", 956, "===="),
                  marker("next_boundary", 964, blog_line("019", 964))],
                 dict(qa["demands"][0], quote="千万要养成好习惯"))], 1)
    run("R17：019:954 不得拿引文旧署名 938 作唯一 author_byline 把读者反馈归为作者答语",
        [excerpt(qa, "019", 954, "qa", 938, 954,
                 [marker("author_byline", 938, "缠中说禅"),
                  marker("questioner", 940, "[匿名]"),
                  marker("date", 938, "2007-01-04 16:01:37"),
                  marker("answer_separator", 952, "=========="),
                  marker("next_boundary", 956, "====")],
                 dict(qa["demands"][0], quote="经缠姐这么一说，我算是明白了"))], 1, "author_byline")

    run("R17：023:828 引文提示语「如下：」812 与旧时间 814 不截断真问者 808",
        [excerpt(qa, "023", 828, "qa", 808, 832,
                 [marker("corroboration", 830, "(2007-01-16 16:53:57)"),
                  marker("questioner", 808, "[匿名]\xa0新年好"),
                  marker("date", 808, "2007-01-16 16:45:41"),
                  marker("answer_separator", 826, "==="),
                  marker("next_boundary", 834, blog_line("023", 834))],
                 dict(qa["demands"][0], quote="12月4到28号，三段一目了然。"))])
    run("R17：023:828 不得把「如下：」812 当问者并借用前一日时间 814",
        [excerpt(qa, "023", 828, "qa", 812, 832,
                 [marker("corroboration", 830, "(2007-01-16 16:53:57)"),
                  marker("questioner", 812, "如下："),
                  marker("date", 814, "2007-01-15 21:48:02"),
                  marker("answer_separator", 826, "==="),
                  marker("next_boundary", 834, blog_line("023", 834))],
                 dict(qa["demands"][0], quote="12月4到28号，三段一目了然。"))], 1, "当前问答轮")

    run("R17：014:296 不得以已闭合旧帖 268 作本轮唯一直接署名（配真时间 290）",
        [excerpt(qa, "014", 296, "qa", 268, 300,
                 [marker("author_byline", 268, "缠中说禅"),
                  marker("questioner", 290, "[匿名]"),
                  marker("date", 290, "2006-12-05 13:15:51"),
                  marker("answer_separator", 294, "======="),
                  marker("next_boundary", 302, blog_line("014", 302))],
                 dict(qa["demands"][0], quote="在周线上,失败的例子还真不好找"))], 1, "author_byline")
    run("R17：014:296 不得以已闭合旧帖 268 作直接署名配旧时间 268",
        [excerpt(qa, "014", 296, "qa", 268, 300,
                 [marker("author_byline", 268, "缠中说禅"),
                  marker("questioner", 290, "[匿名]"),
                  marker("date", 268, "2006-12-01 15:02:23"),
                  marker("answer_separator", 294, "======="),
                  marker("next_boundary", 302, blog_line("014", 302))],
                 dict(qa["demands"][0], quote="在周线上,失败的例子还真不好找"))], 1, "author_byline")
    run("R17：014:296 从真问者 290 起读并以 268 作窗口外待核佐证合法通过",
        [excerpt(qa, "014", 296, "qa", 290, 300,
                 [marker("corroboration", 268, "缠中说禅"),
                  marker("questioner", 290, "[匿名]"),
                  marker("date", 290, "2006-12-05 13:15:51"),
                  marker("answer_separator", 294, "======="),
                  marker("next_boundary", 302, blog_line("014", 302))],
                 dict(qa["demands"][0], quote="在周线上,失败的例子还真不好找"))])

    r21_210_nb = blog_line("021", 216)
    run("R17：021:210 非紧邻同日自引 204 不顶替外层真问者 200",
        [excerpt(qa, "021", 210, "qa", 200, 214,
                 [marker("corroboration", 212, "(2007-01-09 21:41:07)"),
                  marker("questioner", 200, "[匿名]\xa0舍小赢大"),
                  marker("date", 200, "2007-01-09 21:32:50"),
                  marker("answer_separator", 208, "==="),
                  marker("next_boundary", 216, r21_210_nb)],
                 dict(qa["demands"][0], quote="要学会从大角度看问题"))])
    run("R17：021:210 不得以同日更早自引 204 冒充当前问者",
        [excerpt(qa, "021", 210, "qa", 204, 214,
                 [marker("corroboration", 212, "(2007-01-09 21:41:07)"),
                  marker("questioner", 204, "[匿名]\xa0舍小赢大"),
                  marker("date", 204, "2007-01-09 16:38:14"),
                  marker("answer_separator", 208, "==="),
                  marker("next_boundary", 216, r21_210_nb)],
                 dict(qa["demands"][0], quote="要学会从大角度看问题"))], 1, "当前问答轮")

    r33_491_nb = blog_line("033", 493)
    run("R17：033:491 非紧邻同日转引 481 不顶替外层真问者 473",
        [excerpt(qa, "033", 491, "qa", 473, 491,
                 [marker("corroboration", 471, "2007-03-06 15:55:07"),
                  marker("questioner", 473, "[匿名]\xa0无限"),
                  marker("date", 475, "2007-03-06\xa015:52:31"),
                  marker("answer_separator", 491, "=="),
                  marker("next_boundary", 493, r33_491_nb)],
                 dict(qa["demands"][0], quote="都跟着金融股涨了，他们不涨时，什么股涨？"))])
    run("R17：033:491 不得以同日更早转引 481 冒充当前问者",
        [excerpt(qa, "033", 491, "qa", 481, 491,
                 [marker("corroboration", 471, "2007-03-06 15:55:07"),
                  marker("questioner", 481, "两只老虎"),
                  marker("date", 483, "2007-03-06\xa015:25:30"),
                  marker("answer_separator", 491, "=="),
                  marker("next_boundary", 493, r33_491_nb)],
                 dict(qa["demands"][0], quote="都跟着金融股涨了，他们不涨时，什么股涨？"))], 1, "当前问答轮")

    # R18：残缺作者头隔离（026:399/385/417、028:782 及 027/031 谓词）；转引作用域约束答语态、横线换人与有效分隔（042:227/223、019:946/954/958、030:128/132/134、017:272/280、023:1342/1352、028:646、015:296/300、052:118、019:340、021:434、016:94）；帖头与本轮收尾/换帖时间先后核对（023:78、016:108、017:118、033:236）。
    r26_399_nb = "缠中说禅：2007-02-01\xa021:17:02"
    run("R18：026:399 缺字作者头 391 不挤掉真问者 393",
        [excerpt(qa, "026", 399, "qa", 393, 407,
                 [marker("corroboration", 375, "缠中说禅"),
                  marker("questioner", 393, "[匿名]"),
                  marker("date", 393, "2007-01-31\xa022:33:44"),
                  marker("answer_separator", 397, "========"),
                  marker("next_boundary", 409, r26_399_nb)],
                 dict(qa["demands"][0], quote="最开始的时候，最好每次买卖都写下来原因"))])
    run("R18：026:399 缺字作者头 391 不得冒充本轮问者",
        [excerpt(qa, "026", 399, "qa", 391, 407,
                 [marker("corroboration", 375, "缠中说禅"),
                  marker("questioner", 391, "中说禅："),
                  marker("date", 391, "2007-01-31\xa022:40:53"),
                  marker("answer_separator", 397, "========"),
                  marker("next_boundary", 409, r26_399_nb)],
                 dict(qa["demands"][0], quote="最开始的时候，最好每次买卖都写下来原因"))], 1, "当前问答轮")
    run("R18：026:399 缺字作者头 391 不得充当答疑 start_line",
        [excerpt(qa, "026", 399, "qa", 391, 407,
                 [marker("corroboration", 375, "缠中说禅"),
                  marker("questioner", 393, "[匿名]"),
                  marker("date", 393, "2007-01-31\xa022:33:44"),
                  marker("answer_separator", 397, "========"),
                  marker("next_boundary", 409, r26_399_nb)],
                 dict(qa["demands"][0], quote="最开始的时候，最好每次买卖都写下来原因"))], 1, "不得借用已闭合旧帖头")
    run("R18：026:385 在缺字作者头 391 处干净闭合",
        [excerpt(qa, "026", 385, "qa", 375, 389,
                 [marker("author_byline", 375, "缠中说禅"),
                  marker("questioner", 377, "[匿名]"),
                  marker("date", 377, "2007-01-31\xa022:26:38"),
                  marker("answer_separator", 381, "========"),
                  marker("next_boundary", 391, blog_line("026", 391))],
                 dict(qa["demands"][0], quote="先把本ID的理论搞清楚"))])
    run("R18：026:417 完整新作者帖 409 照常通过",
        [excerpt(qa, "026", 417, "qa", 409, 425,
                 [marker("author_byline", 409, "缠中说禅"),
                  marker("questioner", 411, "[匿名]"),
                  marker("date", 411, "2007-02-01\xa015:31:42"),
                  marker("answer_separator", 415, "========"),
                  marker("next_boundary", 427, "缠中说禅：2007-02-01\xa021:26:13")],
                 dict(qa["demands"][0], quote="现在是业绩陷阱最多的时候"))])
    run("R18：028:782 裸时间 776 后真读者 778 照常通过",
        [excerpt(qa, "028", 782, "qa", 778, 786,
                 [marker("corroboration", 782, "==5分钟没背驰，是1号的"),
                  marker("questioner", 778, "[匿名]"),
                  marker("date", 780, "2007-02-06\xa022:30:40"),
                  marker("answer_separator", 782, "=="),
                  marker("next_boundary", 788, "缠中说禅：")],
                 dict(qa["demands"][0], quote="5分钟没背驰，是1号的1分钟背驰造成本次上涨的"))])
    for m_lesson, m_ln in (("026", 391), ("027", 602), ("028", 838), ("031", 827)):
        m_src = (ROOT / BLOG / next((ROOT / BLOG).glob(f"{m_lesson}-*.md")).name).read_text(encoding="utf-8").splitlines()
        m_ok = (
            mod.is_mangled_author_head(m_src[m_ln - 1].strip())
            and not mod.post_head(m_src, m_ln)
            and not mod.is_unit_opener(m_src, m_ln)
            and not mod.reader_head(m_src, m_ln)
            and not mod.valid_author_byline(m_src, m_ln, m_src[m_ln - 1].strip(), "qa", m_ln, m_ln + 2, m_ln + 4)
        )
        results.append(m_ok)
        print(f"{'相符' if m_ok else '失败'}：R18：{m_lesson}:{m_ln} 残缺作者头不占读者位且不升格为合格署名/开帖头")

    for q_ln, q_txt, d_ln, d_ts, exp, diag, desc in [
        (215, "[匿名]", 213, "2007-04-04 17:03:03", 0, None, "真问者 215 配本轮作者时间 213 通过"),
        (215, "[匿名]", 217, "2007-04-04\xa016:59:49", 0, None, "真问者 215 配自身时间 217 通过"),
        (225, "----", 213, "2007-04-04 17:03:03", 1, "当前问答轮", "转引旧答后横线追问 225 不得顶替真问者 215"),
    ]:
        run(f"R18：042:227 {desc}",
            [excerpt(qa, "042", 227, "qa", 211, 227,
                     [marker("author_byline", 211, "缠中说禅"),
                      marker("date", d_ln, d_ts),
                      marker("questioner", q_ln, q_txt),
                      marker("answer_separator", 227, "=="),
                      marker("next_boundary", 229, "缠中说禅：")],
                     dict(qa["demands"][0], quote="就是历史上大多数的人都套在这个地方"))], exp, diag)
    run("R18：042:223 转引旧答不得冒充本轮答语",
        [excerpt(qa, "042", 223, "qa", 211, 223,
                 [marker("author_byline", 211, "缠中说禅"),
                  marker("date", 213, "2007-04-04 17:03:03"),
                  marker("questioner", 215, "[匿名]"),
                  marker("answer_separator", 223, "=="),
                  marker("next_boundary", 225, blog_line("042", 225))],
                 dict(qa["demands"][0], quote="这是历史密集区"))], 1, "当前问答轮")
    run("R18：019:946 转引旧答 944/946 配真问者 936 必须拒收",
        [excerpt(qa, "019", 946, "qa", 936, 950,
                 [marker("corroboration", 920, "(2007-01-04 16:01:37)"),
                  marker("questioner", 936, "[匿名]"),
                  marker("date", 936, "2007-01-04 16:12:14"),
                  marker("answer_separator", 944, "=="),
                  marker("next_boundary", 952, "==========")],
                 dict(qa["demands"][0], quote="但现在只是小级别的"))], 1, "当前问答轮")
    run("R18：019:954 外层读者话 952/954 配真问者 936 必须拒收",
        [excerpt(qa, "019", 954, "qa", 936, 954,
                 [marker("corroboration", 920, "(2007-01-04 16:01:37)"),
                  marker("questioner", 936, "[匿名]"),
                  marker("date", 936, "2007-01-04 16:12:14"),
                  marker("answer_separator", 952, "=========="),
                  marker("next_boundary", 956, "====")],
                 dict(qa["demands"][0], quote="经缠姐这么一说，我算是明白了"))], 1, "当前问答轮")
    run("R18：030:128 转引旧答 126/128 配真署名 114 与真问者 118 必须拒收",
        [excerpt(qa, "030", 128, "qa", 114, 128,
                 [marker("author_byline", 114, "缠中说禅"),
                  marker("questioner", 118, "[匿名]"),
                  marker("date", 118, "2007-02-13\xa015:39:21"),
                  marker("answer_separator", 126, "=="),
                  marker("next_boundary", 130, "===========")],
                 dict(qa["demands"][0], quote="你不需要预测什么"))], 1, "当前问答轮")
    run("R18：030:132 外层读者话 130/132 配真署名 114 与真问者 118 必须拒收",
        [excerpt(qa, "030", 132, "qa", 114, 132,
                 [marker("author_byline", 114, "缠中说禅"),
                  marker("questioner", 118, "[匿名]"),
                  marker("date", 118, "2007-02-13\xa015:39:21"),
                  marker("answer_separator", 130, "==========="),
                  marker("next_boundary", 134, "==")],
                 dict(qa["demands"][0], quote="我的意思是,若是背驰"))], 1, "当前问答轮")
    run("R18：030:134 本轮当前真答 134 合法通过",
        [excerpt(qa, "030", 134, "qa", 114, 134,
                 [marker("author_byline", 114, "缠中说禅"),
                  marker("questioner", 118, "[匿名]"),
                  marker("date", 118, "2007-02-13\xa015:39:21"),
                  marker("answer_separator", 134, "=="),
                  marker("next_boundary", 136, "缠中说禅：2007-02-13 15:57:45")],
                 dict(qa["demands"][0], quote="这里和走势必完美无关了"))])
    run("R18：017:272 转引旧答 270/272 拒收",
        [excerpt(qa, "017", 272, "qa", 262, 272,
                 [marker("corroboration", 264, "缠中说禅"),
                  marker("questioner", 262, "[匿名]"),
                  marker("date", 262, "2006-12-18 15:53:12"),
                  marker("answer_separator", 270, "========"),
                  marker("next_boundary", 274, "--------------------")],
                 dict(qa["demands"][0], quote="三个次级趋势构成的日线中枢"))], 1, "当前问答轮")
    run("R18：017:280 转引旧问答后本轮当前真答 280 合法通过",
        [excerpt(qa, "017", 280, "qa", 262, 284,
                 [marker("corroboration", 264, "缠中说禅"),
                  marker("questioner", 262, "[匿名]"),
                  marker("date", 262, "2006-12-18 15:53:12"),
                  marker("answer_separator", 278, "======="),
                  marker("next_boundary", 286, blog_line("017", 286))],
                 dict(qa["demands"][0], quote="三段走势，不正好构成一个重叠吗？"))])
    run("R18：023:1342 转引旧答 1340/1342 拒收",
        [excerpt(qa, "023", 1342, "qa", 1328, 1342,
                 [marker("corroboration", 1330, "缠中说禅"),
                  marker("questioner", 1328, "[匿名]"),
                  marker("date", 1328, "2007-01-17 15:37:34"),
                  marker("answer_separator", 1340, "==="),
                  marker("next_boundary", 1344, "--------------------------")],
                 dict(qa["demands"][0], quote="没必须管30分钟，因为突破是"))], 1, "当前问答轮")
    run("R18：023:1352 转引旧问答后本轮当前真答 1352 合法通过",
        [excerpt(qa, "023", 1352, "qa", 1328, 1354,
                 [marker("corroboration", 1330, "缠中说禅"),
                  marker("questioner", 1328, "[匿名]"),
                  marker("date", 1328, "2007-01-17 15:37:34"),
                  marker("answer_separator", 1350, "==="),
                  marker("next_boundary", 1356, blog_line("023", 1356))],
                 dict(qa["demands"][0], quote="中间也是一个走势类型"))])
    run("R18：028:646 转引旧问答无等号旧答后本轮当前真答 646 合法通过",
        [excerpt(qa, "028", 646, "qa", 626, 648,
                 [marker("author_byline", 626, "缠中说禅"),
                  marker("date", 628, "2007-02-06 16:29:26"),
                  marker("questioner", 630, "[匿名]"),
                  marker("answer_separator", 644, "=="),
                  marker("next_boundary", 650, "缠中说禅：")],
                 dict(qa["demands"][0], quote="必须把次级别的也看"))])
    run("R18：015:296 未闭合转引内中间等号后读者话拒收",
        [excerpt(qa, "015", 296, "qa", 282, 296,
                 [marker("corroboration", 284, "缠中说禅"),
                  marker("date", 282, "2006-12-10 12:54:06"),
                  marker("questioner", 282, "[匿名]"),
                  marker("answer_separator", 294, "＝＝＝＝＝＝＝＝＝＝＝＝＝＝＝＝＝＝"),
                  marker("next_boundary", 298, "==============")],
                 dict(qa["demands"][0], quote="特别欣赏这句"))], 1, "当前问答轮")
    run("R18：015:300 转引结束后的本轮当前真答 300 合法通过",
        [excerpt(qa, "015", 300, "qa", 282, 304,
                 [marker("corroboration", 284, "缠中说禅"),
                  marker("date", 282, "2006-12-10 12:54:06"),
                  marker("questioner", 282, "[匿名]"),
                  marker("answer_separator", 298, "=============="),
                  marker("next_boundary", 306, blog_line("015", 306))],
                 dict(qa["demands"][0], quote="年尾,就算是最凶横的多头也要"))])
    run("R18：016:94 嵌引旧作者头后唯一有效等号真答 94 合法通过",
        [excerpt(qa, "016", 94, "qa", 82, 94,
                 [marker("author_byline", 84, "缠中说禅"),
                  marker("date", 86, "2006-12-14 12:31:06"),
                  marker("questioner", 86, "[匿名]"),
                  marker("answer_separator", 92, "============"),
                  marker("next_boundary", 96, "缠中说禅：2006-12-14 15:10:16")],
                 dict(qa["demands"][0], quote="其实上海、深圳谁先突破都不重"))])
    run("R18：019:340 未闭合转引内中间等号后外层读者话拒收",
        [excerpt(qa, "019", 340, "qa", 332, 340,
                 [marker("corroboration", 328, "(2006-12-28 16:05:28)"),
                  marker("date", 332, "2006-12-28 15:52:51"),
                  marker("questioner", 332, "[匿名]"),
                  marker("answer_separator", 338, "==========="),
                  marker("next_boundary", 342, "===")],
                 dict(qa["demands"][0], quote="我感觉东方明珠在30分钟上形"))], 1, "当前问答轮")
    run("R18：052:118 未闭合转引内中间等号后读者话拒收",
        [excerpt(qa, "052", 118, "qa", 98, 120,
                 [marker("author_byline", 98, "缠中说禅"),
                  marker("date", 100, "2007-05-18 15:47:39"),
                  marker("questioner", 102, "[匿名]"),
                  marker("answer_separator", 116, "=="),
                  marker("next_boundary", 122, "=")],
                 dict(qa["demands"][0], quote="我今天老老实实的"))], 1, "当前问答轮")
    run("R18：021:434 横线闭合转引后的穿插真答 434 合法通过",
        [excerpt(qa, "021", 434, "qa", 424, 436,
                 [marker("corroboration", 426, "缠中说禅"),
                  marker("date", 424, "2007-01-10 17:09:06"),
                  marker("questioner", 424, "[匿名]"),
                  marker("answer_separator", 432, "==="),
                  marker("next_boundary", 438, "==")],
                 dict(qa["demands"][0], quote="去年的有色是跨年度行情"))])

    r23_78_nb = blog_line("023", 84)
    for start_ln, bl_kind, bl_ln, d_ln, d_ts, exp, diag, desc in [
        (38, "author_byline", 40, 80, "2007-01-15 16:17:45", 1, "author_byline", "次日解盘 38/40 搭真收尾 80 拒收"),
        (38, "author_byline", 40, 38, "2007-01-16 15:37:18", 1, "author_byline", "次日解盘 38/40 搭次日题头时间 38 拒收"),
        (38, "corroboration", 40, 80, "2007-01-15 16:17:45", 1, "不得借用已闭合旧帖头", "次日解盘 38 不得作为时间倒挂轮 start_line"),
        (70, "corroboration", 40, 80, "2007-01-15 16:17:45", 0, None, "从真问者 70 起读、40 降为佐证搭真收尾 80 通过"),
    ]:
        run(f"R18：023:78 {desc}",
            [excerpt(qa, "023", 78, "qa", start_ln, 82,
                     [marker(bl_kind, bl_ln, "缠中说禅"),
                      marker("questioner", 70, "[匿名]"),
                      marker("date", d_ln, d_ts),
                      marker("answer_separator", 76, "=="),
                      marker("next_boundary", 84, r23_78_nb)],
                     dict(qa["demands"][0], quote="工行是不应该倒的"))], exp, diag)
    run("R18：016:108 晚于本轮收尾 110 的帖头 96 不得作直接署名",
        [excerpt(qa, "016", 108, "qa", 96, 110,
                 [marker("author_byline", 96, "缠中说禅"),
                  marker("questioner", 102, "[匿名]"),
                  marker("date", 110, "2006-12-14 12:28:10"),
                  marker("answer_separator", 106, "==========="),
                  marker("next_boundary", 112, "------")],
                 dict(qa["demands"][0], quote="最多不要超过3只"))], 1, "author_byline")
    run("R18：016:108 从真问者 102 起读并降 96 为佐证合法通过",
        [excerpt(qa, "016", 108, "qa", 102, 110,
                 [marker("corroboration", 96, "缠中说禅"),
                  marker("questioner", 102, "[匿名]"),
                  marker("date", 110, "2006-12-14 12:28:10"),
                  marker("answer_separator", 106, "==========="),
                  marker("next_boundary", 112, "------")],
                 dict(qa["demands"][0], quote="最多不要超过3只"))])
    run("R18：017:118 次日解盘 100/102 不得作前日已收尾答语 118/120 的直接署名",
        [excerpt(qa, "017", 118, "qa", 100, 122,
                 [marker("author_byline", 102, "缠中说禅"),
                  marker("questioner", 112, "[匿名]"),
                  marker("date", 120, "2006-12-18 12:05:33"),
                  marker("answer_separator", 116, "========="),
                  marker("next_boundary", 124, blog_line("017", 124))],
                 dict(qa["demands"][0], quote="消息是没意义的"))], 1, "author_byline")
    run("R18：017:118 从真问者 112 起读并降 102 为佐证合法通过",
        [excerpt(qa, "017", 118, "qa", 112, 122,
                 [marker("corroboration", 102, "缠中说禅"),
                  marker("questioner", 112, "[匿名]"),
                  marker("date", 120, "2006-12-18 12:05:33"),
                  marker("answer_separator", 116, "========="),
                  marker("next_boundary", 124, blog_line("017", 124))],
                 dict(qa["demands"][0], quote="消息是没意义的"))])
    run("R18：033:236 非紧邻较早帖 216/218 不得作 230 换帖问答直接署名",
        [excerpt(qa, "033", 236, "qa", 216, 240,
                 [marker("author_byline", 216, "缠中说禅"),
                  marker("questioner", 230, "[匿名]"),
                  marker("date", 232, "2007-03-05 20:59:07"),
                  marker("answer_separator", 234, "=="),
                  marker("next_boundary", 242, "每日解盘(2007-03-06 15:22:36 )")],
                 dict(qa["demands"][0], quote="现在不过是特大牛市第一波"))], 1, "author_byline")
    run("R18：033:236 从真问者 230 起读并降 216 为佐证合法通过",
        [excerpt(qa, "033", 236, "qa", 230, 240,
                 [marker("corroboration", 216, "缠中说禅"),
                  marker("questioner", 230, "[匿名]"),
                  marker("date", 232, "2007-03-05 20:59:07"),
                  marker("answer_separator", 234, "=="),
                  marker("next_boundary", 242, "每日解盘(2007-03-06 15:22:36 )")],
                 dict(qa["demands"][0], quote="现在不过是特大牛市第一波"))])

    r22_corr = next(j for j in range(675, 1, -1) if "缠中说禅" in blog_line("022", j))
    r22_684_bad = excerpt(qa, "022", 684, "qa", 676, 684,
                          [marker("corroboration", r22_corr, "缠中说禅"),
                           marker("questioner", 676, blog_line("022", 676)),
                           marker("answer_separator", 682, "====="),
                           marker("next_boundary", 686, blog_line("022", 686))],
                          dict(qa["demands"][0], quote="日线向上不等于日线级别的上涨"))
    run("R3：022:684 不得把续答 686 误作下一帖而截短", [r22_684_bad], 1, "首个边界（第 692 行）")
    r22_686_ok = excerpt(qa, "022", 686, "qa", 676, 690,
                         [marker("corroboration", r22_corr, "缠中说禅"),
                          marker("date", 688, blog_line("022", 688)),
                          marker("questioner", 676, blog_line("022", 676)),
                          marker("answer_separator", 682, "====="),
                          marker("next_boundary", 692, blog_line("022", 692))],
                         dict(qa["demands"][0], quote="还有，走势必完美和什么两个中枢毫无关系"))
    run("R3：022:686 答后紧跟括号时间仍属本轮续答、不判为新标题", [r22_686_ok])
    r22_686_rule_bad = excerpt(qa, "022", 686, "qa", 676, 688,
                               [marker("corroboration", r22_corr, "缠中说禅"),
                                marker("date", 688, blog_line("022", 688)),
                                marker("questioner", 676, blog_line("022", 676)),
                                marker("answer_separator", 682, "====="),
                                marker("next_boundary", 690, blog_line("022", 690))],
                               dict(qa["demands"][0], quote="还有，走势必完美和什么两个中枢毫无关系"))
    run("R11：022:686 不得把紧接显式读者头 692 的排版横线 690 报作 next_boundary", [r22_686_rule_bad], 1, "首个边界（第 692 行）")
    run("025:284 下一帖不能跳过 286 指到 300",
        [update_marker(qa, "next_boundary", line=300)], 1, "首个")
    run("025:284 next_boundary 文本必须匹配实际帖头",
        [update_marker(qa, "next_boundary", text="缠中")], 1, "首个")
    run("025:284 next_boundary 越出文件",
        [update_marker(qa, "next_boundary", line=sys.maxsize)], 1, "next_boundary.line")
    omitted = deepcopy(qa)
    omitted["context"]["markers"] = [m for m in omitted["context"]["markers"] if m["kind"] != "next_boundary"]
    run("025:284 不得漏报下一边界", [omitted], 1, "须声明一个 next_boundary")
    overlong = deepcopy(qa)
    overlong["context"]["end_line"] = 294
    run("025:284 上下文不能跨过真边界", [overlong], 1, "不得跨过 next_boundary")
    run("025:284 延长上下文仍不能跳过 286",
        [update_marker(overlong, "next_boundary", line=300)], 1, "首个")

    # 024:112 是问者转引，不送审；用真字隔离本帖内 next_boundary 错把 124 当下一界的分支。
    quoted = excerpt(qa, "024", 112, "qa", 106, 114,
                     [marker("author_byline", 106, "缠中说禅"),
                      marker("questioner", 108, "[匿名] KK"),
                      marker("answer_separator", 110, "==========="),
                      marker("next_boundary", 124, "===")],
                     dict(qa["demands"][0], quote="三段的方向是怎么开始的"))
    run("024:112 同帖要先在 116 处断开，不能跳到 124", [quoted], 1, "首个边界（第 116 行）")
    end = excerpt(qa, "025", 761, "qa", 749, 763,
                  [marker("author_byline", 749, "缠中说禅"),
                   marker("date", 751, "2007-01-24 21:12:27"),
                   marker("questioner", 753, "[匿名]"),
                   marker("answer_separator", 759, "========"),
                   marker("next_boundary", 764, "EOF")],
                  dict(qa["demands"][0], quote="用MACD判断背驰首先要有黄白线对0轴的回拉"))
    run("025:761 下一边界确为 EOF", [end])
    run("025:761 不能把现有物理行写成 EOF",
        [update_marker(end, "next_boundary", line=763)], 1, "首个边界（第 764 行）")
    # 102 的身份空缺不靠机检判断；这里专测 364 缺左括号也不能跳过 362 的帖头。
    following_post = excerpt(qa, "102", 350, "commentary", 338, 360,
                             [marker("post_header", 338, "多杀多蔓延加速短期底部来临"),
                              marker("date", 340, "(2008-03-17 15:17:29)"),
                              marker("corroboration", 378, "昨天已经说得很清楚"),
                              marker("next_boundary", 374, "(2008-03-18 15:16:32)")],
                             dict(qa["demands"][0], quote="一旦当下满足区间套"))
    run("102:350 下一帖日期缺左括号仍在 362 换帖", [following_post], 1, "首个边界（第 362 行）")

    # 两条人为构造的需求只隔离分区检查；不给这些原句新增引用需求或作者判定。
    main = excerpt(qa, "001", 14, "commentary", 8, 30,
                   [marker("post_header", 8, "缠论第1课"),
                    marker("date", 12, "2006-06-07 18:08:15"),
                    marker("author_byline", 12, "缠中说禅")],
                   dict(qa["demands"][0], quote="当然，股票是炒出来的，不是写出来的"))
    run("001:14 无界标课主课正文", [main], 1, "正文区")

    commentary = excerpt(qa, "046", 36, "commentary", 36, 40,
                         [marker("body_boundary", 36, "每日解盘(2007-04-18 15:38:33)"),
                          marker("post_header", 36, "每日解盘"),
                          marker("date", 36, "(2007-04-18 15:38:33)"),
                          marker("corroboration", 42, "缠中说禅(2007-04-18 15:38:33)"),
                          marker("next_boundary", 42, "缠中说禅(2007-04-18 15:38:33)")],
                         dict(qa["demands"][0], quote="今天是一个比较强的强平衡市"))
    run("046:36 替代分区允许核查真解盘", [commentary])
    no_boundary = deepcopy(commentary)
    no_boundary["context"]["markers"].pop(0)
    run("046:36 没有替代分区证据则退回", [no_boundary], 1, "替代分区")
    run("046:36 不得用后续解盘冒充首次切换",
        [update_marker(commentary, "body_boundary", line=48, text="每日解盘(2007-04-19 15:37:29)")],
        1, "替代分区")
    body_046 = excerpt(qa, "046", 24, "commentary", 8, 35,
                       commentary["context"]["markers"],
                       dict(qa["demands"][0], quote="转折平衡市"))
    run("046:24 同课的解盘锚不能给主课正文放行", [body_046], 1, "正文区")

    pin = root / PIN
    original = pin.read_bytes()
    path = TIER1.as_posix().encode("ascii")
    pin.write_bytes(original.replace(b" " + path + b"\n", b" archive " + path + b"\n"))
    run("R1：身份钉选用路径后缀冒充原表", rows, 1, "找不到唯一")
    pin.write_bytes(original)

    pin = root / SHA_PIN
    original = pin.read_bytes()
    path = TIER1.relative_to(TIER1.parents[1]).as_posix().encode("ascii")
    for forged in (b"archive " + path, path + b".bak", b"./" + path):
        pin.write_bytes(original.replace(b"  " + path + b"\n", b"  " + forged + b"\n"))
        run(f"SHA 钉选伪造路径 {forged.decode('ascii')}", rows, 1, "缺少唯一的精确正文表路径")
    print(f"自测：{sum(results)}/{len(results)} 相符")
    return 0 if all(results) else 1


def main():
    with TemporaryDirectory(prefix="fm09c-tier2-") as directory:
        root = Path(directory)
        shutil.copytree(ROOT / BLOG, root / BLOG)
        for path in (CHECKER, TIER1, PIN, SHA_PIN, TIER1.parents[1] / "CORPUS_FINGERPRINT"):
            (root / path).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / path, root / path)
        return run_suite(root)


if __name__ == "__main__":
    sys.exit(main())
