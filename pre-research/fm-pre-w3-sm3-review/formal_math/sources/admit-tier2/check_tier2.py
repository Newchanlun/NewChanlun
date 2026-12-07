#!/usr/bin/env python3
"""复核 #2336 第一批已发布增补表的工作区字节。退出 0 相符、1 不符、2 无法运行。"""

from hashlib import sha256
import json
import os
from pathlib import Path
import re
import stat
import sys

SCHEMA = "fm09c-tier2/v1"
BLOG = Path("docs/chanlun/text/blog")
ADMIT = Path("formal_math/sources/admit")
TIER1 = ADMIT / "candidate/tier1_candidate.jsonl"
PIN = Path("formal_math/verification/gate11/admit_identity.pin")
SHA_PIN = PIN.with_name("pinned_admit.sha256")
BATCH = Path("formal_math/sources/admit-tier2/batch-0001.jsonl")
FINGERPRINT = "b6a35574ed6db3625da6d18f4e11c8976874ba66b0e888362e1769483f0c0a0d"
TIER1_COUNT = 790
MAX_BATCH = 30
HEX64 = r"[0-9a-f]{64}"
LESSON = r"[0-9]{3}"
ZONES = {"qa", "interlude", "commentary"}
# 与 #2337 BODY_END / 冻结登记册 MANUAL_BODY_END 同一组物理正文止行（含）。
BODY_END = {"004": 22, "006": 24, "046": 35, "085": 50}
BODY_BOUNDARY = {
    "004": (28, "缠中说禅："),
    "006": (32, "回复："),
    "046": (36, "每日解盘(2007-04-18 15:38:33)"),
    "085": (52, "上升通道下轨支持如期反弹"),
}
STAMP = r"[0-9]{4}-[0-9]{2}-[0-9]{2}\s+[0-9]{2}:[0-9]{2}:[0-9]{2}"
SHORT_STAMP = rf"(?:{STAMP}|[0-9]{{4}}-[0-9]{{2}}-[0-9]{{2}}\s+[0-9]{{2}}:[0-9]{{2}})"
PAREN_STAMP = rf"[（(]\s*{STAMP}\s*[）)]"
POST_META = r"(?:缠中说禅|标签\s*[:：]|分类\s*[:：]|本帖最后由)"
POST_STAMP_LINE = rf"(?:{PAREN_STAMP}(?:\s*{POST_META}.*)?|{STAMP}\s*[）)])"
ANSWER_MARK = re.compile(r"[=＝]{2,}")
AUTHOR_HEAD = re.compile(
    rf"(?:-{{3,}}\s*)?缠中说禅(?:\s*[:：]\s*{STAMP}|\s*[:：]\s*$|\s*{STAMP}|\s*{PAREN_STAMP}|\s*[:：]?\s*[0-9]{{4}}\s*-\s*[0-9]{{2}}\s*-\s*[0-9]{{2}}(?:\s+[0-9]{{2}}:[0-9]{{2}})?\s*$)"
)
DATED_HEAD = re.compile(rf".+?{PAREN_STAMP}(?:\s*{POST_META}.*)?$")
COMMENTARY_HEAD = re.compile(
    rf"(?:\*\*)?每日解盘(?:\s*[:：]?\s*(?:{PAREN_STAMP}|{STAMP}|[（(]\s*[0-9]{{4}}-[0-9]{{2}}-[0-9]{{2}}[^）)]*[）)]?|[0-9]{{4}}-[0-9]{{2}}-[0-9]{{2}})|\s*[:：]?\s*$)"
)
READER_HEAD = re.compile(
    rf"(?:{STAMP}\s*)?(?:\[*匿名\]|(?!{STAMP}|缠中说禅\s*[:：]?\s*{STAMP})[^\s（(。]{{1,24}}(?:\s*删除此人所有评论)?\s*{STAMP})"
)
MERGED_BOUNDARY = re.compile(rf"{PAREN_STAMP}\s*[-－*＊=＝+＋]{{4,}}")
RULE_PREFIX = re.compile(r"^[-－=＝+＋*＊]{3,}")
PURE_RULE = re.compile(r"^[-－+＋*＊]{3,}$")
EDITOR_NOTE_HEAD = re.compile(
    r"^(?:[（(【\[]\s*)?(?:(?:娇|编者|整理者|旁观者)\s*(?:加|补|备)?注?|(?:加|补|备)?注|改|读后感)\s*[:：]"
)
DASH_TURN = re.compile(r"^[-－]{3,}\s*\S")
EDITORIAL_HEAD = re.compile(
    r"^(?:"
    r"解盘及回帖"
    r"|当日回复[:：]?"
    r"|缠师回复节选"
    r"|\d+课(?:缠师的(?:解盘及)?回帖整理\d*|[（(]?\s*回复\s*[）)]?)"
    r"|\d+\s*[（(]\s*回复\s*[）)]"
    r"|教你炒股票\d+(?:课部分|[:：]\s*)回复(?:\s*[（(][一二三四五六七八九十\d]+[）)])?"
    r"|[（(]\d+课后回复太多[^）)]*[）)]"
    r"|附[；;：:]\s*\d+课部分回复"
    r")$"
)
SECTION_HEAD = re.compile(r"(?:#{1,6}\s+\S.*|(?:-{3,}\s*)?(?:附录|提问\s*回复|回复)[：:;；]?\s*-*)$")
QUOTE_INTRO = re.compile(
    r"^(?:如下|原文|原帖|原贴|引文|引用|内容|问题|疑问|附|例如|比如|摘录|回复|回答|答复|如下所[述示]|转贴|转帖)[：:]$"
)
MARKERS = {
    "post_header", "date", "author_byline", "questioner", "answer_separator",
    "next_boundary", "body_boundary", "corroboration", "excluded_text",
}


def require(valid, detail):
    if not valid:
        raise ValueError(detail)


def keys(value, fields, name):
    require(type(value) is dict and value.keys() == set(fields.split()), f"{name} 字段不符")


def pattern(value, regex, name):
    require(type(value) is str and re.fullmatch(regex, value), f"{name} 格式不符")


def single_line(value, name):
    require(type(value) is str and value.strip() and all(c not in value for c in "\r\n\0"),
            f"{name} 须为非空单行文字")
    value.encode("utf-8")  # 拒绝 JSON 转义产生的孤立代理码点。


def integer(value, low, high, name):
    require(type(value) is int and low <= value <= high, f"{name} 须为 [{low}, {high}] 内的整数")


def unique_object(pairs):
    out = {}
    for key, value in pairs:
        require(key not in out, f"JSON 键重复：{key}")
        out[key] = value
    return out


def jsonl(data, name, minimum, maximum):
    require(b"\r" not in data and data.endswith(b"\n"), f"{name} 须以 LF 分行并结尾")
    lines = data.decode("utf-8").split("\n")[:-1]
    require(minimum <= len(lines) <= maximum, f"{name} 条数 {len(lines)} 不在 [{minimum}, {maximum}] 内")
    for i, line in enumerate(lines, 1):
        try:
            yield json.loads(line, object_pairs_hook=unique_object)
        except ValueError as exc:
            raise ValueError(f"{name} 第 {i} 行：{exc}") from exc


def load_corpus(root):
    directory = root / BLOG
    require(not directory.is_symlink(), f"{BLOG} 不能是符号链接")
    digest = sha256()
    lessons = {}
    for path in sorted(directory.iterdir(), key=lambda p: os.fsencode(p.name)):
        name = os.fsencode(path.name)
        require(path.is_file() and not path.is_symlink() and name.endswith(b".md")
                and not any(c in name for c in (b"\n", b"\r", b"\\")),
                f"意外语料条目：{path.name}")
        data = path.read_bytes()
        digest.update(sha256(data).hexdigest().encode("ascii") + b"  " + name + b"\n")
        if re.match(r"^[0-9]{3}-", path.name):
            lesson = path.name[:3]
            require(lesson not in lessons, f"同一课多份原文：{lesson}")
            lessons[lesson] = data
    require(digest.hexdigest() == FINGERPRINT, f"工作区语料指纹不符：{digest.hexdigest()}")
    expected = f"{FINGERPRINT}  docs/chanlun/text/blog/*.md\n".encode("ascii")
    require((root / ADMIT / "CORPUS_FINGERPRINT").read_bytes() == expected, "入库语料指纹文件不符")
    return lessons


def load_tier1(root):
    path = TIER1.as_posix().encode("ascii")
    pins = (line.split(b" ", 2) for line in (root / PIN).read_bytes().split(b"\n"))
    matches = [fields for fields in pins if len(fields) == 3 and fields[2] == path]
    require(len(matches) == 1, "现行身份钉选中找不到唯一的正文区表")
    mode, digest, _ = matches[0]
    file = root / TIER1
    file_mode = file.lstat().st_mode
    require(mode == b"100644" and stat.S_ISREG(file_mode) and not file_mode & stat.S_IXUSR,
            "正文区表模式不符")
    raw = file.read_bytes()
    actual = sha256(raw).hexdigest().encode("ascii")
    require(actual == digest, "工作区正文区表与现行身份钉选不符")
    # SHA256 清单以 admit 目录为基准；禁止先正规化路径再匹配。
    relative = TIER1.relative_to(ADMIT).as_posix().encode("ascii")
    hashes = (line.partition(b"  ") for line in (root / SHA_PIN).read_bytes().split(b"\n"))
    matches = [value for value, spaces, name in hashes if spaces and name == relative]
    require(len(matches) == 1, f"{SHA_PIN.name} 缺少唯一的精确正文表路径")
    require(matches[0] == actual, f"{SHA_PIN.name} 的正文表摘要不符")
    return {(r["lesson"], r["line"]) for r in jsonl(raw, TIER1, TIER1_COUNT, TIER1_COUNT)}


def following_text(source, line):
    # line 为当前物理行号；之后至多跳过一空行。
    return next((s.strip() for s in source[line:line + 2] if s.strip()), "")


def is_dated_head(text):
    if not DATED_HEAD.fullmatch(text):
        return False
    prefix = text[:re.search(PAREN_STAMP, text).start()].strip()
    if not prefix or answer_marks(prefix) or RULE_PREFIX.match(prefix):
        return False
    return len(prefix) <= 45 and "。" not in prefix[:-1] and ". " not in prefix


def post_date_line(source, line):
    skipped = 0
    for j in range(line + 1, min(len(source) + 1, line + 6)):
        t = source[j - 1].strip()
        if not t:
            continue
        if re.fullmatch(POST_STAMP_LINE, t):
            return j
        if skipped == 0 and (EDITOR_NOTE_HEAD.match(t) or t.startswith("![")):
            skipped += 1
            continue
        return None
    return None


def is_same_post_byline(source, line):
    text = source[line - 1].strip()
    ah = AUTHOR_HEAD.match(text)
    if not ((ah is not None and ah.end() == len(text)) or text == "缠中说禅"):
        return False
    prev_idx = prev_nonblank_index(source, line, skip_images=True)
    if prev_idx is None:
        return False
    prev = source[prev_idx - 1].strip()
    if not (COMMENTARY_HEAD.match(prev) or is_dated_head(prev) or re.fullmatch(POST_STAMP_LINE, prev)):
        return False
    prev_stamp = re.search(STAMP, prev)
    if not prev_stamp:
        return False
    cur_stamp = re.search(STAMP, text)
    if cur_stamp:
        return cur_stamp.group() == prev_stamp.group()
    nxt_idx = next((j for j in range(line + 1, len(source) + 1)
                    if source[j - 1].strip() and not source[j - 1].strip().startswith("![")), None)
    if nxt_idx is None:
        return False
    nxt_stamp = re.match(STAMP, source[nxt_idx - 1].strip())
    return bool(nxt_stamp and nxt_stamp.group() == prev_stamp.group())


def norm_stamp(value):
    return re.sub(r"\s+", " ", value.strip())


def pure_reader_header_stamp(source, line):
    if line is None or line < 1:
        return None
    s = source[line - 1].strip()
    if not s:
        return None
    if is_raw_reader_head(source, line) and not is_mangled_author_head(s):
        p_tail = reader_anchor_tail(s) or s
        p_ts = re.search(STAMP, p_tail)
        if p_ts:
            after_p = p_tail[p_ts.end():].strip()
            if not after_p or after_p == "[举报]":
                return line, norm_stamp(p_ts.group())
        return None
    if re.fullmatch(rf"{STAMP}(?:\s*\[举报\])?", s):
        p2 = prev_nonblank_index(source, line, skip_images=True)
        if p2 is not None and is_raw_reader_head(source, p2):
            p2_s = source[p2 - 1].strip()
            if not is_mangled_author_head(p2_s) and not re.search(STAMP, reader_anchor_tail(p2_s) or p2_s):
                m = re.match(STAMP, s)
                return p2, norm_stamp(m.group())
    return None


def is_quoted_author_head(source, line):
    text = source[line - 1].strip()
    if not text or is_same_post_byline(source, line):
        return False
    if AUTHOR_HEAD.match(text):
        a_m = re.search(SHORT_STAMP, AUTHOR_HEAD.match(text).group())
        if not a_m:
            a_m = re.match(SHORT_STAMP, following_text(source, line))
    elif re.fullmatch(r"\*{0,2}缠中说禅\*{0,2}[：:]?", text):
        a_m = re.match(SHORT_STAMP, following_text(source, line))
    else:
        return False
    if not a_m:
        return False
    prev_idx = prev_nonblank_index(source, line, skip_images=True)
    outer = pure_reader_header_stamp(source, prev_idx)
    if outer is None:
        return False
    return norm_stamp(a_m.group()) < outer[1]


def quoted_author_stamp(source, line):
    if line is None or line < 1:
        return None
    if is_quoted_author_head(source, line):
        text = source[line - 1].strip()
        m = re.search(SHORT_STAMP, text) or re.match(SHORT_STAMP, following_text(source, line))
        return norm_stamp(m.group()) if m else None
    s = source[line - 1].strip()
    if re.fullmatch(rf"{STAMP}(?:\s*\[举报\])?", s):
        p2 = prev_nonblank_index(source, line, skip_images=True)
        if p2 is not None and is_quoted_author_head(source, p2):
            m = re.match(STAMP, s)
            return norm_stamp(m.group()) if m else None
    return None


def post_head(source, line):
    text = source[line - 1].strip()
    if is_same_post_byline(source, line) or is_quoted_author_head(source, line):
        return False
    if AUTHOR_HEAD.match(text) or COMMENTARY_HEAD.match(text):
        return True
    if re.fullmatch(r"\*{0,2}缠中说禅\*{0,2}[：:]?", text) and re.match(STAMP, following_text(source, line)):
        return True
    if SECTION_HEAD.fullmatch(text) or EDITORIAL_HEAD.fullmatch(text):
        return True
    if is_dated_head(text):
        prev = next((source[j - 1].strip() for j in range(line - 1, max(0, line - 3), -1) if source[j - 1].strip()), "")
        if prev and answer_marks(prev) and not prev.strip("=＝"):
            return False
        after_idx = next((j for j in range(line + 1, min(len(source) + 1, line + 4)) if source[j - 1].strip()), None)
        while after_idx is not None and source[after_idx - 1].strip().startswith("!["):
            after_idx = next((j for j in range(after_idx + 1, min(len(source) + 1, after_idx + 4)) if source[j - 1].strip()), None)
        after = source[after_idx - 1].strip() if after_idx is not None else ""
        if not after or RULE_PREFIX.match(after) or (not is_dated_head(after) and READER_HEAD.match(after)):
            return False
        return True
    # 标题与括号时间分行时，日期紧随标题（可隔一空行，或隔一行独立编者注/配图）；答语（含等号起行或紧接纯等号分隔行）及答复时间（可附配图）后接横隔、读者帖头或 EOF，不作新帖标题。
    if (not text or text.startswith(("![", ">")) or RULE_PREFIX.match(text)
            or answer_marks(text) or re.fullmatch(POST_STAMP_LINE, text)
            or EDITOR_NOTE_HEAD.match(text) or is_post_meta_line(text)):
        return False
    if len(text) > 45 or "。" in text[:-1] or ". " in text:
        return False
    prev = next((source[j - 1].strip() for j in range(line - 1, max(0, line - 3), -1) if source[j - 1].strip()), "")
    if prev and answer_marks(prev) and not prev.strip("=＝"):
        return False
    ts_line = post_date_line(source, line)
    if not ts_line:
        return False
    after_idx = next((j for j in range(ts_line + 1, min(len(source) + 1, ts_line + 4)) if source[j - 1].strip()), None)
    while after_idx is not None and source[after_idx - 1].strip().startswith("!["):
        after_idx = next((j for j in range(after_idx + 1, min(len(source) + 1, after_idx + 4)) if source[j - 1].strip()), None)
    after = source[after_idx - 1].strip() if after_idx is not None else ""
    if not after or RULE_PREFIX.match(after) or (not is_dated_head(after) and READER_HEAD.match(after)):
        return False
    return True


def inline_reader(text):
    head = AUTHOR_HEAD.match(text)
    if not head:
        return ""
    tail = text[head.end():].lstrip()
    return tail if tail and READER_HEAD.match(tail) else ""


def merged_reader_tail(text):
    matched = MERGED_BOUNDARY.search(text)
    if not matched:
        return ""
    tail = text[matched.end():].lstrip()
    if tail and (READER_HEAD.match(tail) or re.match(STAMP, tail)):
        return tail
    return ""


def reader_anchor_tail(text):
    tail = inline_reader(text)
    if tail:
        return tail
    merged = merged_reader_tail(text)
    if merged:
        return merged
    stamp = re.match(rf"{STAMP}\s*", text)
    if stamp:
        rest = text[stamp.end():].lstrip()
        if rest and READER_HEAD.match(rest):
            return rest
    return ""


def dash_turn_text(text):
    stripped = text.strip()
    if not DASH_TURN.match(stripped) or re.fullmatch(r"[-－]+", stripped):
        return False
    if AUTHOR_HEAD.match(stripped) or SECTION_HEAD.fullmatch(stripped):
        return False
    return True


def is_raw_reader_head(source, line):
    text = source[line - 1].strip()
    if (not text or post_head(source, line) or is_same_post_byline(source, line)
            or is_quoted_author_head(source, line) or is_mangled_author_head(text)):
        return False
    if QUOTE_INTRO.match(text):
        return False
    return bool(READER_HEAD.match(text) or (
        re.fullmatch(r"[^\W_]{1,24}(?:[：:]|\s*删除此人所有评论)?", text) and re.match(STAMP, following_text(source, line))
    ))


def is_mangled_author_head(text):
    if AUTHOR_HEAD.match(text) or re.fullmatch(r"\*{0,2}缠中说禅\*{0,2}[：:]?", text):
        return False
    return bool(re.match(rf"^\[?缠?中说[禅缠](?:\s*[:：]?\s*{STAMP}|\s*[:：]?\s*$)", text))


def is_quoted_stamp_author_line(source, line):
    s = source[line - 1].strip()
    if not re.fullmatch(rf"{STAMP}\s*缠中说禅[：:]?", s):
        return False
    prev_idx = prev_nonblank_index(source, line, skip_images=True)
    if prev_idx is None:
        return False
    return is_raw_reader_head(source, prev_idx) and not is_mangled_author_head(source[prev_idx - 1].strip())


def reader_turn_stamp(source, line):
    s = source[line - 1].strip()
    tail = reader_anchor_tail(s) or s
    m = re.search(STAMP, tail)
    if m:
        return norm_stamp(m.group())
    nxt = next((j for j in range(line + 1, min(len(source) + 1, line + 3)) if source[j - 1].strip()), None)
    if nxt is not None:
        lead = re.match(STAMP, source[nxt - 1].strip())
        if lead:
            return norm_stamp(lead.group())
    return None


def is_quoted_reader_line(source, line):
    text = source[line - 1].strip()
    if not text or not is_raw_reader_head(source, line):
        return False
    prev_idx = prev_nonblank_index(source, line, skip_images=True)
    if prev_idx is None:
        return False
    prev_s = source[prev_idx - 1].strip()
    if is_mangled_author_head(prev_s):
        return False
    lead = re.match(rf"{STAMP}\s*", text)
    if lead:
        rest = text[lead.end():].lstrip()
        if rest and READER_HEAD.match(rest):
            if is_raw_reader_head(source, prev_idx) or is_quoted_stamp_author_line(source, prev_idx):
                return True
        return False
    c_ts = reader_turn_stamp(source, line)
    if not c_ts:
        return False
    outer = pure_reader_header_stamp(source, prev_idx)
    if outer is not None and c_ts < outer[1]:
        return True
    qa_ts = quoted_author_stamp(source, prev_idx)
    if qa_ts is not None and c_ts < qa_ts:
        return True
    return False


def reader_head(source, line):
    return is_raw_reader_head(source, line) and not is_quoted_reader_line(source, line)


def prev_nonblank_index(source, line, skip_images=False):
    for j in range(line - 1, 0, -1):
        text = source[j - 1].strip()
        if not text:
            continue
        if skip_images and text.startswith("!["):
            continue
        return j
    return None


def repeated_post_stamp_line(source, line):
    text = source[line - 1].strip()
    leading = re.match(STAMP, text)
    if not leading:
        return False
    prev_idx = prev_nonblank_index(source, line, skip_images=True)
    if prev_idx is None:
        return False
    prev = source[prev_idx - 1].strip()
    if AUTHOR_HEAD.match(prev) or prev == "缠中说禅":
        prev_stamp = re.search(STAMP, prev)
        return prev_stamp is None or prev_stamp.group() == leading.group()
    if post_head(source, prev_idx):
        prev_stamp = re.search(STAMP, prev)
        if prev_stamp and prev_stamp.group() == leading.group():
            return True
    return False


def bare_stamp_boundary(source, line):
    text = source[line - 1].strip()
    if not re.match(STAMP, text) or post_head(source, line) or reader_head(source, line):
        return False
    if repeated_post_stamp_line(source, line):
        return False
    prev_idx = prev_nonblank_index(source, line, skip_images=False)
    if prev_idx is not None:
        prev = source[prev_idx - 1].strip()
        if (is_raw_reader_head(source, prev_idx) or is_quoted_stamp_author_line(source, prev_idx)
                or is_quoted_author_head(source, prev_idx) or is_mangled_author_head(prev)
                or QUOTE_INTRO.match(prev) or inline_reader(prev) or merged_reader_tail(prev)):
            return False
    return True


def answer_marks(text):
    # 原文也有独占一行的单等号（如 029:406），但不把句内等式当边界。
    if text.strip() in {"=", "＝"}:
        return [re.search(r"[=＝]", text)]
    return list(ANSWER_MARK.finditer(text))


def turn_answer_start(text):
    marks = answer_marks(text)
    if not marks:
        return False
    prefix = text[:marks[0].start()]
    if not prefix.strip():
        return True
    # 问句内转引前文旧问旧答（如 044:229 在首时间戳后嵌套另一时间戳或匿名署名+等号），不视为本轮作者答语开始。
    after_open_stamp = re.sub(rf"^\s*{STAMP}\s*", "", prefix)
    if re.search(STAMP, after_open_stamp) or "[匿名]" in after_open_stamp:
        return False
    return True


def commentary_line_intrusion(source, line, first):
    text = source[line - 1].strip()
    if not text:
        return False
    if (reader_head(source, line) or inline_reader(text) or dash_turn_text(text)
            or answer_marks(text) or MERGED_BOUNDARY.search(text) or "[匿名]" in text):
        return True
    if line > first and (RULE_PREFIX.match(text) or bare_stamp_boundary(source, line)):
        return True
    return False


def explicit_boundary(source, line):
    text = source[line - 1].strip()
    if not text or is_same_post_byline(source, line) or is_quoted_author_head(source, line):
        return False
    if AUTHOR_HEAD.match(text) or COMMENTARY_HEAD.match(text) or is_mangled_author_head(text):
        return True
    if post_head(source, line) or reader_head(source, line) or dash_turn_text(text) or bare_stamp_boundary(source, line):
        return True
    return bool(answer_marks(text) or MERGED_BOUNDARY.search(text))


def is_repeated_title_line(source, first, target):
    if target <= first:
        return False
    head = source[first - 1].strip()
    m = re.search(PAREN_STAMP, head)
    core = head[:m.start()].strip() if m else head
    core = re.sub(r"^\*\*|\*\*$", "", core).strip()
    if len(core) < 4:
        return False
    for i in range(first + 1, target + 1):
        s = source[i - 1].strip()
        if not s:
            continue
        if (re.fullmatch(POST_STAMP_LINE, s) or is_post_meta_line(s)
                or EDITOR_NOTE_HEAD.match(s) or s.startswith("![")):
            if i == target:
                return False
            continue
        clean = s.strip(" \u3000\xa0*")
        is_rep = bool(clean and len(clean) >= 2 and "。" not in clean and clean in core)
        if i == target:
            return is_rep
        if not is_rep:
            return False
    return False


def is_post_meta_line(text):
    stripped = text.strip()
    if not stripped or len(stripped) > 80 or "。" in stripped:
        return False
    return bool(
        re.search(r"(?:标签|分类)\s*[:：]", stripped)
        or re.fullmatch(r"\*{0,2}缠中说禅\*{0,2}[：:]?", stripped)
        or AUTHOR_HEAD.fullmatch(stripped)
        or EDITORIAL_HEAD.fullmatch(stripped)
        or SECTION_HEAD.fullmatch(stripped)
    )


def unheaded_rule_boundary(source, line):
    text = source[line - 1].strip()
    if not text or not RULE_PREFIX.match(text) or answer_marks(text):
        return False
    prev_idx = prev_nonblank_index(source, line, skip_images=False)
    if prev_idx is None or not re.search(rf"{PAREN_STAMP}\s*$", source[prev_idx - 1].strip()):
        return False
    nxt = next((j for j in range(line + 1, len(source) + 1) if source[j - 1].strip()), None)
    return nxt is not None and not explicit_boundary(source, nxt)


def post_answer_rule(source, line):
    text = source[line - 1].strip()
    if not text or not PURE_RULE.match(text):
        return False
    nxt = next((j for j in range(line + 1, len(source) + 1) if source[j - 1].strip()), None)
    if nxt is None or explicit_boundary(source, nxt):
        return False
    for j in range(line - 1, 0, -1):
        s = source[j - 1].strip()
        if not s:
            continue
        if (post_head(source, j) or is_mangled_author_head(s) or reader_head(source, j) or inline_reader(s)
                or MERGED_BOUNDARY.search(s) or bare_stamp_boundary(source, j)):
            return False
        if turn_answer_start(source[j - 1]):
            return True
    return False


def is_unit_opener(source, line):
    text = source[line - 1].strip()
    return bool(
        post_head(source, line)
        and not EDITORIAL_HEAD.fullmatch(text)
        and not SECTION_HEAD.fullmatch(text)
        and not EDITOR_NOTE_HEAD.match(text)
    )


def unit_boundary(source, line):
    text = source[line - 1].strip()
    return bool(
        post_head(source, line)
        or is_mangled_author_head(text)
        or MERGED_BOUNDARY.search(source[line - 1])
        or unheaded_rule_boundary(source, line)
    )


def next_boundary(source, target):
    for line in range(target + 1, len(source) + 1):
        text = source[line - 1].strip()
        if is_same_post_byline(source, line) or is_quoted_author_head(source, line):
            continue
        head = AUTHOR_HEAD.match(text) or COMMENTARY_HEAD.match(text)
        if head:
            return line, head.group().lstrip("-").lstrip()
        if (post_head(source, line) or is_mangled_author_head(text)
                or reader_head(source, line) or dash_turn_text(text) or bare_stamp_boundary(source, line)):
            return line, text
        switches = answer_marks(text)
        if switches:
            return line, switches[0].group()
        if MERGED_BOUNDARY.search(text) or unheaded_rule_boundary(source, line) or post_answer_rule(source, line):
            return line, text
    return len(source) + 1, "EOF"


def body_partition(lesson, source, target):
    end = next((i for i, text in enumerate(source, 1) if "↑正文" in text), None)
    if end is not None:
        require(target > end, "课行位于正文区或正文界标")
        return end + 1, None
    require(target > BODY_END.get(lesson, len(source)), "课行位于正文区；无可用正文界标时不放行")
    boundary = BODY_BOUNDARY[lesson]
    require(target >= boundary[0], "课行尚未进入有替代分区证据的课后区")
    return boundary[0], boundary


def has_meta_byline(s, text):
    clean = text.strip()
    if not re.fullmatch(r"\*{0,2}缠中说禅\*{0,2}[：:]?", clean):
        return False
    m = re.search(PAREN_STAMP, s)
    tail = s[m.end():] if (is_dated_head(s) or re.match(PAREN_STAMP, s)) and m else s
    tail = re.split(r"分类\s*[:：]", tail, maxsplit=1)[0]
    tail = re.sub(r"标签\s*[:：]\s*\S+", "", tail)
    return bool(re.search(r"(?:^|\s)\*{0,2}缠中说禅\*{0,2}[：:]?(?:\s|$)", tail))


def is_header_stamp_line(source, enclosing_start, line):
    if line <= enclosing_start or not is_unit_opener(source, enclosing_start):
        return False
    s = source[line - 1].strip()
    if not re.fullmatch(rf"(?:{STAMP}(?:\s*\[举报\])?|{POST_STAMP_LINE})", s):
        return False
    for j in range(enclosing_start + 1, line):
        t = source[j - 1].strip()
        if not t:
            continue
        if t.startswith("![") or EDITOR_NOTE_HEAD.match(t) or is_same_post_byline(source, j):
            continue
        return False
    return True


def is_header_block_line(source, enclosing_start, line):
    if line == enclosing_start:
        return True
    if line < enclosing_start or not is_unit_opener(source, enclosing_start):
        return False
    for j in range(enclosing_start + 1, line):
        t = source[j - 1].strip()
        if not t:
            continue
        if (t.startswith("![") or EDITOR_NOTE_HEAD.match(t)
                or re.fullmatch(rf"(?:{STAMP}(?:\s*\[举报\])?|{POST_STAMP_LINE})", t)
                or is_same_post_byline(source, j)):
            continue
        return False
    return True


def has_prior_turn_close(source, enclosing_start, after_line, question):
    q_s = source[question - 1].strip()
    q_is_new_reader = bool(reader_head(source, question) or inline_reader(q_s) or bare_stamp_boundary(source, question))
    for j in range(after_line + 1, question):
        t = source[j - 1].strip()
        if not t or is_header_stamp_line(source, enclosing_start, j):
            continue
        if re.fullmatch(POST_STAMP_LINE, t):
            return True
        if re.search(rf"{PAREN_STAMP}\s*$", t) and not post_head(source, j):
            return True
        if q_is_new_reader and (reader_head(source, j) or inline_reader(t) or bare_stamp_boundary(source, j) or turn_answer_start(source[j - 1])):
            return True
    return False


def header_post_stamp(source, enclosing_start):
    if not is_unit_opener(source, enclosing_start):
        return None
    s = source[enclosing_start - 1].strip()
    m = re.search(STAMP, s)
    if m:
        return norm_stamp(m.group())
    for j in range(enclosing_start + 1, min(len(source) + 1, enclosing_start + 6)):
        if is_header_stamp_line(source, enclosing_start, j) or is_same_post_byline(source, j):
            m = re.search(STAMP, source[j - 1])
            if m:
                return norm_stamp(m.group())
    lead = re.match(STAMP, following_text(source, enclosing_start))
    if lead and (AUTHOR_HEAD.match(s) or re.fullmatch(r"\*{0,2}缠中说禅\*{0,2}[：:]?", s)):
        return norm_stamp(lead.group())
    return None


def first_turn_close_stamp(source, separator):
    nb, _ = next_boundary(source, separator)
    for j in range(separator, nb):
        s = source[j - 1].strip()
        if re.fullmatch(POST_STAMP_LINE, s) or re.search(rf"{PAREN_STAMP}\s*$", s):
            m = re.search(STAMP, s)
            if m:
                return norm_stamp(m.group())
    return None


def header_chronology_mismatch(source, enclosing_start, question, separator):
    h_ts = header_post_stamp(source, enclosing_start)
    if not h_ts:
        return False
    c_ts = first_turn_close_stamp(source, separator)
    if c_ts and h_ts > c_ts:
        return True
    q_s = source[question - 1].strip()
    lead = re.match(rf"{STAMP}\s*", q_s)
    if lead and not is_quoted_reader_line(source, question):
        rest = q_s[lead.end():].lstrip()
        if rest and READER_HEAD.match(rest) and prev_nonblank_index(source, question, skip_images=True) != enclosing_start:
            if norm_stamp(lead.group()) != h_ts:
                return True
    return False


def valid_author_byline(source, line, text, zone, enclosing_start, question, separator):
    s = source[line - 1].strip()
    if (not s or "缠中说禅" not in text or s.startswith("![") or EDITOR_NOTE_HEAD.match(s)
            or is_quoted_author_head(source, line) or is_mangled_author_head(s)):
        return False
    if zone == "qa":
        if line > question:
            return False
        if line == question:
            ah = AUTHOR_HEAD.match(s)
            return bool(ah and text in ah.group())
        if not is_header_block_line(source, enclosing_start, line):
            return False
        if has_prior_turn_close(source, enclosing_start, line, question):
            return False
        if header_chronology_mismatch(source, enclosing_start, question, separator):
            return False
        ah = AUTHOR_HEAD.match(s)
        if ah:
            return text in ah.group()
        if re.fullmatch(r"\*{0,2}缠中说禅\*{0,2}[：:]?", s):
            return True
        ch = COMMENTARY_HEAD.match(s)
        if ch:
            tail = s[ch.end():].lstrip()
            tah = AUTHOR_HEAD.match(tail)
            return bool((tah and text in tah.group()) or has_meta_byline(tail, text))
        if is_dated_head(s) or is_post_meta_line(s) or re.fullmatch(POST_STAMP_LINE, s):
            return has_meta_byline(s, text)
        return False
    ah = AUTHOR_HEAD.match(s)
    if ah and text in ah.group():
        return True
    if re.fullmatch(r"\*{0,2}缠中说禅\*{0,2}[：:]?", s):
        return True
    ch = COMMENTARY_HEAD.match(s)
    if ch:
        tail = s[ch.end():].lstrip()
        tah = AUTHOR_HEAD.match(tail)
        return bool((tah and text in tah.group()) or has_meta_byline(tail, text))
    if is_dated_head(s) or is_post_meta_line(s) or re.fullmatch(POST_STAMP_LINE, s):
        return has_meta_byline(s, text)
    return False


def valid_qa_date(source, line, text, enclosing_start, after_body, question, separator):
    s = source[line - 1].strip()
    if not s or s.startswith("![") or EDITOR_NOTE_HEAD.match(s) or is_mangled_author_head(s):
        return False
    if not re.search(r"[0-9]{4}-[0-9]{2}-[0-9]{2}", text):
        return False
    if line < question:
        if MERGED_BOUNDARY.search(s):
            return False
        if has_prior_turn_close(source, enclosing_start, line, question):
            return False
        if header_chronology_mismatch(source, enclosing_start, question, separator):
            return False
        if line == enclosing_start:
            ah = AUTHOR_HEAD.match(s)
            if ah:
                return text in ah.group()
            ch = COMMENTARY_HEAD.match(s)
            if ch:
                return text in ch.group()
            if is_dated_head(s):
                m = re.search(PAREN_STAMP, s)
                return bool(m and text in m.group())
            return False
        if is_header_stamp_line(source, enclosing_start, line):
            m = re.search(rf"(?:{PAREN_STAMP}|{STAMP}\s*[）)]?)", s)
            return bool(m and text in m.group())
        return False
    if line == question:
        ah = AUTHOR_HEAD.match(s)
        if ah and text in ah.group():
            return True
        lead_stamp = re.match(STAMP, s)
        if lead_stamp:
            prev_idx = prev_nonblank_index(source, line, skip_images=True)
            if prev_idx is not None and prev_idx >= after_body:
                prev_s = source[prev_idx - 1].strip()
                if (AUTHOR_HEAD.match(prev_s) or prev_s == "缠中说禅") and not re.search(STAMP, prev_s):
                    if text.strip("（）() \u3000\xa0") == lead_stamp.group():
                        return True
        tail = reader_anchor_tail(s) or s
        first_stamp = re.search(STAMP, tail)
        return bool(first_stamp and text.strip("（）() \u3000\xa0") == first_stamp.group())
    if question < line < separator:
        q_s = source[question - 1].strip()
        if (line <= question + 2
                and prev_nonblank_index(source, line, skip_images=False) == question
                and not re.search(STAMP, reader_anchor_tail(q_s) or q_s)):
            lead = re.match(STAMP, s)
            return bool(lead and text.strip("（）() \u3000\xa0") == lead.group())
        return False
    if any(
        re.fullmatch(POST_STAMP_LINE, source[j - 1].strip())
        or re.search(rf"{PAREN_STAMP}\s*$", source[j - 1].strip())
        for j in range(separator, line)
    ):
        return False
    if re.fullmatch(POST_STAMP_LINE, s):
        m = re.search(rf"(?:{PAREN_STAMP}|{STAMP}\s*[）)]?)", s)
        return bool(m and text in m.group())
    trailing = re.search(rf"{PAREN_STAMP}\s*$", s)
    return bool(trailing and text in trailing.group())


def has_visible_qa_date(source, first, last, enclosing_start, after_body, question, separator):
    for ln in range(first, last + 1):
        s = source[ln - 1]
        for m in re.finditer(STAMP, s):
            if valid_qa_date(source, ln, m.group(), enclosing_start, after_body, question, separator):
                return True
    return False


def check_context(context, source, target, zone, after_body, body_boundary):
    keys(context, "start_line end_line markers", "context")
    first, last = context["start_line"], context["end_line"]
    integer(first, after_body, target, "context.start_line")
    integer(last, target, len(source), "context.end_line")
    markers = context["markers"]
    require(type(markers) is list and markers, "context.markers 须为非空数组")
    marker_keys, roles, exclusions = set(), {}, []
    for marker in markers:
        keys(marker, "kind line text", "marker")
        role, line, text = marker["kind"], marker["line"], marker["text"]
        require(type(role) is str and role in MARKERS, "marker.kind 非法")
        integer(line, 1, len(source) + (role == "next_boundary"), f"{role}.line")
        single_line(text, "marker.text")
        if role != "next_boundary":
            require(text in source[line - 1], f"{role} 在第 {line} 行逐字找不到")
        marker_key = role, line, text
        require(marker_key not in marker_keys, "context.markers 重复")
        marker_keys.add(marker_key)
        roles.setdefault(role, []).append((line, text))
        if role not in {"next_boundary", "body_boundary", "corroboration"}:
            require(first <= line <= last, f"{role} 须在同一上下文单元内")
        if role == "excluded_text" and line == target:
            exclusions.extend((m.start(), m.end()) for m in re.finditer(re.escape(text), source[line - 1]))
    require(roles.get("body_boundary", []) == ([] if body_boundary is None else [body_boundary]),
            "替代分区须逐字标出本课已核的课后区起点")
    require(not any(unit_boundary(source, i) for i in range(first + 1, target + 1)),
            "section_anchor 到摘句之间已有较近的帖头或区段起点")
    enclosing_start = next(
        (i for i in range(target, after_body - 1, -1) if unit_boundary(source, i)),
        after_body,
    )
    declared_next = roles.get("next_boundary", [])
    require(len(declared_next) == 1, "须声明一个 next_boundary（首个边界或 EOF）")
    next_line, boundary_text = next_boundary(source, target)
    require(declared_next[0] == (next_line, boundary_text),
            f"next_boundary 必须锚定摘句后的首个边界（第 {next_line} 行）")
    unit_end = max((i for i in range(target, next_line) if source[i - 1].strip()), default=target)
    expected_end = len(source) if next_line > len(source) else unit_end
    require(last == expected_end,
            f"context.end_line 不得跨过 next_boundary，且须完整覆盖至本单元末行（第 {expected_end} 行）")
    require(roles.keys() & {"author_byline", "corroboration"}, "缺署名或可复核的说话者佐证")

    target_text = source[target - 1]
    switches = answer_marks(target_text)
    require(not switches or (zone == "qa" and len(switches) == 1
                             and not target_text[:switches[0].start()].strip()),
            "问答同行或不明确的分隔不得进入作者区间")
    require(not MERGED_BOUNDARY.search(target_text),
            "含合并换帖或换轮边界的原行不得直接进入作者区间")
    require(not re.fullmatch(rf"(?:{STAMP}|{POST_STAMP_LINE})", target_text.strip()),
            "独立日期或元数据行不得作为作者原话")
    require(not re.match(r"本帖最后由\s+\S", target_text.strip()),
            "编者编辑回执行不得作为作者原话")
    require(not EDITOR_NOTE_HEAD.match(target_text.strip()),
            "编者注或旁观者注行不得作为作者原话")
    require(not is_post_meta_line(target_text),
            "独立标签或分类元数据行不得作为作者原话")
    require(not is_mangled_author_head(target_text.strip()),
            "残缺作者头行不得作为作者原话")
    require(not target_text.strip().startswith("![") and not re.fullmatch(r"[-－=＝+＋*＊]+", target_text.strip()),
            "图片标记或纯横隔行不得作为作者原话")
    if zone == "qa":
        require("post_header" not in roles, "答疑不得声明 post_header 标记")
        questions, separators = roles.get("questioner", []), roles.get("answer_separator", [])
        require(len(questions) == len(separators) == 1, "答疑须锚定一个问者和一个问答分隔符")
        question, question_text = questions[0]
        separator, text = separators[0]
        for ln, txt in roles.get("author_byline", []):
            require(valid_author_byline(source, ln, txt, zone, enclosing_start, question, separator),
                    "author_byline 须锚定本轮作者署名位置，不能指向图片说明、问者正文或读者转引")
        require(
            first == question
            or (is_unit_opener(source, first)
                and not has_prior_turn_close(source, enclosing_start, first, question)
                and not header_chronology_mismatch(source, enclosing_start, question, separator)),
            "答疑上下文须从本轮所属帖头或问者起始（不得借用已闭合旧帖头或时间不符的帖头）",
        )
        q_line = source[question - 1].lstrip()
        require(not (post_head(source, question) and not inline_reader(q_line)),
                "questioner 不能使用作者帖头或区段标题")
        require(not re.fullmatch(rf"(?:{STAMP}|{POST_STAMP_LINE})", q_line.strip()),
                "questioner 不能使用单独的时间戳行")
        q_anchor = reader_anchor_tail(q_line) or q_line
        q_dash = re.sub(r"^[-－]{3,}\s*", "", q_line) if dash_turn_text(q_line) else ""
        require(q_anchor.startswith(question_text) or (q_dash and q_dash.startswith(question_text)),
                "questioner 须锚定问者起始，不能使用发言中的词")
        require(question < separator <= target, "问答锚点须按问者、分隔符、答语排列")
        marked_line = source[separator - 1]
        marks = answer_marks(marked_line)
        require(len(marks) == 1 and marks[0].group() == text and not marked_line[:marks[0].start()].strip(),
                "问答分隔符须为行首完整的等号标记")
        readers, in_answer, quote_state = [], False, None
        saw_open_quote, sep_started_answer = False, False
        for i in range(enclosing_start, target + 1):
            line_text = source[i - 1]
            stripped = line_text.strip()
            if MERGED_BOUNDARY.search(stripped) or unheaded_rule_boundary(source, i):
                tail = merged_reader_tail(stripped) if MERGED_BOUNDARY.search(stripped) else ""
                readers = [i] if tail else []
                in_answer = False
                quote_state = None
                saw_open_quote = False
                continue
            if reader_head(source, i) or inline_reader(stripped) or bare_stamp_boundary(source, i):
                if not in_answer and readers and not inline_reader(stripped) and reader_head(source, readers[-1]):
                    cur_ts = reader_turn_stamp(source, readers[-1])
                    cand_ts = reader_turn_stamp(source, i)
                    if cur_ts and cand_ts and cand_ts < cur_ts and (
                        cand_ts[:10] == cur_ts[:10] or bare_stamp_boundary(source, i)
                    ):
                        if quote_state == "author":
                            quote_state = "qa_q"
                        saw_open_quote = True
                        continue
                readers.append(i)
                in_answer = False
                quote_state = None
                saw_open_quote = False
            elif not in_answer and (is_quoted_author_head(source, i) or is_quoted_stamp_author_line(source, i)):
                quote_state = "author"
                saw_open_quote = True
                continue
            elif not in_answer and is_quoted_reader_line(source, i):
                if quote_state == "author":
                    quote_state = "qa_q"
                saw_open_quote = True
                continue
            elif quote_state == "qa_q":
                if turn_answer_start(line_text):
                    quote_state = "qa_a"
                    continue
                if PURE_RULE.match(stripped) or dash_turn_text(line_text):
                    quote_state = None
                    saw_open_quote = False
                    continue
            elif quote_state == "qa_a":
                if PURE_RULE.match(stripped) or dash_turn_text(line_text) or turn_answer_start(line_text):
                    quote_state = None
                    saw_open_quote = False
                    continue
            elif in_answer and dash_turn_text(line_text):
                readers.append(i)
                in_answer = False
                quote_state = None
                saw_open_quote = False
            else:
                if not in_answer and saw_open_quote and (
                    PURE_RULE.match(stripped) or dash_turn_text(line_text) or re.fullmatch(r"[_—]+", stripped)
                ):
                    saw_open_quote = False
            if turn_answer_start(line_text):
                in_answer = True
                quote_state = None
                if i == separator:
                    sep_started_answer = True
        require((not readers or readers[-1] == question)
                and sep_started_answer
                and not (saw_open_quote and next_line <= len(source) and answer_marks(source[next_line - 1]))
                and (readers or first == enclosing_start or (
                    (MERGED_BOUNDARY.search(source[enclosing_start - 1])
                     or unheaded_rule_boundary(source, enclosing_start))
                    and first == question
                ))
                and not any(answer_marks(line) or dash_turn_text(line) or PURE_RULE.match(line.strip())
                            for line in source[separator:target]),
                "section_anchor 须绑定当前问答轮，不能沿用较早的问者或分隔符")
        if not readers:
            prev_sep = next((i for i in range(question - 1, enclosing_start, -1) if answer_marks(source[i - 1])), None)
            scan_from = (prev_sep + 1) if prev_sep is not None else (enclosing_start + 1)
            first_body = next(
                (i for i in range(scan_from, separator)
                 if source[i - 1].strip() and not (
                     prev_sep is None and i <= enclosing_start + 2
                     and re.fullmatch(rf"(?:{STAMP}|{POST_STAMP_LINE})", source[i - 1].strip())
                 )),
                None,
            )
            require(first_body is not None and question == first_body,
                    "无显式读者帖头时，questioner 须锚定本轮首个非空问句行")
        require(
            not any(
                re.fullmatch(POST_STAMP_LINE, source[j - 1].strip())
                or re.search(rf"{PAREN_STAMP}\s*$", source[j - 1].strip())
                for j in range(separator, target)
            ),
            "答语首个收尾时间戳之后的新内容不得归入本轮答语",
        )
        for ln, txt in roles.get("date", []):
            require(valid_qa_date(source, ln, txt, enclosing_start, after_body, question, separator),
                    "答疑 date 标记须锚定本轮作者、当前问者或答语收尾的可见日期时间，不能指向转引或上轮旧时间")
        if not roles.get("date"):
            require(
                not has_visible_qa_date(source, first, last, enclosing_start, after_body, question, separator),
                "本轮上下文窗口内存在可见日期时间，须声明至少一个 date 标记",
            )
        if separator == target:
            exclusions.append((0, marks[0].end()))
        trailing_stamp = re.search(rf"\s*{PAREN_STAMP}\s*$", target_text)
        if trailing_stamp:
            exclusions.append((trailing_stamp.start(), trailing_stamp.end()))
    else:
        require("questioner" not in roles and "answer_separator" not in roles,
                "独立帖不得声明 questioner 或 answer_separator 标记")
        for ln, txt in roles.get("author_byline", []):
            require(valid_author_byline(source, ln, txt, zone, first, None, None),
                    "author_byline 须锚定本帖作者署名位置，不能指向图片说明、编者注或普通正文")
        headers, dates = roles.get("post_header", []), roles.get("date", [])
        require(len(headers) == len(dates) == 1, "独立帖须各声明一个帖头和日期")
        _, title = headers[0]
        stamp_line, stamp = dates[0]
        require(headers[0][0] == first and is_unit_opener(source, first)
                and source[first - 1].lstrip().startswith(title),
                "section_anchor 须锚定本帖的可见帖头")
        inline_date = stamp_line == first and re.fullmatch(PAREN_STAMP, stamp)
        date_line = source[stamp_line - 1].strip()
        expected_date_line = post_date_line(source, first)
        separate_date = (
            expected_date_line is not None
            and stamp_line == expected_date_line
            and re.fullmatch(POST_STAMP_LINE, stamp)
            and date_line.startswith(stamp)
        )
        require(inline_date or separate_date, "独立帖日期须来自帖头同行或紧随其后的独立日期行")
        require(not is_repeated_title_line(source, first, target),
                "帖头紧后的标题复排或拆分标题行不得作为作者原话")
        require(not any(commentary_line_intrusion(source, i, first) for i in range(first, target + 1)),
                "section_anchor 到摘句之间不得跨入可见问答轮或合并边界")
        require(stamp_line < target if separate_date else stamp_line <= target, "帖头与日期须在摘句之前")
        if first == target:
            heading = COMMENTARY_HEAD.match(target_text.lstrip())
            lead = len(target_text) - len(target_text.lstrip())
            tail = target_text[lead + heading.end():].lstrip() if heading else ""
            require(zone == "commentary" and heading and title in heading.group() and stamp in heading.group()
                    and not is_dated_head(target_text.strip()) and not re.match(POST_META, tail),
                    "帖头与日期须在摘句之前；仅可扣除同行解盘的标题和日期")
            exclusions.append((0, lead + heading.end()))
        elif repeated_post_stamp_line(source, target):
            leading_stamp = re.match(rf"\s*{STAMP}", target_text)
            if leading_stamp:
                exclusions.append((0, leading_stamp.end()))
    return exclusions


def spans(value, length, name):
    require(type(value) is list and value, f"{name} 须为非空数组")
    out = []
    for span in value:
        require(type(span) is list and len(span) == 2, f"{name} 的每段须为 [start, end]")
        a, b = span
        integer(a, 0, length - 1, f"{name} 起点")
        integer(b, a + 1, length, f"{name} 终点")
        require(not out or out[-1][1] < a, f"{name} 须递增、不重叠；相邻区间写作一段")
        out.append((a, b))
    return out


def byte_slices(raw_line, text, intervals):
    offsets = [0]
    for char in text:
        offsets.append(offsets[-1] + len(char.encode("utf-8")))
    return [raw_line[offsets[a]:offsets[b]] for a, b in intervals]


def check_demands(items, text, author):
    require(type(items) is list and items, "demands 须为非空数组")
    coverage, seen = set(), set()
    for demand in items:
        require(type(demand) is dict, "demand 须为对象")
        kind = demand.get("kind")
        if kind == "declaration_package":
            keys(demand, "kind revision package source_line quote", "demand")
            pattern(demand["package"], r"B-[1-9][0-9]*", "package")
            integer(demand["source_line"], 1, sys.maxsize, "source_line")
            locator = demand["package"], demand["source_line"]
        elif kind == "literal":
            keys(demand, "kind revision file declaration source_line quote", "demand")
            pattern(demand["file"], r"[A-Za-z][A-Za-z0-9]*\.lean", "file")
            single_line(demand["declaration"], "declaration")
            integer(demand["source_line"], 1, sys.maxsize, "source_line")
            locator = demand["file"], demand["source_line"], demand["declaration"]
        elif kind == "kernel_case":
            keys(demand, "kind revision case_id cite_index statement_ids quote", "demand")
            pattern(demand["case_id"], r"FM60A-[0-9]{3}", "case_id")
            integer(demand["cite_index"], 0, sys.maxsize, "cite_index")
            statements = demand["statement_ids"]
            require(type(statements) is list and statements, "statement_ids 须为非空数组")
            for statement in statements:
                pattern(statement, r"AS[1-9][0-9]*", "statement_id")
            require(len(set(statements)) == len(statements), "statement_ids 重复")
            locator = demand["case_id"], demand["cite_index"]
        else:
            raise ValueError("demand.kind 非法")
        pattern(demand["revision"], r"[0-9a-f]{40}", "demand.revision")
        quote = demand["quote"]
        single_line(quote, "demand.quote")
        identity = kind, demand["revision"], locator, quote
        require(identity not in seen, "demand 重复")
        seen.add(identity)
        # 出现位置不唯一时，由作者区间消歧；仍有两处命中则拒收。
        matches = [
            (i, i + len(quote))
            for a, b in author
            for i in range(a, b - len(quote) + 1)
            if text.startswith(quote, i)
        ]
        require(len(matches) == 1, "需求摘句须唯一、连续地落在一个作者区间内")
        coverage.update(range(*matches[0]))
    require(coverage == {i for a, b in author for i in range(a, b)},
            "作者区间含未被实际需求摘句覆盖的字符")


def check_row(row, corpus, tier1, seen):
    keys(row, "schema corpus_fingerprint lesson line zone context speaker_basis quote_spans "
              "author_spans author_text_sha256 demands", "候选")
    require(row["schema"] == SCHEMA, "schema 不符")
    require(row["corpus_fingerprint"] == FINGERPRINT, "条目语料指纹不符")
    lesson, line, zone = row["lesson"], row["line"], row["zone"]
    pattern(lesson, LESSON, "lesson")
    require(lesson in corpus, "课号在语料中不存在")
    raw_lines = corpus[lesson].split(b"\n")
    if not raw_lines[-1]:
        raw_lines.pop()
    integer(line, 1, len(raw_lines), "line")
    address = lesson, line
    require(address not in tier1, "课行与 790 条正文区准入表冲突")
    require(address not in seen, "批内课行重复")
    require(type(zone) is str and zone in ZONES, "zone 非法")
    source = [raw.decode("utf-8") for raw in raw_lines]
    after_body, body_boundary = body_partition(lesson, source, line)
    raw_line, text = raw_lines[line - 1], source[line - 1]
    excluded = check_context(row["context"], source, line, zone, after_body, body_boundary)
    single_line(row["speaker_basis"], "speaker_basis")
    quotes = spans(row["quote_spans"], len(text), "quote_spans")
    author = spans(row["author_spans"], len(text), "author_spans")
    require(all(any(x <= a and b <= y for x, y in quotes) for a, b in author),
            "每段 author_spans 须完整落在一段 quote_spans 内")
    require(all(b <= x or y <= a for a, b in author for x, y in excluded),
            "作者区间与标出的排除文字重叠")
    quote_bytes, author_bytes = (byte_slices(raw_line, text, intervals) for intervals in (quotes, author))
    for intervals, parts in ((quotes, quote_bytes), (author, author_bytes)):
        require(parts == [text[a:b].encode("utf-8") for a, b in intervals], "UTF-8 逐段回建失败")
    pattern(row["author_text_sha256"], HEX64, "author_text_sha256")
    require(sha256(b"".join(author_bytes)).hexdigest() == row["author_text_sha256"], "作者文字 SHA-256 不符")
    check_demands(row["demands"], text, author)
    seen.add(address)


def check(root):
    corpus = load_corpus(root)
    tier1 = load_tier1(root)
    seen = set()
    for i, row in enumerate(jsonl((root / BATCH).read_bytes(), BATCH, 1, MAX_BATCH), 1):
        try:
            check_row(row, corpus, tier1, seen)
        except ValueError as exc:
            address = f"{row.get('lesson')}:{row.get('line')}" if isinstance(row, dict) else "?"
            raise ValueError(f"{BATCH}:{i} ({address})：{exc}") from exc
    return len(seen)


def main():
    if len(sys.argv) != 1:
        print("用法：python3 -I formal_math/sources/admit-tier2/check_tier2.py", file=sys.stderr)
        return 2
    try:
        count = check(Path(__file__).resolve().parents[3])
    except OSError as exc:
        print(f"无法运行：{exc}", file=sys.stderr)
        return 2
    except ValueError as exc:
        print(f"不符：{exc}", file=sys.stderr)
        return 1
    print(f"FM-09c 机检通过：{count} 条候选，语料指纹与作者字节相符，与 {TIER1_COUNT} 条正文区零冲突。")
    return 0


if __name__ == "__main__":
    sys.exit(main())
