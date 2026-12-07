#!/usr/bin/env python3
"""从 #2337 冻结引用源重建缺录清单；不读取任何归属标注。"""

import argparse
from collections import Counter, defaultdict
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve()
ROOT = HERE.parents[3]
MAIN = "9e658f8ed2a578e534bd7bb80ae3526a41069411"
REGISTER = "77c6aa6eb86ced320ea7d2e15a20087c4fa63922"
BLOG = Path("docs/chanlun/text/blog")
ADMIT = "formal_math/sources/admit/"
TABLE = ADMIT + "candidate/tier1_candidate.jsonl"
LEDGER = "fm09-register/tmp/ledger_final.jsonl"
FINGERPRINT = "b6a35574ed6db3625da6d18f4e11c8976874ba66b0e888362e1769483f0c0a0d"
# 无 ↑正文 界标时沿用登记册 lib.py 的正文区末行；另外五课没有课后区。
BODY_END = {"004": 22, "006": 24, "046": 35, "085": 50}
REGISTER_DOC = "fm09-register/FM-09-原典登记册.md"
PLAN = "fm09-register/FM-MASTER-PLAN-v2.md"
PACKS = {
    "pack/fm10c": "951a22fb28d0bbc682653b96aee7bc7ed7ded901",
    "pack/fm10d": "0bde991c1797e3d4baadaca235b2958578c0b4d4",
    "pack/fm10e": "3c1fd5e022a34bfd9683e28a86569ad81f0b6cfa",
}
RULINGS = "a7d769b328f57665d87c38ca66f4930b87511f2a"
COLLISION = "8f07a67b93956cabd65c33ac93e131e8555bf985"
RULINGS_DOC = "evidence/2320-fable-rulings/RULINGS.md"
COLLISION_DOC = "evidence/2320-fm10c-collision/COLLISION-REPORT.md"
PACK_C_DOC = "pack/fm10c/citations.jsonl"
REQUIRED = {("018", 26): (REGISTER, PLAN), ("018", 36): (PACKS["pack/fm10c"], PACK_C_DOC)}
# 接受既有课行简写、博文文件名和带课号的中文引用格式。续行号须有明确的同课分隔符；
# 若分隔符后的数字本身又带冒号，那是下一条完整的课行引用。
HWS = r"[^\S\r\n]"
HWS_TICK = r"(?:[^\S\r\n]|`)"
BLOG_DIR = r"(?:(?:\./)?docs/chanlun/text/blog/)"
CITE = re.compile(
    rf"(?<![0-9A-Za-z_])(?:"
    rf"(?P<lesson>[01][0-9]{{2}})(?P<filename>-第[0-9]+课\.md)?{HWS}*[:：]{HWS}*"
    rf"|(?:第{HWS}*)?(?P<chinese>[0-9]{{1,3}}){HWS}*课{HWS_TICK}*[:：]{HWS}*)"
    r"(?P<line>[0-9]{1,4})(?![0-9])"
)
CONTINUATION = re.compile(
    rf"{HWS_TICK}*(?P<sep>[/／、–—~～至－-]){HWS_TICK}*(?:[:：]{HWS}*)?"
    rf"(?P<line>[0-9]{{1,4}})(?![0-9]|{HWS}*[:：.]|{HWS}*[-－]{HWS}*第|{HWS}*课)"
)
FULL_CONTINUATION = re.compile(
    rf"{HWS_TICK}*(?P<sep>[/／、–—~～至－-]){HWS_TICK}*(?:"
    rf"(?:{BLOG_DIR})?(?P<lesson>[01][0-9]{{2}})(?P<filename>-第[0-9]+课\.md){HWS}*[:：]{HWS}*"
    rf"|(?P<bare_lesson>[01][0-9]{{2}}){HWS}*[:：]{HWS}*"
    rf"|(?:第{HWS}*)?(?P<chinese>[0-9]{{1,3}}){HWS}*课{HWS_TICK}*[:：]{HWS}*)"
    r"(?P<line>[0-9]{1,4})(?![0-9])"
)
RANGE_SEPARATORS = frozenset("–—~～至－-")


def git(*args):
    return subprocess.check_output(
        ["git", *args], cwd=ROOT, env={**os.environ, "GIT_NO_REPLACE_OBJECTS": "1"}
    ).decode("utf-8")


def blob(rev, path):
    return git("show", f"{rev}:{path}")


def files(rev, *roots):
    return git("ls-tree", "-rz", "--name-only", rev, "--", *roots).split("\0")[:-1]


def jsonl(raw):
    def unique_object(pairs):
        record = dict(pairs)
        if len(record) != len(pairs):
            raise ValueError("JSON 对象键重复")
        return record

    return [json.loads(line, object_pairs_hook=unique_object)
            for line in raw.removesuffix("\n").split("\n")] if raw else []


def sha256(raw):
    return hashlib.sha256(raw).hexdigest()


def load_corpus():
    entries, corpus = [], {}
    for p in sorted((ROOT / BLOG).glob("*.md"), key=lambda p: p.name.encode("utf-8")):
        data = p.read_bytes()
        entries.append(f"{sha256(data)}  {p.name}\n")
        if re.match(r"^[0-9]{3}-", p.name):
            lesson = p.name[:3]
            if lesson in corpus:
                raise ValueError(f"{lesson} 课文件不唯一")
            corpus[lesson] = (str(BLOG / p.name), data.decode("utf-8").split("\n"))
    actual = sha256("".join(entries).encode("utf-8"))
    stored = blob(MAIN, ADMIT + "CORPUS_FINGERPRINT").split()[0]
    if actual != FINGERPRINT or stored != FINGERPRINT:
        raise ValueError(f"语料指纹不符：工作区 {actual}，主线钉选 {stored}")
    return corpus


def body_ends(corpus):
    return {
        lesson: next(
            (n - 1 for n, line in enumerate(lines, 1) if "↑正文" in line),
            BODY_END.get(lesson, len(lines)),
        )
        for lesson, (_, lines) in corpus.items()
    }


def sources():
    yield REGISTER, REGISTER_DOC, "register"
    yield REGISTER, PLAN, "handbook"
    for path in files(MAIN, "formal_math/formalization.yaml", "formal_math/Chan",
                      ".chanlun/definitions", "CONTEXT.md", "docs/adr"):
        if path.endswith((".lean", ".md", ".yaml")):
            area = "formal_math" if path.startswith("formal_math/") else "canon"
            yield MAIN, path, area
    for directory, rev in PACKS.items():
        for path in files(rev, directory):
            if path.endswith((".md", "/citations.jsonl")):
                yield rev, path, "pack"
    yield RULINGS, RULINGS_DOC, "pack"
    yield COLLISION, COLLISION_DOC, "pack"


def references(text, corpus):
    for match in CITE.finditer(text):
        lesson = match["lesson"] or match["chinese"].zfill(3)
        if lesson not in corpus:
            continue
        if match["filename"] and not corpus[lesson][0].endswith(lesson + match["filename"]):
            continue
        first = int(match["line"])
        end = match.end()
        items = {first}
        while True:
            fmore = FULL_CONTINUATION.match(text, end)
            if fmore:
                flesson = fmore["lesson"] or fmore["bare_lesson"] or fmore["chinese"].zfill(3)
                if flesson == lesson and (not fmore["filename"] or corpus[lesson][0].endswith(lesson + fmore["filename"])):
                    last = int(fmore["line"])
                    if fmore["sep"] in RANGE_SEPARATORS and first <= last:
                        items.update(range(first, last + 1))
                    else:
                        items.add(last)
                    first, end = last, fmore.end()
                    continue
                break
            more = CONTINUATION.match(text, end)
            if more:
                last = int(more["line"])
                if more["sep"] in RANGE_SEPARATORS and first <= last:
                    items.update(range(first, last + 1))
                else:
                    items.add(last)
                first, end = last, more.end()
                continue
            break
        for line in sorted(items):
            yield (lesson, line), text[match.start():end]


def exclusions():
    ledger = jsonl(blob(REGISTER, LEDGER))
    table = jsonl(blob(MAIN, TABLE))
    ledger_ids = {row["id"] for row in ledger}
    ledger_keys = [(k, int(n)) for row in ledger for k, n in [row["cite"].split(":")]]
    admitted = [(row["id"], row["lesson"], row["line"]) for row in table]
    expected = [(r["id"], *key) for r, key in zip(ledger, ledger_keys) if r["who"] == "正文"]
    if len(ledger) != 1604 or len(ledger_ids) != 1604 or len(table) != 790 or admitted != expected:
        raise ValueError("冻结台账与现行准入表的条数、id 或正文课行不符")
    return set(ledger_keys) | {(k, n) for _, k, n in admitted}, max(ledger_ids)


def discover(corpus):
    tracked, last_id = exclusions()
    ends = body_ends(corpus)
    found = defaultdict(dict)
    stats = Counter()
    for rev, path, area in sources():
        stats[area] += 1
        for number, text in enumerate(blob(rev, path).split("\n"), 1):
            for key, token in references(text, corpus):
                lesson, line = key
                if not 1 <= line <= ends[lesson] or not corpus[lesson][1][line - 1].strip():
                    continue
                if key in tracked:
                    continue
                found[key].setdefault((rev, path, number), {
                    "rev": rev, "path": path, "line": number, "ref": token, "area": area,
                })

    for key, origin in REQUIRED.items():
        if not any((s["rev"], s["path"]) == origin for s in found.get(key, {}).values()):
            raise ValueError(f"已知缺录 {key[0]}:{key[1]} 未从指定引用源检出")

    rows = []
    for ident, (lesson, line) in enumerate(sorted(found), start=last_id + 1):
        path, lines = corpus[lesson]
        rows.append({
            "id": ident, "lesson": lesson, "line": line, "source_path": path,
            "quote": lines[line - 1], "references": list(found[lesson, line].values()),
        })
    return rows, stats


def selftest_references(corpus):
    cases = [
        ("第54课:54 至 54课:58", {("054", n) for n in range(54, 59)}),
        ("第54课:54 至 第54课:58", {("054", n) for n in range(54, 59)}),
        ("033:24/54课:56", {("033", 24), ("054", 56)}),
        ("033:24/054:56", {("033", 24), ("054", 56)}),
        ("033:24/54课", {("033", 24)}),
        ("033:24 至 033:30", {("033", n) for n in range(24, 31)}),
        ("033:24\u3000至\u3000033:30", {("033", n) for n in range(24, 31)}),
        ("033:24\u3000至\u3000054:58", {("033", 24), ("054", 58)}),
        ("033:24\t至\t30", {("033", n) for n in range(24, 31)}),
        ("033:24 至 30", {("033", n) for n in range(24, 31)}),
        ("054-第54课.md:54 至 054-第54课.md:58", {("054", n) for n in range(54, 59)}),
        ("docs/chanlun/text/blog/033-第33课.md:24 至 docs/chanlun/text/blog/033-第33课.md:30", {("033", n) for n in range(24, 31)}),
        ("`docs/chanlun/text/blog/033-第33课.md:24`\u3000至\u3000`docs/chanlun/text/blog/033-第33课.md:30`", {("033", n) for n in range(24, 31)}),
        ("docs/chanlun/text/blog/033-第33课.md:24 至 docs/chanlun/text/blog/054-第54课.md:58", {("033", 24), ("054", 58)}),
        ("033:24/docs/chanlun/text/blog/054-第54课.md:56", {("033", 24), ("054", 56)}),
        ("033:24\n- 033:30", {("033", 24), ("033", 30)}),
        ("033:24/033:26 至 033:30/32", {("033", n) for n in (24, 26, 27, 28, 29, 30, 32)}),
    ]
    for sample, expected in cases:
        actual = {key for key, _ in references(sample, corpus)}
        if actual != expected:
            raise ValueError(f"解析器自检失败 {sample!r}：实得 {sorted(actual)}，期望 {sorted(expected)}")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    mode = ap.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true", help="只读；跑解析器自检并与封存清单逐字节比较")
    mode.add_argument("--write", action="store_true", help="写出 missing_lines.jsonl")
    mode.add_argument("--selftest", action="store_true", help="只跑范围与续行解析器回归自检")
    args = ap.parse_args()
    try:
        corpus = load_corpus()
        selftest_references(corpus)
        if args.selftest:
            print("解析器回归自检通过（17 组用例，含全角空格、正本路径前缀、中文课号范围与跨课/跨行负例）")
            return 0
        rows, stats = discover(corpus)
        actual = "".join(json.dumps(r, ensure_ascii=False) + "\n" for r in rows).encode("utf-8")
        target = HERE.parent / "missing_lines.jsonl"
        if args.check:
            if target.read_bytes() != actual:
                raise ValueError("missing_lines.jsonl 与冻结输入重建结果不符")
        else:
            target.write_bytes(actual)
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        print(f"缺录发现失败：{exc}", file=sys.stderr)
        return 1
    areas = "、".join(f"{k} {v}" for k, v in stats.items())
    print(f"查过 {sum(stats.values())} 个引用文件（{areas}）")
    print(f"台账 1604 条、准入 790 条；缺录 {len(rows)} 行、{sum(len(r['references']) for r in rows)} 处文件行")
    print(f"018:26、018:36 均由指定来源检出；语料指纹 {FINGERPRINT}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
