from collections import Counter
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
REPO = ROOT / "work/repo"
OLD = "9bbd5f71b2af733c5e9c64d79ef25bf1083bb7e9"
HEAD = "24406795d6721335de235a76eb2973e5b7891320"
LIST = ".github/devskim-reviewed-1488.json"
LAB = "formal_lab/lake-manifest.json"
MATH = "formal_math/lake-manifest.json"

def need(test, msg):
    if not test:
        raise SystemExit(msg)

def blob(rev, path):
    return subprocess.check_output(["git", "show", f"{rev}:{path}"], cwd=REPO)

def pairs(items):
    obj = dict(items)
    need(len(obj) == len(items), "JSON 含重复字段")
    return obj

def parse(data):
    return json.loads(data, object_pairs_hook=pairs)

def compact(data, sort=False):
    return json.dumps(data, separators=(",", ":"), sort_keys=sort, ensure_ascii=False)

def entry(table, path):
    found = [v for v in table["files"] if v["path"] == path]
    need(len(found) == 1, "所需路径条目不唯一")
    return found[0]

def listing():
    old, raw = parse(blob(OLD, LIST)), blob(HEAD, LIST)
    new = parse(raw)
    need(raw == (compact(new) + "\n").encode(), "不是紧凑单行 JSON 加 LF")
    need(all(e["path"] != LAB for e in old["files"]), "父提交已有该条目")
    restored = deepcopy(new)
    addition = entry(restored, LAB)
    restored["files"].remove(addition)
    need(compact(restored, True) == compact(old, True), "移除新增项后与旧清单不等")
    print(f"files: {len(old['files'])} -> {len(new['files'])}；移除唯一新增项后整份 JSON 语义相同，原条目顺序保留。紧凑单行，末尾一个 LF。")

def binding():
    manifest = blob(HEAD, LAB)
    new = entry(parse(blob(HEAD, LIST)), LAB)
    digest = sha256(manifest)
    need(new["sha256_bytes"] == list(digest.digest()), "文件 SHA-256 不符")
    need([x["rule"] for x in new["results"]] == ["DS173237"] * 9, "结果数或规则不符")
    print(f"冻结 manifest SHA-256 = {digest.hexdigest()}；与 sha256_bytes 逐字节相同；results 恰含 9 条 DS173237。")

def git_deps(packages):
    return [(p["name"], p["url"], p["rev"]) for p in packages if p["type"] == "git"]

def snippets():
    data = blob(HEAD, LAB).decode()
    lines = data.splitlines()
    deps = git_deps(parse(data)["packages"])
    ref_deps = git_deps(parse(blob(HEAD, MATH))["packages"])
    need(len(deps) == len({name for name, url, rev in deps}) == 9, "Git 依赖不是九个不同的包")
    need(deps == ref_deps, "与 formal_math 的依赖或 rev 对不上")
    reviewed = entry(parse(blob(OLD, LIST)), MATH)
    need([x["rule"] for x in reviewed["results"]] == ["DS173237"] * 9, "旧清单的参照项不是九条同规则记录")
    by_rev = {rev:name for name, url, rev in deps}
    results = [r for run in parse((ROOT / "scan/devskim-results.sarif").read_bytes())["runs"] for r in run["results"]]
    seen = []
    for result in results:
        need(result["ruleId"] == "DS173237" and len(result["locations"]) == 1, "规则或位置数不符")
        point = result["locations"][0]["physicalLocation"]
        need(point["artifactLocation"]["uri"] == LAB, "命中目标路径不符")
        r = point["region"]
        n, s, e = r["startLine"], r["startColumn"], r["endColumn"]
        need(r["endLine"] == n, "不是单行片段")
        line = lines[n - 1]
        snippet = r["snippet"]["text"]
        offset, size = r["charOffset"], r["charLength"]
        need(snippet == data[offset:offset + size] and data.count("\n", 0, offset) + 1 == n, "SARIF 绝对位置或行号不符")
        col = offset - data.rfind("\n", 0, offset)
        need(line[col-1:col-1+size] == snippet, "片段不在命中行")
        if (s, e) != (col, col + size):
            print(f"列号观察：第 {n} 行，SARIF 为 [{s},{e})，按一基列计数实际为 [{col},{col+size})；charOffset 与 charLength 精确。")
        need(re.fullmatch(r'\s*"rev"\s*:\s*"[0-9a-f]{40}"\s*,?\s*', line), "命中行不是 Git rev 字段")
        need(re.fullmatch(r'"[0-9a-f]{40}"', snippet), "片段不是引号内的 40 位提交号")
        rev = json.loads(snippet)
        need(rev in by_rev, "没有对应的依赖")
        seen.append((n, rev))
    need(Counter(rev for n, rev in seen) == Counter(rev for name, url, rev in deps), "九个片段与九个依赖不是一一对应")
    for n, rev in sorted(seen):
        print(f"第 {n} 行：{by_rev[rev]} 的 rev；与 formal_math 同包一致。")
    return deps

def upstream():
    deps = git_deps(parse(blob(HEAD, LAB))["packages"])
    official = git_deps(parse((ROOT / "mathlib-upstream.json").read_bytes())["packages"])
    official += [("mathlib", "https://github.com/leanprover-community/mathlib4.git", (ROOT / "mathlib-tag.txt").read_text().strip())]
    def normalize(rows):
        return {(n, u.removesuffix(".git"), v) for n, u, v in rows}
    need(normalize(official) == normalize(deps), "上游标签和公开清单与九项依赖不完全吻合")
    print("mathlib 的 rev 与公开标签 v4.36.0 的提交相同；其余八个 rev 均与该标签发布的 lake-manifest.json 按包名、仓库和提交逐项相同。")

{"清单":listing, "绑定":binding, "片段":snippets, "上游":upstream}[sys.argv[1]]()
