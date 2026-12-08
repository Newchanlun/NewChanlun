"""在独立克隆里比较此批公开声明。输入只取固定提交的 Git blob。"""
from collections import Counter
from pathlib import Path
import re
import subprocess

HEAD = "9b1e4a171d8c430438e5b320117855f481cb56a3"
EARLY = "2128f2267a8d7f89f070e3595f865651ce8cd38b"
LATE = "d395dc1a1beaafa2acd56bb5c6edc16a023a3963"
pairs = [
    ("Fm20Frozen", "Chan/Proofs/CenterBasics", EARLY, (73, 1, 0)),
    ("Fm20Witnesses", "ChanTest/CenterBasicsWitnesses", EARLY, (11, 9, 0)),
    ("Fm30Frozen", "Chan/Proofs/KlineBasics", EARLY, (27, 2, 0)),
    ("Fm30Witnesses", "ChanTest/KlineBasicsWitnesses", EARLY, (6, 9, 0)),
    ("Fm40aFrozen", "Chan/Proofs/ProxyKernel", EARLY, (62, 4, 0)),
    ("Fm40aWitnesses", "ChanTest/ProxyKernelWitnesses", EARLY, (3, 6, 0)),
    ("Fm40bFrozen", "Chan/Proofs/StructImpulseBasics", LATE, (60, 11, 1)),
    ("Fm40bWitnesses", "ChanTest/StructImpulseWitnesses", LATE, (23, 14, 0)),
]

def blob(spec):
    return subprocess.check_output(["git", "show", spec]).decode()

def strip_comments(src):
    # 留下换行和非注释源文本；本批声明不含字符串记号。
    out = []
    depth = i = 0
    while i < len(src):
        if src.startswith("/-", i):
            depth += 1
            i += 2
            out.append(" ")
        elif depth and src.startswith("-/", i):
            depth -= 1
            i += 2
        elif not depth and src.startswith("--", i):
            end = src.find("\n", i)
            i = end if end >= 0 else len(src)
        else:
            if not depth or src[i] == "\n":
                out.append(src[i])
            i += 1
    assert depth == 0
    code = "".join(out)
    assert '"' not in code
    return code

def declarations(code):
    # 按本批源文件的列首命令分块，缩进续行和方程分支属于上一条命令。
    blocks = re.split(r"(?m)(?=^[^\s|])", code)
    ans = {}
    for block in blocks:
        m = re.match(r"(?:noncomputable\s+)?(theorem|def|abbrev)\s+([^\s:(\[{]+)", block)
        if m:
            key = (m[1], m[2])
            assert key not in ans, key
            ans[key] = " ".join(block.split())
    return ans

bad = []
total = Counter()
evens = ("def", "evens")
for frozen, dest, rev, counts in pairs:
    a = strip_comments(blob(f"{rev}:pack/w4-stmts/{frozen}.lean"))
    b = strip_comments(blob(f"{HEAD}:formal_math/{dest}.lean"))
    ns = rf"(?m)^namespace {re.escape(dest.replace('/', '.'))}$"
    assert re.search(ns, a) and re.search(ns, b)
    fa, hb = declarations(a), declarations(b)
    n = Counter(k for k, _ in hb)
    assert (n["theorem"], n["def"], n["abbrev"]) == counts
    total.update(n)
    missing = set(fa) - set(hb)
    extra = set(hb) - set(fa)
    expected_missing = {evens} if frozen == "Fm20Witnesses" else set()
    if missing != expected_missing or extra:
        bad.append((dest, "名字差异", sorted(missing), sorted(extra)))
    if frozen == "Fm20Frozen":
        target_evens = hb[evens]
    if frozen == "Fm20Witnesses":
        assert fa[evens] == target_evens
        assert "public import Chan.Proofs.CenterBasics" in b.splitlines()
        assert "open Chan.Proofs.CenterBasics (evens)" in b.splitlines()
        assert "(z.zSegs = evens z.cover)" in hb["theorem", "zSegs_ne_evens_nonalternating"]
    mismatched = []
    for key in sorted(fa.keys() & hb.keys()):
        old, new = fa[key], hb[key]
        if old == new:
            continue
        if key[0] == "theorem":
            # 用冻结件的末尾占位确定签名边界，不在签名内部遇到 := 时截断。
            suffix = re.search(r" := (?:by )?sorry$", old)
            if suffix and new.startswith(old[:suffix.start()] + " := "):
                continue
        mismatched.append(key)
        print("声明文本不符", dest, key, "\n冻结:", old, "\n当前:", new)
    if mismatched:
        bad.append((dest, mismatched))
    print(f"{frozen} -> {Path(dest).name}: 当前 {counts}；冻结独有 {sorted(missing)}；"
          f"当前独有 {sorted(extra)}；共有声明文本差异 {len(mismatched)}")
print("当前合计", dict(total), "；异常", bad)
if bad:
    raise SystemExit(1)
