#!/usr/bin/env python3
"""precheck.py 的自测：在临时目录（跟随 TMPDIR）现造 git 仓库，逐例断言退出码与规则码集合。

用法：selftest.py            跑全部用例，全过退 0，否则退 1
      selftest.py --mutants  先断言未改弱的副本全过，再断言 MUTANTS 里每种弱化各自被至少一例抓住
输出一律按 UTF-8 字节写文件描述符，不经 print。
"""
import ctypes
import functools
import importlib.util
import json
import os
import re
import selectors
import shlex
import shutil
import signal
import stat
import subprocess
import sys
import tempfile
import time

sys.dont_write_bytecode = True

HERE = os.path.dirname(os.path.abspath(__file__))
PRECHECK = os.path.join(HERE, "precheck.py")
GREEN_LINE = re.compile(rb"^PRECHECK GREEN OK [0-9a-f]{40}(?:[0-9a-f]{24})? role=(?:decl|proof|audit|infra|-)$")
_OBJ_TOKEN = rb"(?:[!-\[\]-~]|\\x(?:[01][0-9a-f]|20|5c|7f|[89a-f][0-9a-f]))+"
RED_LINE = re.compile(rb"^PRECHECK RED ([A-Z0-9_]+) (" + _OBJ_TOKEN + rb") ([^\r\n]+)$")
FAULT_LINE = re.compile(rb"^PRECHECK FAULT ([A-Z0-9_]+) (" + _OBJ_TOKEN + rb") ([^\r\n]+)$")
MAX_RECORD_BYTES = 4096


def _match_diag_line(pattern, body):
    """核验 RED/FAULT 单行记录：对象栏只允许规范可见 ASCII 与规范小写 \\xNN 转义（绝不放行裸反斜杠），说明栏须为无 NUL 的合法 UTF-8。"""
    m = pattern.fullmatch(body)
    if not m:
        return None
    msg_b = m.group(3)
    if b"\x00" in msg_b:
        return None
    try:
        msg_b.decode("utf-8")
    except UnicodeDecodeError:
        return None
    return m
FM = "formal_math/"
_CALLER_TMPDIR = tempfile.gettempdir()
GENV = {"PATH": os.environ.get("PATH", os.defpath), "LC_ALL": "C", "TMPDIR": _CALLER_TMPDIR,
        "GIT_CONFIG_NOSYSTEM": "1", "GIT_CONFIG_GLOBAL": os.devnull, "GIT_AUTHOR_NAME": "t",
        "GIT_AUTHOR_EMAIL": "t@t", "GIT_COMMITTER_NAME": "t", "GIT_COMMITTER_EMAIL": "t@t",
        "GIT_AUTHOR_DATE": "@0 +0000", "GIT_COMMITTER_DATE": "@0 +0000"}
# 子进程用可编码的环境跑，并透传调用方选定的 TMPDIR；ASCII 用例另设。
RUN_ENV = {"PATH": GENV["PATH"], "LC_ALL": "C.UTF-8", "TMPDIR": _CALLER_TMPDIR}


def host_git_version(timeout=10.0):
    out = subprocess.check_output(["git", "--version"], env=GENV, timeout=timeout).strip()
    m = re.fullmatch(rb"git version ([0-9]+)\.([0-9]+)\.([0-9]+)(?:[ .-][^\r\n]*)?", out)
    return tuple(map(int, m.groups())) if m else (0, 0, 0)


def out(text):
    data = text.encode("utf-8")
    while data:
        data = data[os.write(1, data):]


def git(repo, *args, data=None, timeout=30.0):
    p = subprocess.run(["git", "-C", repo, *args], input=data, env=GENV, capture_output=True, check=True, timeout=timeout)
    return p.stdout


class Repo:
    """用底层命令造树与提交，能造出空子树、子模块、符号链接、怪名字。"""

    def __init__(self, path):
        self.path = path
        os.makedirs(path)
        git(path, "init", "-q")

    def blob(self, data):
        return git(self.path, "hash-object", "-w", "--stdin", data=data).strip()

    def entry(self, value):
        """(原始模式, 类型, 对象)。dict 是子树；list 是按给定顺序原样写的子树（可重复、乱序、名字含 /）；
        (模式, 内容) 按给定的原始模式写，内容是 dict/list 时为子树，模式 160000 时内容是提交对象名。"""
        if isinstance(value, Body):
            return b"40000", b"tree", git(self.path, "hash-object", "-t", "tree", "-w", "--literally", "--stdin",
                                          data=bytes(value)).strip()
        if isinstance(value, tuple):
            mode, inner = value
            if mode == b"160000":
                return mode, b"commit", inner
            if inner is COMMIT_OBJ:  # 用给定模式指向一个真实存在的提交对象
                return mode, b"commit", self.commit({}).encode()
            if inner is MISSING:  # 用给定模式指向一个仓库里没有的对象
                return mode, b"blob", b"2" * 40
            if inner is TREE_LIKE_BLOB:
                # 对象类型是 blob，但内容恰好是含一条文件记录的合法树对象字节。
                return mode, b"blob", self.blob(b"100644 A.lean\0" + bytes.fromhex(self.blob(MOD).decode()))
            return (mode,) + (self.entry(inner)[1:] if isinstance(inner, (dict, list)) else (b"blob", self.blob(inner)))
        if isinstance(value, dict):
            return b"40000", b"tree", self.raw([(n, value[n]) for n in sorted(value, key=lambda n: gitkey(n, value[n]))])
        if isinstance(value, list):
            return b"40000", b"tree", self.raw(value)
        return b"100644", b"blob", self.blob(value)

    def raw(self, items):
        """直接写树对象的原始字节，不经 mktree 的整理。"""
        body = b"".join(b"%s %s\0%s" % (e[0], n, bytes.fromhex(e[2].decode()))
                        for e, n in ((self.entry(v), n) for n, v in items))
        return git(self.path, "hash-object", "-t", "tree", "-w", "--literally", "--stdin", data=body).strip()

    def commit(self, files, parent=None):
        """files: {路径: 值}；键 b"" 给出根树的原始条目表，值为 KEEP 的条目取自其余路径拼出的子树。"""
        spec, root = {}, files.get(b"")
        for path, value in files.items():
            if path:
                node, parts = spec, path.split(b"/")
                for part in parts[:-1]:
                    node = node.setdefault(part, {})
                node[parts[-1]] = value
        tree = self.raw([(n, keep(v, spec.get(n))) for n, v in root]) if root else self.entry(spec)[2]
        args = ["commit-tree", tree.decode(), "-m", "c"] + (["-p", parent] if parent else [])
        return git(self.path, *args).strip().decode()


KEEP, COMMIT_OBJ, MISSING, TREE_LIKE_BLOB = object(), object(), object(), object()


class Body(bytes):
    """树对象的原始字节，原样写入，用来造截断、空名、错位模式等无法逐条构造的树。"""


def keep(value, original):
    """KEEP 取原值；(模式, KEEP) 取原值并换成给定的原始模式。"""
    if value is KEEP:
        return original
    return (value[0], original) if isinstance(value, tuple) and value[1] is KEEP else value


def gitkey(name, value):
    tree = isinstance(value, (dict, list)) or isinstance(value, tuple) and isinstance(value[1], (dict, list))
    return name + b"/" if tree else name


def b(s):
    return s.encode("utf-8") if isinstance(s, str) else s


BASE = {b(k): b(v) for k, v in {
    FM + "lakefile.toml": "name = \"Chan\"\n", FM + "lake-manifest.json": "{}\n", FM + "lean-toolchain": "v4\n",
    FM + "README.md": "r\n", FM + "HISTORY.md": "h\n", FM + "statement-lock.json": "{}\n",
    FM + "formalization.yaml": "{}\n", FM + "Chan.lean": "module\n", FM + "Chan/Defs/A.lean": "module\n",
    FM + "Chan/Thm/B.lean": "module\n", FM + "Chan/Audit/Math/C.lean": "module\n",
    FM + "ChanTest/T.lean": "module\n", FM + "ChanTest/Probe.lean": "module\n", FM + "ChanExplore/E.lean": "module\n",
    FM + "verification/run_gates.py": "x\n", FM + "verification/garbage-signoffs.yaml": "{}\n",
    FM + "verification/must_red/x/Bad.lean": "module\n", FM + "sources/s.md": "s\n",
    "scripts/fm_env.sh": "e\n", ".github/workflows/formal-math.yml": "w\n", ".github/workflows/ci.yml": "c\n",
    "rust/lib.rs": "r\n", "README.md": "r\n"}.items()}
X = b"changed\n"
EXEC, LINK, EMPTY = (b"100755", b"module\n"), (b"120000", b"B.lean"), {}
F = FM.encode()
GITLINK = (b"160000", b"1" * 40)

MOD = b"module\n"
TRUSTED_LIST = [F + b"lakefile.toml", F + b"lake-manifest.json", F + b"lean-toolchain", F + b"ChanTest/Probe.lean",
                b"scripts/fm_env.sh", b".github/workflows/formal-math.yml"]


def as_raw(prefix, override):
    """把 BASE 里 prefix 目录改成按 git 顺序原样写的树，override 覆盖或追加其直接子条目（值为 None 删除）。"""
    sub = {}
    for k, v in BASE.items():
        if k.startswith(prefix + b"/"):
            node, parts = sub, k[len(prefix) + 1:].split(b"/")
            for part in parts[:-1]:
                node = node.setdefault(part, {})
            node[parts[-1]] = v
    sub.update({n: keep(v, sub.get(n)) for n, v in override.items()})
    items = sorted(((n, v) for n, v in sub.items() if v is not None), key=lambda e: gitkey(*e))
    return {**{k: None for k in BASE if k.startswith(prefix + b"/")}, prefix: items}


def root_raw(insert, before=True):
    """根树原样写：在 formal_math 条目前（或后）插一条同名条目。"""
    names = sorted({k.split(b"/")[0] for k in BASE}, key=lambda n: n + b"/" if n != b"README.md" else n)
    items = []
    for n in names:
        if n == F[:-1] and before:
            items.append((n, insert))
        items.append((n, KEEP))
        if n == F[:-1] and not before:
            items.append((n, insert))
    return items


def root_edit(name, value):
    """根树原样写，只把 name 那一条换成 value。"""
    return {b"": [(n, value if n == name else KEEP) for n, v in root_raw(None) if v is KEEP]}


NO_FM_ENV = {b"scripts/fm_env.sh": None, b"scripts/other.sh": b"o\n"}
WF_040755 = as_raw(b".github", {b"workflows": (b"040755", KEEP)})
NO_FM = {k: None for k in BASE if k.startswith(F)}
EVIL = [as_raw(F + b"sources", {b"evil.md": (b"100644", v)}) for v in ({b"a": X}, COMMIT_OBJ, MISSING)]
NOFM_NOSCRIPTS = {**NO_FM, b"scripts/fm_env.sh": None}
NOFM_NOGH = {**NO_FM, b".github/workflows/formal-math.yml": None, b".github/workflows/ci.yml": None}
NO_ENV, NO_WF = {b"scripts/fm_env.sh": None}, {b".github/workflows/formal-math.yml": None}
FOO = {b"scripts/foo.sh": X}
# (说明, 基线相对 BASE 的改动, 被审相对 BASE 的改动)：都只碰受管范围外的兄弟文件
R3B2_SHAPES = [
    ("无 formal_math：新增第一个 scripts/foo.sh", NOFM_NOSCRIPTS, {**NOFM_NOSCRIPTS, **FOO}),
    ("无 formal_math：新增第一个 ci.yml", NOFM_NOGH, {**NO_FM, **NO_WF}),
    ("无 formal_math：删除最后一个 scripts/foo.sh", {**NOFM_NOSCRIPTS, **FOO}, NOFM_NOSCRIPTS),
    ("无 formal_math：删除最后一个 ci.yml", {**NO_FM, **NO_WF}, NOFM_NOGH),
    ("有 formal_math 无 fm_env.sh：新增第一个 scripts/foo.sh", NO_ENV, {**NO_ENV, **FOO}),
    ("有 formal_math 无 fm_env.sh：删除最后一个 scripts/foo.sh", {**NO_ENV, **FOO}, NO_ENV),
    ("有 formal_math 无 formal-math.yml：删除最后一个 ci.yml", NO_WF, {**NO_WF, b".github/workflows/ci.yml": None}),
    ("祖先存在且合法：只改兄弟 scripts/other.sh", {}, {b"scripts/other.sh": X}),
]
SUB_DUP = [(b"B.lean", MOD), (b"Sub", None), (b"Sub.lean", MOD), (b"Sub", {b"E.lean": MOD})]


def b1a(value):
    return {F + b"Chan/Thm/B.lean": None, F + b"Chan/Thm": [(n, value if v is None else v) for n, v in SUB_DUP]}


NO_WORKFLOWS = {**NO_WF, b".github/workflows/ci.yml": None}
ENTRY_CASES = (
    (b"Formal_Math/x.txt", NO_FM),
    (b"SCRIPTS/fm_env.sh", NO_ENV),
    (b"scripts/FM_ENV.SH", NO_ENV),
    (b".GitHub/workflows/formal-math.yml", NO_WORKFLOWS),
    (b".github/WORKFLOWS/formal-math.yml", NO_WORKFLOWS),
    (b".github/workflows/FORMAL-MATH.YML", NO_WF),
)


# (名字, 改动, 分支, 放行, 期望退出码, 期望规则码[, 基线相对 BASE 的改动])。改动里 None 表示删除。
CASES = [
    *(("R15 受管路径 " + label, {F + path: X}, "infra/x", True, rc, {"PATH_GRAMMAR"} if rc else set())
      for label, path, rc in (
          ("单段 255 字节", b"verification/" + b"a" * 255, 0),
          ("单段 256 字节", b"verification/" + b"a" * 256, 1),
          ("全长 1024 字节", b"verification/" + b"/".join([b"a" * 250] * 3 + [b"b" * 246]), 0),
          ("全长 1025 字节", b"verification/" + b"/".join([b"a" * 250] * 3 + [b"b" * 247]), 1),
      )),
    ("对照：无改动", {}, "proof/x", False, 0, set()),
    ("对照：无改动，无角色分支名", {}, "main", False, 0, set()),
    *(
        (f"R11 {label}：{path.decode()}", head, "infra/x", True, 1, {"PATH_GRAMMAR"}, base)
        for path, without in ENTRY_CASES
        for label, head, base in (
            ("候选大小写变体与规范入口并存", {path: X}, {}),
            ("候选只有大小写变体", {**without, path: X}, without),
            ("仅基线有大小写变体", without, {**without, path: X}),
        )
    ),
    # 规则 2：分支名文法
    ("proof 改 Thm", {F + b"Chan/Thm/B.lean": X}, "proof/x", False, 0, set()),
    ("proof 多级后缀", {F + b"Chan/Thm/B.lean": X}, "proof/2312-a.b/c_d", False, 0, set()),
] + [("分支名畸形 %r" % n, {F + b"Chan/Thm/B.lean": X}, n, False, 1, {"BRANCH_ROLE"}) for n in (
    "proof/", "proof", "proof/a..b", "proof/x/", "proof//x", "proofs/x", "Proof/x", "proof/x ", "proof/ x",
    "proof/x\n", "proof/.x", "proof/x.", "proof/é", "refs/heads/proof/x", "x/proof/y", "feature/x", "")] + [
    # 规则 3、4：改动集合与路径权限
    ("audit 改 Audit/Math", {F + b"Chan/Audit/Math/C.lean": X}, "audit/x", False, 0, set()),
    ("audit 改 ChanTest", {F + b"ChanTest/T.lean": X}, "audit/x", False, 0, set()),
    ("decl 改 Defs", {F + b"Chan/Defs/A.lean": X}, "decl/x", False, 0, set()),
    ("decl 改 proof 的路径", {F + b"Chan/Thm/B.lean": X}, "decl/x", False, 1, {"PATH_SCOPE"}),
    ("proof 改 decl 的路径", {F + b"Chan/Defs/A.lean": X}, "proof/x", False, 1, {"PATH_SCOPE"}),
    ("proof 删自己路径", {F + b"Chan/Thm/B.lean": None}, "proof/x", False, 0, set()),
    ("decl 删 proof 路径", {F + b"Chan/Thm/B.lean": None}, "decl/x", False, 1, {"PATH_SCOPE"}),
    ("proof 新建自己的根目录", {F + b"ChanDyn/D.lean": X}, "proof/x", False, 0, set()),
    ("decl 新建 ChanDyn", {F + b"ChanDyn/D.lean": X}, "decl/x", False, 0, set()),
    ("audit 不得修改 ChanDyn", {F + b"ChanDyn/D.lean": b"y\n"}, "audit/x", False, 1, {"PATH_SCOPE"},
     {F + b"ChanDyn/D.lean": X}),
    ("R1-B5 proof 只改受管外路径", {b"rust/lib.rs": X}, "proof/x", False, 0, set()),
    ("proof 同时带受管外的改动", {F + b"Chan/Thm/B.lean": X, b"rust/lib.rs": X}, "proof/x", False, 0, set()),
    ("无角色分支改 Thm", {F + b"Chan/Thm/B.lean": X}, "feature/x", False, 1, {"BRANCH_ROLE"}),
    ("无角色分支改 fm_env.sh", {b"scripts/fm_env.sh": X}, "main", False, 1, {"BRANCH_ROLE", "TRUSTED_DRIFT"}),
    ("不碰受管路径", {b"rust/lib.rs": X, b"README.md": None}, "whatever name", False, 0, set()),
    ("不碰受管路径：ci.yml", {b".github/workflows/ci.yml": X}, "main", False, 0, set()),
    ("不碰受管路径：同名前缀兄弟", {b"scripts/fm_env.sh.bak": X, b"formal_math2/x": X}, "main", False, 0, set()),
    ("只改模式 proof", {F + b"Chan/Thm/B.lean": (b"100755", MOD)}, "proof/x", False, 1, {"MODE"}),
    ("只改模式 decl 改 proof 路径", {F + b"Chan/Thm/B.lean": (b"100755", MOD)}, "decl/x", False, 1,
     {"MODE", "PATH_SCOPE"}),
    ("只改模式 fm_env.sh infra 放行", {b"scripts/fm_env.sh": (b"100755", b"e\n")}, "infra/x", True, 1, {"MODE"}),
    ("只改模式 fm_env.sh proof", {b"scripts/fm_env.sh": (b"100755", b"e\n")}, "proof/x", False, 1,
     {"MODE", "PATH_SCOPE", "TRUSTED_DRIFT"}),
    ("同名前缀兄弟 Chan/Thm2", {F + b"Chan/Thm2/X.lean": X}, "proof/x", False, 1, {"PATH_SCOPE"}),
    ("同名前缀兄弟 ChanTestX", {F + b"ChanTestX/Y.lean": X}, "audit/x", False, 1, {"PATH_SCOPE", "TOP_LEVEL"}),
    ("同名前缀兄弟 verification-x proof", {F + b"verification-x/a.py": X}, "proof/x", False, 1,
     {"PATH_SCOPE", "TOP_LEVEL"}),
    ("同名前缀兄弟 verification-x infra", {F + b"verification-x/a.py": X}, "infra/x", True, 1,
     {"PATH_SCOPE", "TOP_LEVEL"}),
    ("受管外的同名前缀兄弟 fm_env.sh.bak 随 infra 改动", {b"scripts/fm_env.sh.bak": X, F + b"lakefile.toml": X},
     "infra/x", True, 0, set()),
    # 规则 5：受信与内容互斥、放行开关
    ("infra 改 lakefile 无放行", {F + b"lakefile.toml": X}, "infra/x", False, 1, {"TRUST_UNAPPROVED"}),
    ("infra 改 lakefile 有放行", {F + b"lakefile.toml": X}, "infra/x", True, 0, set()),
    ("infra 改门禁有放行", {F + b"verification/run_gates.py": X}, "infra/x", True, 0, set()),
    ("infra 改门禁无放行", {F + b"verification/run_gates.py": X}, "infra/x", False, 1, {"TRUST_UNAPPROVED"}),
    ("infra 改工作流有放行", {b".github/workflows/formal-math.yml": X}, "infra/x", True, 0, set()),
    ("infra 改工作流无放行", {b".github/workflows/formal-math.yml": X}, "infra/x", False, 1, {"TRUST_UNAPPROVED"}),
    ("infra 只改 README 无放行", {F + b"README.md": X}, "infra/x", False, 0, set()),
    ("infra 删受信文件有放行", {F + b"lean-toolchain": None}, "infra/x", True, 0, set()),
    ("infra 删受信文件无放行", {F + b"lean-toolchain": None}, "infra/x", False, 1, {"TRUST_UNAPPROVED"}),
    ("infra 带内容文件", {F + b"lakefile.toml": X, F + b"Chan/Thm/X.lean": X}, "infra/x", True, 1,
     {"PATH_SCOPE"}),
    ("R5-B1 有放行", {F + b"lakefile.toml": X, F + b"ChanExplore/FakeAudit.lean": X}, "infra/hijack", True, 1,
     {"PATH_SCOPE"}),
    ("R5-B1 无放行", {F + b"lakefile.toml": X, F + b"ChanExplore/FakeAudit.lean": X}, "infra/hijack", False, 1,
     {"PATH_SCOPE", "TRUST_UNAPPROVED"}),
    ("proof 改 ChanExplore", {F + b"ChanExplore/E.lean": X}, "proof/x", False, 0, set()),
    # 规则 6：整树形状
    ("R5-B2 proof", {F + b"lakefile.lean": X}, "proof/x", False, 1, {"PATH_SCOPE", "TOP_LEVEL", "LAKE_FILE"}),
    ("R5-B2 infra 放行", {F + b"lakefile.lean": X}, "infra/x", True, 1, {"PATH_SCOPE", "TOP_LEVEL", "LAKE_FILE"}),
    ("R5-B3 decl 改 manifest", {F + b"lake-manifest.json": X}, "decl/x", False, 1, {"PATH_SCOPE", "TRUSTED_DRIFT"}),
    ("R5-B3 隐藏目录下的 Lean 配置", {F + b".cfg/cli_lakefile.lean": X}, "proof/x", False, 1,
     {"PATH_SCOPE", "PATH_GRAMMAR"}),
    ("内容根下隐藏目录", {F + b"Chan/Thm/.cfg/x.lean": X}, "proof/x", False, 1, {"PATH_GRAMMAR"}),
    ("内容根下 .gitattributes", {F + b"Chan/Thm/.gitattributes": X}, "proof/x", False, 1, {"PATH_GRAMMAR"}),
    ("内容根下非模块名", {F + b"Chan/Thm/foo-bar.lean": X}, "proof/x", False, 1, {"CONTENT_SHAPE"}),
    ("内容根下 .lean 目录", {F + b"Chan/Thm/D.lean/E.lean": X}, "proof/x", False, 1, {"CONTENT_SHAPE"}),
    ("内容根下新目录", {F + b"Chan/Thm/Sub/E.lean": X}, "proof/x", False, 0, set()),
    ("名字以点结尾", {F + b"sources/foo.": X}, "decl/x", False, 1, {"PATH_GRAMMAR"}),
    ("名字含连续分隔符", {F + b"sources/a..b": X}, "decl/x", False, 1, {"PATH_GRAMMAR"}),
    ("R5-B6 提交里的符号链接（暂存区与工作树是普通文件）", {F + b"Chan/Thm/link.lean": LINK}, "proof/x", False, 1,
     {"MODE"}),
    ("符号链接在门禁目录", {F + b"verification/l": LINK}, "infra/x", True, 1, {"MODE"}),
    ("formal_math 本身是符号链接", {**NO_FM, F[:-1]: LINK}, "proof/x", False, 1,
     {"MODE", "PATH_SCOPE", "TRUSTED_DRIFT"}),
    ("formal_math 本身是普通文件", {**NO_FM, F[:-1]: X}, "proof/x", False, 1, {"MODE", "PATH_SCOPE", "TRUSTED_DRIFT"}),
    ("子模块", {F + b"Chan/Thm/Sub": GITLINK}, "proof/x", False, 1, {"MODE"}),
    ("空子树", {F + b"Chan/Thm/Empty": EMPTY}, "proof/x", False, 1, {"EMPTY_TREE"}),
    ("空子树，无角色", {F + b"Chan/Thm/Empty": EMPTY}, "main", False, 1, {"EMPTY_TREE", "BRANCH_ROLE"}),
    ("只含空子树的目录", {F + b"Chan/Thm/Outer/Inner": EMPTY}, "proof/x", False, 1, {"EMPTY_TREE"}),
    ("非 ASCII 路径", {F + "Chan/Thm/Ä.lean".encode(): X}, "proof/x", False, 1, {"PATH_GRAMMAR"}),
    ("含空格路径", {F + b"Chan/Thm/A B.lean": X}, "proof/x", False, 1, {"PATH_GRAMMAR"}),
    ("含换行路径", {F + b"Chan/Thm/A\nB.lean": X}, "proof/x", False, 1, {"PATH_GRAMMAR"}),
    ("只差大小写", {F + b"Chan/Thm/b.lean": X}, "proof/x", False, 1, {"PATH_GRAMMAR"}),
    ("受管外的换行路径", {b"docs/a\nb": X}, "main", False, 0, set()),
    ("顶层未知文件", {F + b"notes.txt": X}, "decl/x", False, 1, {"PATH_SCOPE", "TOP_LEVEL"}),
    ("顶层名字类型不符", {F + b"HISTORY.md": None, F + b"HISTORY.md/x": X}, "decl/x", False, 1,
     {"PATH_SCOPE", "TOP_LEVEL"}),
    ("decl 改 sources", {F + b"sources/new.md": X}, "decl/x", False, 0, set()),
    ("工作流文件改成可执行", {b".github/workflows/formal-math.yml": (b"100755", b"w\n")}, "infra/x", True, 1, {"MODE"}),
    ("工作流文件改成符号链接", {b".github/workflows/formal-math.yml": LINK}, "infra/x", True, 1, {"MODE"}),
    ("工作流文件改成目录", {b".github/workflows/formal-math.yml": {b"x": X}}, "infra/x", True, 1, {"MODE"}),
    ("受信文件的祖先目录改成符号链接", {b"scripts/fm_env.sh": None, b"scripts": LINK}, "infra/x", True, 1,
     {"MODE"}),
    # 第 2 条：清单规范性（逐层读原始树对象）
    ("树条目重复", {F + b"Chan/Thm/B.lean": None, F + b"Chan/Thm": [(b"B.lean", X), (b"B.lean", MOD)]},
     "proof/x", False, 1, {"TREE_FORM"}),
    ("树条目乱序", {F + b"Chan/Thm/B.lean": None, F + b"Chan/Thm": [(b"Z.lean", X), (b"B.lean", MOD)]},
     "proof/x", False, 1, {"TREE_FORM"}),
    ("树条目名含斜杠", as_raw(F + b"Chan/Thm", {b"X/Y.lean": MOD}), "proof/x", False, 1, {"TREE_FORM"}),
    ("根树里有名字含斜杠的条目", {b"": [e for e in root_raw(LINK) if e[1] is KEEP] + [(b"zz/x", X)]}, "main", False, 1,
     {"TREE_FORM"}),
    ("目录条目指向非树对象", as_raw(F + b"Chan/Thm", {b"Sub": (b"40000", MOD)}), "proof/x", False, 1,
     {"TREE_FORM", "EMPTY_TREE"}),
    ("目录条目指向内容恰似树的 blob", as_raw(F + b"Chan/Thm", {b"Sub": (b"40000", TREE_LIKE_BLOB)}), "proof/x",
     False, 1, {"TREE_FORM", "EMPTY_TREE"}),
    ("非规范文件模式 100664", as_raw(F + b"Chan/Thm", {b"B.lean": (b"100664", MOD)}), "proof/x", False, 1, {"MODE"}),
    ("非规范目录模式 040000", as_raw(F + b"Chan", {b"Thm": (b"040000", {b"B.lean": MOD})}), "proof/x", False, 1,
     {"MODE"}),
    ("基线树不规范", {}, "proof/x", False, 2, {"BASE_FORM"},
     {F + b"Chan/Thm/B.lean": None, F + b"Chan/Thm": [(b"B.lean", X), (b"B.lean", MOD)]}),
    # 审阅 R1 的阻断复现形状
    ("R1-B1a 符号链接与同名目录", b1a(LINK), "proof/x", False, 1, {"TREE_FORM", "MODE"}),
    ("R1-B1a 可执行文件与同名目录", b1a((b"100755", MOD)), "proof/x", False, 1, {"TREE_FORM", "MODE"}),
    ("R1-B1a 子模块与同名目录", b1a(GITLINK), "proof/x", False, 1, {"TREE_FORM", "MODE"}),
    ("R1-B1a 非 .lean 文件与同名目录", b1a(LINK[1]), "proof/x", False, 1, {"TREE_FORM", "CONTENT_SHAPE"}),
    ("R1-B1a 门禁目录里的符号链接与同名目录", {F + b"verification/sub": [(b"Sub", LINK), (b"Sub", {b"E.py": X})]},
     "infra/x", True, 1, {"TREE_FORM", "MODE"}),
    ("R1-B1b 根上符号链接与原样 formal_math 并存 main", {b"": root_raw(LINK), b"rust/lib.rs": X}, "main", False, 1,
     {"TREE_FORM", "BRANCH_ROLE", "MODE", "TRUSTED_DRIFT"}),
    ("R1-B1b 根上符号链接与原样 formal_math 并存 proof", {b"": root_raw(LINK), b"rust/lib.rs": X}, "proof/x",
     False, 1, {"TREE_FORM", "PATH_SCOPE", "MODE", "TRUSTED_DRIFT"}),
    ("R1-B1b 反序：原样 formal_math 在前", {b"": root_raw(LINK, before=False)}, "main", False, 1, {"TREE_FORM"}),
    ("R1-B2a 新增空的 formal_math proof", {**NO_FM, F[:-1]: EMPTY}, "proof/x", False, 1, {"EMPTY_TREE"}, NO_FM),
    ("R1-B2a 新增空的 formal_math infra 无放行", {**NO_FM, F[:-1]: EMPTY}, "infra/x", False, 1, {"EMPTY_TREE"}, NO_FM),
    ("R1-B2b 删光文件留下空的 formal_math", {**NO_FM, F[:-1]: EMPTY}, "infra/x", False, 1, {"EMPTY_TREE"},
     {**NO_FM, F + b"README.md": b"r\n"}),
    ("R1-B3a infra 无放行删门禁目录里的空子树", {}, "infra/x", False, 1, {"TRUST_UNAPPROVED"},
     {F + b"verification/Empty": EMPTY}),
    ("R1-B3a proof 删门禁目录里的空子树", {}, "proof/x", False, 1, {"PATH_SCOPE", "TRUSTED_DRIFT"},
     {F + b"verification/Empty": EMPTY}),
    ("R1-B3b proof 删 decl 目录里的空子树", {}, "proof/x", False, 1, {"PATH_SCOPE"}, {F + b"Chan/Defs/Empty": EMPTY}),
    ("R1-B3c infra 无放行把门禁文件改成 100664",
     as_raw(F + b"verification", {b"run_gates.py": (b"100664", b"x\n")}), "infra/x", False, 1,
     {"TRUST_UNAPPROVED", "MODE"}),
    ("R1-B4 内容根内 lakefile.lean", {F + b"Chan/Thm/lakefile.lean": X}, "proof/x", False, 1, {"LAKE_FILE"}),
    ("R1-B4 sources 下 lakefile.lean", {F + b"sources/lakefile.lean": X}, "decl/x", False, 1, {"LAKE_FILE"}),
    ("R55 sources 下可执行 lakefile.toml 同时报 MODE 与 LAKE_FILE",
     {F + b"sources/lakefile.toml": EXEC}, "decl/x", False, 1, {"MODE", "LAKE_FILE"}),
    ("R89 可执行文件含空格路径同时报 MODE 与 PATH_GRAMMAR",
     {F + b"Chan/Thm/A B.lean": (b"100755", MOD)}, "proof/x", False, 1, {"MODE", "PATH_GRAMMAR"}),
    ("R89 可执行文件与既有文件仅差大小写同时报 MODE 与 PATH_GRAMMAR",
     {F + b"Chan/Thm/b.lean": (b"100755", MOD)}, "proof/x", False, 1, {"MODE", "PATH_GRAMMAR"}),
    ("R1-B4 blueprint 深层 lakefile.lean", {F + b"blueprint/sub/lakefile.lean": X}, "decl/x", False, 1,
     {"LAKE_FILE"}),
    ("R1-B4 门禁目录内 lakefile.lean", {F + b"verification/lakefile.lean": X}, "infra/x", True, 1, {"LAKE_FILE"}),
    ("Lake 配置名：大小写变体", {F + b"Chan/Thm/Lakefile.lean": X}, "proof/x", False, 1, {"LAKE_FILE"}),
    ("Lake 配置名：内容根下 lakefile.toml", {F + b"Chan/Thm/lakefile.toml": X}, "proof/x", False, 1,
     {"CONTENT_SHAPE", "LAKE_FILE"}),
    ("Lake 配置名：sources 下 manifest 与 toolchain", {F + b"sources/lake-manifest.json": X,
                                                     F + b"sources/lean-toolchain": X}, "decl/x", False, 1,
     {"LAKE_FILE"}),
    ("Lake 配置名：.lake 目录", {F + b"blueprint/.lake/x": X}, "decl/x", False, 1, {"LAKE_FILE", "PATH_GRAMMAR"}),
    ("Lake 配置名：门禁夹具里的 lakefile.toml", {F + b"verification/must_red/y/lakefile.toml": X}, "infra/x", True,
     1, {"LAKE_FILE"}),
    ("Lake 配置名：审计程序包的三个配置", {F + b"verification/auditor/lakefile.toml": X,
                                      F + b"verification/auditor/lake-manifest.json": X,
                                      F + b"verification/auditor/lean-toolchain": X}, "infra/x", True, 0, set()),
    ("Lake 配置名：审计程序包里的 lakefile.lean", {F + b"verification/auditor/lakefile.lean": X}, "infra/x", True,
     1, {"LAKE_FILE"}),
    ("Lake 配置名：审计程序包更深一层", {F + b"verification/auditor/sub/lakefile.toml": X}, "infra/x", True, 1,
     {"LAKE_FILE"}),
    # 为清理现存 formal_math/.gitignore 留的口子：infra 获放行可删，谁都不能新增或保留
    ("清理 .gitignore：infra 有放行删除", {}, "infra/x", True, 0, set(), {F + b".gitignore": X}),
    ("清理 .gitignore：infra 无放行删除", {}, "infra/x", False, 1, {"TRUST_UNAPPROVED"}, {F + b".gitignore": X}),
    ("清理 .gitignore：proof 删除", {}, "proof/x", False, 1, {"PATH_SCOPE", "TRUSTED_DRIFT"},
     {F + b".gitignore": X}),
    ("清理 .gitignore：proof 改别处而保留它", {F + b".gitignore": X, F + b"Chan/Thm/B.lean": X}, "proof/x", False, 1,
     {"PATH_GRAMMAR"}, {F + b".gitignore": X}),
    ("清理 .gitignore：infra 有放行改它而保留", {F + b".gitignore": b"y\n"}, "infra/x", True, 1, {"PATH_GRAMMAR"},
     {F + b".gitignore": X}),
    ("清理 .gitignore：infra 有放行新增", {F + b".gitignore": X}, "infra/x", True, 1, {"PATH_GRAMMAR"}),
    ("清理 .gitignore：decl 新增", {F + b".gitignore": X}, "decl/x", False, 1,
     {"PATH_SCOPE", "PATH_GRAMMAR", "TRUSTED_DRIFT"}),
    # 审阅 R2：受信文件的祖先目录是清单正式条目，比模式与类型，不比对象名；形状检查无条件执行
    ("R2 只改 ci.yml proof", {b".github/workflows/ci.yml": X}, "proof/x", False, 0, set()),
    ("R2 只改 ci.yml infra 无放行", {b".github/workflows/ci.yml": X}, "infra/x", False, 0, set()),
    ("R2-B1a scripts 目录模式改成 040000 main", root_edit(b"scripts", (b"040000", KEEP)), "main", False, 1,
     {"MODE"}),
    ("R2-B1a scripts 目录模式改成 40755 proof", root_edit(b"scripts", (b"40755", KEEP)), "proof/x", False, 1,
     {"MODE"}),
    ("R2-B1a .github/workflows 目录模式改成 040755 proof", WF_040755, "proof/x", False, 1, {"MODE"}),
    ("R2-B1a .github/workflows 目录模式改成 040755 infra 放行", WF_040755, "infra/x", True, 1, {"MODE"}),
    ("R2 基线里的祖先目录已不规范且未改", WF_040755, "main", False, 1, {"MODE"}, WF_040755),
    ("R2-B1b 受信文件不存在时 scripts 换成符号链接 main", {**NO_FM_ENV, b"scripts/other.sh": None, b"scripts": LINK},
     "main", False, 1, {"MODE"}, NO_FM_ENV),
    ("R2-B1b 受信文件不存在时 scripts 换成符号链接 proof", {**NO_FM_ENV, b"scripts/other.sh": None, b"scripts": LINK},
     "proof/x", False, 1, {"MODE"}, NO_FM_ENV),
    ("R2-B1b 受信文件不存在时 scripts 换成普通文件", {**NO_FM_ENV, b"scripts/other.sh": None, b"scripts": X},
     "proof/x", False, 1, {"MODE"}, NO_FM_ENV),
    ("R2-B1b 受信文件不存在时 scripts 换成子模块", {**NO_FM_ENV, b"scripts/other.sh": None, b"scripts": GITLINK},
     "proof/x", False, 1, {"MODE"}, NO_FM_ENV),
    ("R2 受信文件存在时 scripts 换成符号链接 proof", {b"scripts/fm_env.sh": None, b"scripts": LINK}, "proof/x", False,
     1, {"MODE", "PATH_SCOPE", "TRUSTED_DRIFT"}),
    ("R2 受信文件存在时 .github 换成普通文件 main", {b".github/workflows/formal-math.yml": None,
                                                b".github/workflows/ci.yml": None, b".github": X}, "main", False, 1,
     {"MODE", "BRANCH_ROLE", "TRUSTED_DRIFT"}),
    ("R2-M10 门禁目录节点自身模式改成 040000 infra 无放行", as_raw(F[:-1], {b"verification": (b"040000", KEEP)}),
     "infra/x", False, 1, {"MODE", "TRUST_UNAPPROVED"}),
    ("R2-M2 树对象里对象名截断", {F + b"Chan/Thm/B.lean": None, F + b"Chan/Thm": Body(b"100644 B.lean\0" + b"\x11" * 19)},
     "proof/x", False, 1, {"TREE_FORM", "EMPTY_TREE"}),
    ("树对象里条目名为空", {F + b"Chan/Thm/B.lean": None, F + b"Chan/Thm": Body(b"100644 \0" + b"\x11" * 20)},
     "proof/x", False, 1, {"TREE_FORM", "EMPTY_TREE"}),
    ("树对象里模式七位", {F + b"Chan/Thm/B.lean": None, F + b"Chan/Thm": Body(b"1006440 B.lean\0" + b"\x11" * 20)},
     "proof/x", False, 1, {"TREE_FORM", "EMPTY_TREE"}),
    ("树对象里模式非八进制", {F + b"Chan/Thm/B.lean": None, F + b"Chan/Thm": Body(b"100684 B.lean\0" + b"\x11" * 20)},
     "proof/x", False, 1, {"TREE_FORM", "EMPTY_TREE"}),
    ("文件条目指向树对象（内容根）", as_raw(F + b"Chan/Thm", {b"X.lean": (b"100644", {b"a.lean": MOD})}), "proof/x",
     False, 1, {"TREE_FORM"}),
    ("文件条目指向树对象（sources）", as_raw(F + b"sources", {b"evil.md": (b"100644", {b"a": X})}), "decl/x", False, 1,
     {"TREE_FORM"}),
    ("Lake 配置名：例外路径是目录", {F + b"verification/auditor/lakefile.toml/x": X}, "infra/x", True, 1,
     {"LAKE_FILE"}),
    # 审阅 R3-B1：基线清单与被审清单走同一个规范性检查（含文件条目的对象类型）
] + [("R3-B1 基线 %s，被审%s" % (kind, how), head, "decl/x", False, 2, want, base_edits)
     for kind, base_edits, fault in (("文件条目指向树", EVIL[0], "BASE_FORM"), ("文件条目指向提交", EVIL[1], "BASE_FORM"),
                                     ("文件条目指向缺失对象", EVIL[2], "GIT"))
     for how, head, want in (("原样", base_edits, ({"TREE_FORM"} if fault == "BASE_FORM" else set(), fault)),
                             ("修复", {F + b"sources/evil.md": X}, {fault}), ("删除", {}, {fault}))] + [
    ("R3-B1 基线 fm_env.sh 指向树，infra 放行修复", {}, "infra/x", True, 2, {"BASE_FORM"},
     {b"scripts/fm_env.sh": (b"100644", {b"a": X})}),
    ("R3 被审符号链接指向缺失对象：先报 MODE 再退 2", {F + b"Chan/Thm/link.lean": (b"120000", MISSING)}, "proof/x",
     False, 2, ({"MODE"}, "GIT")),
    ("R3 空子树与缺失文件并存：先报 EMPTY_TREE 再退 2",
     {F + b"Chan/Thm/Empty": EMPTY, F + b"Chan/Thm/miss.lean": (b"100644", MISSING)}, "proof/x",
     False, 2, ({"EMPTY_TREE"}, "GIT")),
    ("R48 非规范目录模式指向缺失子树：先报 MODE 再退 2", as_raw(F + b"Chan", {b"Thm": (b"040000", MISSING)}), "proof/x",
     False, 2, ({"MODE"}, "GIT")),
    ("R48 内容根非法目录名指向缺失子树：先报 CONTENT_SHAPE 再退 2",
     as_raw(F + b"Chan/Thm", {b"bad-dir": (b"40000", MISSING)}), "proof/x", False, 2, ({"CONTENT_SHAPE"}, "GIT")),
    ("R50 受管保留名文件指向缺失 blob：先报 TREE_FORM 与 PATH_GRAMMAR 再退 2",
     as_raw(F + b"Chan/Thm", {b".git": (b"100644", MISSING)}), "proof/x", False, 2,
     ({"TREE_FORM", "PATH_GRAMMAR"}, "GIT")),
    ("R50 受管保留名目录指向缺失树：先报 TREE_FORM 与 PATH_GRAMMAR 再退 2",
     as_raw(F + b"Chan/Thm", {b".git": (b"40000", MISSING)}), "proof/x", False, 2,
     ({"TREE_FORM", "PATH_GRAMMAR"}, "GIT")),
    ("R50 受管保留名目录指向合法树：不展开且不误报 EMPTY_TREE",
     as_raw(F + b"Chan/Thm", {b".git": (b"40000", {b"sub.lean": MOD})}), "proof/x", False, 1,
     {"TREE_FORM", "PATH_GRAMMAR"}),
    ("R3-M7 基线树不规范时被审红项先报出", {F + b"Chan/Thm/B.lean": EXEC}, "proof/x", False, 2, ({"MODE"}, "BASE_FORM"),
     {F + b"Chan/Thm/B.lean": None, F + b"Chan/Thm": [(b"B.lean", X), (b"B.lean", MOD)]}),
    # 审阅 R3-B2：祖先目录的出现与消失不进改动集合
] + [("R3-B2 %s（%s）" % (what, branch), head, branch, False, 0, set(), base_edits)
     for what, base_edits, head in R3B2_SHAPES for branch in ("proof/x", "main", "whatever name")] + [
    # 规则 7：内容角色下受信面逐个比对
] + [("内容角色改受信文件 %s" % p.decode(), {p: X}, "proof/x", False, 1, {"PATH_SCOPE", "TRUSTED_DRIFT"})
     for p in TRUSTED_LIST] + [
    ("内容角色带放行开关改 lakefile.toml", {F + b"lakefile.toml": X}, "proof/x", True, 1,
     {"PATH_SCOPE", "TRUSTED_DRIFT"}),
    ("内容角色带放行开关改 lean-toolchain", {F + b"lean-toolchain": X}, "decl/x", True, 1,
     {"PATH_SCOPE", "TRUSTED_DRIFT"}),
    ("proof 改门禁文件", {F + b"verification/run_gates.py": X}, "proof/x", False, 1,
     {"PATH_SCOPE", "TRUSTED_DRIFT"}),
    ("decl 改 garbage-signoffs", {F + b"verification/garbage-signoffs.yaml": X}, "decl/x", False, 1,
     {"PATH_SCOPE", "TRUSTED_DRIFT"}),
    ("audit 加必红夹具", {F + b"verification/must_red/y/N.lean": X}, "audit/x", False, 1,
     {"PATH_SCOPE", "TRUSTED_DRIFT"}),
] + [("内容角色删受信文件 %s" % p.decode(), {p: None}, "audit/x", False, 1, {"PATH_SCOPE", "TRUSTED_DRIFT"})
     for p in TRUSTED_LIST]


_CANCEL_SIGS = tuple(s for s in (getattr(signal, "SIGTERM", None), getattr(signal, "SIGINT", None),
                                  getattr(signal, "SIGHUP", None)) if s is not None)


class _SelftestCancelled(BaseException):
    def __init__(self, signum):
        self.signum = signum


def _raise_selftest_cancel(signum, _frame):
    raise _SelftestCancelled(signum)


def _ensure_reapable_sigchld():
    chld = getattr(signal, "SIGCHLD", None)
    if chld is not None:
        try:
            if signal.getsignal(chld) == signal.SIG_IGN:
                signal.signal(chld, signal.SIG_DFL)
        except (OSError, ValueError):
            pass


_SUBREAPER_ARMED = False


def _arm_subreaper():
    """在 Linux 上把外层自测进程设为 PR_SET_CHILD_SUBREAPER，确保子进程或探针监督进程被中止时，跨进程组/跨会话后代仍回挂本进程而非逃逸给 PID 1；拒绝 Linux PID 1。"""
    global _SUBREAPER_ARMED
    if sys.platform != "linux" or os.getpid() == 1:
        return False
    if _SUBREAPER_ARMED:
        return True
    try:
        if ctypes.CDLL(None).prctl(36, 1, 0, 0, 0) == 0:
            _SUBREAPER_ARMED = True
    except OSError:
        pass
    return _SUBREAPER_ARMED


def _is_owned_child_outer(pid):
    if not (hasattr(os, "waitid") and hasattr(os, "P_PID") and hasattr(os, "WEXITED") and hasattr(os, "WNOWAIT")):
        return False
    while True:
        try:
            os.waitid(os.P_PID, pid, os.WEXITED | os.WNOWAIT | os.WNOHANG)
            return True
        except InterruptedError:
            continue
        except (ChildProcessError, OSError):
            return False


def _list_outer_direct_children():
    my_pid = os.getpid()
    pids = set()
    task_dir = "/proc/self/task"
    try:
        for tid in os.listdir(task_dir):
            try:
                txt = open("%s/%s/children" % (task_dir, tid), "r", encoding="ascii").read()
            except OSError:
                continue
            for tok in txt.split():
                if tok.isdigit():
                    pids.add(int(tok))
    except OSError:
        pass
    if pids:
        return pids
    try:
        for ent in os.listdir("/proc"):
            if not ent.isdigit():
                continue
            try:
                stat_s = open("/proc/%s/stat" % ent, "r", encoding="ascii", errors="ignore").read()
            except OSError:
                continue
            rp = stat_s.rfind(")")
            if rp < 0:
                continue
            fields = stat_s[rp + 2:].split()
            if len(fields) >= 2 and fields[1].isdigit() and int(fields[1]) == my_pid:
                pids.add(int(ent))
    except OSError:
        pass
    return pids


def _drain_outer_descendants(timeout_sec=3.0):
    """在启用 subreaper 后清扫并回收全部直接与回挂后代（含独立进程组与独立会话后代），直至 ECHILD；未启用 subreaper 或处于 Linux PID 1 时不得清扫或虚报已清理。"""
    if not _SUBREAPER_ARMED or os.getpid() == 1:
        return False
    end = time.monotonic() + timeout_sec
    while True:
        reaped_any = False
        while True:
            try:
                wpid, _ = os.waitpid(-1, os.WNOHANG)
            except ChildProcessError:
                return True
            except InterruptedError:
                continue
            if wpid == 0:
                break
            reaped_any = True
        for cpid in _list_outer_direct_children():
            if not _is_owned_child_outer(cpid):
                continue
            try:
                if os.getpgid(cpid) == cpid:
                    os.killpg(cpid, signal.SIGKILL)
            except OSError:
                pass
            try:
                os.kill(cpid, signal.SIGKILL)
            except OSError:
                pass
        if time.monotonic() >= end:
            while True:
                try:
                    wpid, _ = os.waitpid(-1, os.WNOHANG)
                except ChildProcessError:
                    return True
                except InterruptedError:
                    continue
                if wpid == 0:
                    return False
        if not reaped_any:
            time.sleep(0.01)


def _check_no_surviving_descendants():
    """在 run() 正常退出后核验本进程下无任何遗留后代（运行中或未回收僵尸）：未启用 subreaper 或处于 Linux PID 1 报故障；发现残留后代先兜底清扫再按故障上报。"""
    if not _SUBREAPER_ARMED or os.getpid() == 1:
        return False, "outer subreaper not armed for descendant ownership check"
    leaked = False
    while True:
        try:
            os.waitpid(-1, os.WNOHANG)
        except ChildProcessError:
            break
        except InterruptedError:
            continue
        except OSError as exc:
            _drain_outer_descendants()
            return False, f"descendant ownership check failed ({exc.strerror or exc})"
        leaked = True
        break
    if not leaked:
        return True, None
    drained = _drain_outer_descendants()
    if not drained:
        return False, "surviving descendant(s) detected after process exit and cleanup failed"
    return False, "surviving descendant(s) detected after process exit"


_OUTER_FAULT_MARKERS = (b"Traceback (most recent call last):", b"SELFTEST_FAULT:")
_OUTER_FAULT_OVERLAP = max(len(m) for m in _OUTER_FAULT_MARKERS) - 1


def _scan_fault_chunk(scan_state, chunk):
    if not scan_state[1] and chunk:
        win = scan_state[0] + chunk
        if any(mk in win for mk in _OUTER_FAULT_MARKERS):
            scan_state[1] = True
            scan_state[0] = b""
        else:
            scan_state[0] = win[-_OUTER_FAULT_OVERLAP:]


def _drain_stream_bounded(stream, chunks, kept_bytes, scan_state=None, max_keep=65536, max_read=262144, until_eof=False, io_errors_out=None, proto_scanner=None, truncated_out=None, stream_tag="stderr"):
    """非阻塞排空子进程管道：保留不超过 max_keep 字节文本，同时对全部已读字节流式扫描跨块故障标记、PRECHECK 协议与超限截断；until_eof=True 时必须读到真实 EOF，未达 EOF 或读取故障均单独记录至 io_errors_out，永不因 ValueError/OSError 中断进程回收，亦不与正常 EOF 混同。"""
    if stream is None:
        return kept_bytes
    if getattr(stream, "closed", False):
        if io_errors_out is not None:
            io_errors_out.append(f"cleanup {stream_tag} stream closed before drain")
        return kept_bytes
    try:
        import fcntl
    except ImportError:
        return kept_bytes
    try:
        fd = stream.fileno()
    except (OSError, ValueError) as exc:
        if io_errors_out is not None:
            io_errors_out.append(f"cleanup {stream_tag} fileno failed: {exc}")
        return kept_bytes
    fl = None
    sel = None
    total_read = 0
    got_eof = False
    had_io_err = False
    end_t = time.monotonic() + 0.5
    try:
        fl = fcntl.fcntl(fd, fcntl.F_GETFL)
        fcntl.fcntl(fd, fcntl.F_SETFL, fl | os.O_NONBLOCK)
        if until_eof:
            sel = selectors.DefaultSelector()
            sel.register(fd, selectors.EVENT_READ)
        while (until_eof or total_read < max_read) and time.monotonic() < end_t:
            try:
                chunk = os.read(fd, 8192)
            except BlockingIOError:
                if not until_eof:
                    break
                rem = end_t - time.monotonic()
                if rem <= 0:
                    break
                try:
                    sel.select(min(rem, 0.05))
                except InterruptedError:
                    pass
                continue
            except InterruptedError:
                continue
            except OSError as exc:
                had_io_err = True
                if io_errors_out is not None:
                    io_errors_out.append(f"cleanup {stream_tag} read failed: {exc}")
                break
            if not chunk:
                got_eof = True
                break
            total_read += len(chunk)
            if scan_state is not None:
                _scan_fault_chunk(scan_state, chunk)
            if proto_scanner is not None:
                proto_scanner.feed(chunk)
            if kept_bytes < max_keep:
                take = chunk[:max_keep - kept_bytes]
                chunks.append(take)
                kept_bytes += len(take)
                if truncated_out is not None and len(take) < len(chunk):
                    truncated_out[0] = True
            elif truncated_out is not None:
                truncated_out[0] = True
    except (OSError, ValueError) as exc:
        had_io_err = True
        if io_errors_out is not None:
            io_errors_out.append(f"cleanup {stream_tag} fcntl failed: {exc}")
    finally:
        if sel is not None:
            try:
                sel.close()
            except (OSError, ValueError):
                pass
        if fl is not None:
            try:
                fcntl.fcntl(fd, fcntl.F_SETFL, fl)
            except (OSError, ValueError):
                pass
    if until_eof and not got_eof and not had_io_err and io_errors_out is not None:
        io_errors_out.append(f"cleanup {stream_tag} drain did not reach EOF before deadline")
    return kept_bytes


def _terminate_owned_group(p, grace_sec=6.0, sent_sigs_out=None, stderr_chunks_out=None, stderr_kept_init=0, stderr_max_keep=65536, stderr_scan_state=None, stderr_io_errors_out=None, stderr_proto=None, stdout_chunks_out=None, stdout_kept_init=0, stdout_max_keep=4 * 1024 * 1024, stdout_truncated_out=None, stdout_io_errors_out=None):
    """在屏蔽取消信号的不可打断临界区内，先以 waitid(WNOWAIT) 核验子进程归属再发 SIGTERM 等待其完成清理，超时后强杀并由外层 subreaper 兜底清扫跨进程组后代；遇 ECHILD 或 waitid 失败绝不向未核验 PGID 发信号。"""
    old_mask = None
    if _CANCEL_SIGS and hasattr(signal, "pthread_sigmask"):
        try:
            old_mask = signal.pthread_sigmask(signal.SIG_BLOCK, _CANCEL_SIGS)
        except (AttributeError, OSError):
            old_mask = None
    err_kept = stderr_kept_init
    out_kept = stdout_kept_init
    try:
        has_waitid = hasattr(os, "waitid") and hasattr(os, "P_PID") and hasattr(os, "WEXITED") and hasattr(os, "WNOWAIT")
        owned = False
        verify_failed = False
        if p.returncode is None:
            exited = False
            if not has_waitid:
                verify_failed = True
            else:
                while True:
                    try:
                        exited = os.waitid(os.P_PID, p.pid, os.WEXITED | os.WNOWAIT | os.WNOHANG) is not None
                        owned = True
                        break
                    except InterruptedError:
                        continue
                    except ChildProcessError:
                        owned = False
                        break
                    except OSError:
                        owned = False
                        verify_failed = True
                        break
            if owned and not exited:
                term_sent = False
                try:
                    os.killpg(p.pid, signal.SIGTERM)
                    term_sent = True
                except OSError:
                    try:
                        if p.poll() is None:
                            p.terminate()
                            if p.returncode is None:
                                term_sent = True
                    except OSError:
                        pass
                if term_sent and sent_sigs_out is not None:
                    sent_sigs_out.add(signal.SIGTERM)
                grace_end = time.monotonic() + grace_sec
                while time.monotonic() < grace_end:
                    if stderr_chunks_out is not None:
                        err_kept = _drain_stream_bounded(p.stderr, stderr_chunks_out, err_kept, scan_state=stderr_scan_state, max_keep=stderr_max_keep, io_errors_out=stderr_io_errors_out, proto_scanner=stderr_proto, stream_tag="stderr")
                    if stdout_chunks_out is not None:
                        out_kept = _drain_stream_bounded(p.stdout, stdout_chunks_out, out_kept, max_keep=stdout_max_keep, io_errors_out=stdout_io_errors_out, truncated_out=stdout_truncated_out, stream_tag="stdout")
                    try:
                        if os.waitid(os.P_PID, p.pid, os.WEXITED | os.WNOWAIT | os.WNOHANG) is not None:
                            exited = True
                            break
                    except InterruptedError:
                        continue
                    except ChildProcessError:
                        owned = False
                        break
                    except OSError:
                        owned = False
                        verify_failed = True
                        break
                    time.sleep(0.01)
            if owned and p.returncode is None:
                if not exited:
                    kill_sent = False
                    try:
                        os.killpg(p.pid, signal.SIGKILL)
                        kill_sent = True
                    except OSError:
                        try:
                            if p.poll() is None:
                                p.kill()
                                if p.returncode is None:
                                    kill_sent = True
                        except OSError:
                            pass
                    if kill_sent and sent_sigs_out is not None:
                        sent_sigs_out.add(signal.SIGKILL)
                try:
                    p.wait(timeout=1.0)
                except (OSError, subprocess.TimeoutExpired):
                    pass
        reaped = (p.returncode is not None) or (not owned and not verify_failed)
        drained = _drain_outer_descendants()
        if stderr_chunks_out is not None:
            err_kept = _drain_stream_bounded(p.stderr, stderr_chunks_out, err_kept, scan_state=stderr_scan_state, max_keep=stderr_max_keep, until_eof=(reaped and drained), io_errors_out=stderr_io_errors_out, proto_scanner=stderr_proto, stream_tag="stderr")
        if stdout_chunks_out is not None:
            out_kept = _drain_stream_bounded(p.stdout, stdout_chunks_out, out_kept, max_keep=stdout_max_keep, until_eof=(reaped and drained), io_errors_out=stdout_io_errors_out, truncated_out=stdout_truncated_out, stream_tag="stdout")
        for stream in (p.stdout, p.stderr):
            try:
                if stream is not None:
                    stream.close()
            except OSError:
                pass
        return reaped and drained
    finally:
        if old_mask is not None:
            signal.pthread_sigmask(signal.SIG_SETMASK, old_mask)


class _RunResult(tuple):
    """run() 返回的 3 元组 (rc, stdout, stderr)，附带监督器超时标记 timed_out、全量 stderr 协议摘要 err_proto 与采集故障标记 capture_fault。"""

    def __new__(cls, rc, stdout, stderr, *, timed_out=False, err_proto=None, capture_fault=None):
        obj = super().__new__(cls, (rc, stdout, stderr))
        obj.timed_out = timed_out
        obj.err_proto = err_proto
        obj.capture_fault = capture_fault
        return obj


def _repack_run(got, *, stdout=None, stderr=None, err_proto=None, capture_fault=None):
    cap_fault = capture_fault if capture_fault is not None else getattr(got, "capture_fault", None)
    if cap_fault is None and b"SELFTEST_FAULT:" in got[2]:
        cap_fault = "preserved SELFTEST_FAULT from original run"
    new_err = got[2] if stderr is None else stderr
    if cap_fault is None and b"SELFTEST_FAULT:" in new_err:
        cap_fault = "SELFTEST_FAULT in repacked stderr"
    if stderr is not None and cap_fault and b"SELFTEST_FAULT:" not in new_err:
        new_err = new_err + b"\nSELFTEST_FAULT: " + cap_fault.encode("utf-8", "replace") + b"\n"
    new_proto = err_proto if err_proto is not None else (getattr(got, "err_proto", None) if stderr is None else None)
    return _RunResult(
        got[0],
        got[1] if stdout is None else stdout,
        new_err,
        timed_out=getattr(got, "timed_out", False),
        err_proto=new_proto,
        capture_fault=cap_fault,
    )


class _StderrProtocolScanner:
    """O(1) 内存流式核验全量 stderr 上的 PRECHECK 协议行（含单条不超过 MAX_RECORD_BYTES 的完整字节长度检查），普通 Git 诊断不受长度限制，语义与 bytes.splitlines(keepends=True) + codes() 完全等价。"""

    _PREFIX = b"PRECHECK"
    _LINE_CAP = MAX_RECORD_BYTES

    def __init__(self):
        self.total_bytes = 0
        self.fault_lines = 0
        self.fault_code = None
        self.invalid_precheck = False
        self._mode = "start"
        self._buf = bytearray()
        self._in_line = False
        self._pending_cr = False

    def _feed_seg(self, seg):
        if not seg:
            return
        self._in_line = True
        if self._mode == "skip":
            return
        if self._mode == "start":
            need = len(self._PREFIX) - len(self._buf)
            head = seg[:need]
            self._buf.extend(head)
            if not self._PREFIX.startswith(bytes(self._buf)):
                self._mode = "skip"
                self._buf.clear()
                return
            if len(self._buf) < len(self._PREFIX):
                return
            self._mode = "precheck"
            seg = seg[need:]
            if not seg:
                return
        # 协议行含结尾换行须 <= MAX_RECORD_BYTES；换行前主体一旦 >= MAX_RECORD_BYTES 即已超限。
        if len(self._buf) + len(seg) >= self._LINE_CAP:
            self.invalid_precheck = True
            self._mode = "skip"
            self._buf.clear()
            return
        self._buf.extend(seg)

    def _finish_line(self, ended_lf, had_cr=False):
        if self._mode == "precheck":
            raw_len = len(self._buf) + (2 if (had_cr and ended_lf) else 1)
            if not ended_lf or raw_len > self._LINE_CAP:
                self.invalid_precheck = True
            else:
                line = bytes(self._buf) + (b"\r" if had_cr else b"")
                m = _match_diag_line(FAULT_LINE, line)
                if not m:
                    self.invalid_precheck = True
                else:
                    self.fault_code = m.group(1).decode()
                    self.fault_lines += 1
        self._mode = "start"
        self._buf.clear()
        self._in_line = False

    def feed(self, chunk):
        if not chunk:
            return
        self.total_bytes += len(chunk)
        i = 0
        n = len(chunk)
        if self._pending_cr:
            self._pending_cr = False
            if chunk[0] == 10:
                self._finish_line(ended_lf=True, had_cr=True)
                i = 1
            else:
                self._finish_line(ended_lf=False, had_cr=True)
        while i < n:
            nl = chunk.find(b"\n", i)
            cr = chunk.find(b"\r", i)
            if nl == -1 and cr == -1:
                self._feed_seg(chunk[i:])
                break
            if cr != -1 and (nl == -1 or cr < nl):
                self._feed_seg(chunk[i:cr])
                if cr + 1 == n:
                    self._pending_cr = True
                    break
                if chunk[cr + 1] == 10:
                    self._finish_line(ended_lf=True, had_cr=True)
                    i = cr + 2
                else:
                    self._finish_line(ended_lf=False, had_cr=True)
                    i = cr + 1
            else:
                self._feed_seg(chunk[i:nl])
                self._finish_line(ended_lf=True, had_cr=False)
                i = nl + 1

    def finish(self):
        if self._pending_cr:
            self._pending_cr = False
            self._finish_line(ended_lf=False, had_cr=True)
        elif self._in_line:
            self._finish_line(ended_lf=False, had_cr=False)

    def summary(self):
        return (self.total_bytes, self.fault_lines, self.fault_code, self.invalid_precheck)


def _is_valid_stdout_protocol(out_b, *, allow_green=False, allow_red=True, require_nonempty=False):
    """核验 stdout 已捕获字节是否只含当前状态下允许的完整 PRECHECK 协议记录；require_nonempty=True 时拒绝空输出，任何 PRECHECK FAULT、畸形/未换行/超长、非协议文本或非法混出均返回 False。"""
    if not out_b:
        return not require_nonempty
    if not out_b.endswith(b"\n"):
        return False
    green_lines = 0
    red_lines = 0
    for raw in out_b.splitlines(keepends=True):
        if not raw.endswith(b"\n") or len(raw) > MAX_RECORD_BYTES:
            return False
        body = raw[:-1]
        if allow_green and GREEN_LINE.fullmatch(body):
            green_lines += 1
        elif allow_red and _match_diag_line(RED_LINE, body):
            red_lines += 1
        else:
            return False
    if green_lines > 1 or (green_lines > 0 and red_lines > 0):
        return False
    return True


class _BoundedTimeout(Exception):
    """限量流式采集超时：即使 stdout/stderr 已先关闭再在 wait() 超时，仍完整保留已读输出、流式故障扫描状态、全量 stderr 协议扫描器、stdout/stderr 上限进度与采集 I/O 故障标记。"""

    def __init__(self, out_b, err_b, err_scan, out_truncated=False, io_fault=False, err_proto=None, out_kept=0, max_out=4 * 1024 * 1024, err_kept=0, max_err=65536, io_errors=None):
        super().__init__("bounded communicate timeout")
        self.out_b = out_b
        self.err_b = err_b
        self.err_scan = err_scan
        self.out_truncated = out_truncated
        self.io_errors = list(io_errors) if io_errors is not None else []
        self.io_fault = bool(io_fault or self.io_errors)
        self.err_proto = err_proto
        self.out_kept = out_kept
        self.max_out = max_out
        self.err_kept = err_kept
        self.max_err = max_err


def _communicate_bounded(p, timeout, *, max_out=4 * 1024 * 1024, max_err=65536):
    """全程限量采集 stdout/stderr，并对全量 stderr 字节流式核验 PRECHECK 协议与跨块故障标记，任何已打开管道的注册或读取 I/O 失败均显式报 SELFTEST_FAULT，绝不静默跳过或混同正常 EOF。"""
    import fcntl
    out_chunks, err_chunks = [], []
    out_kept, err_kept = 0, 0
    out_truncated = False
    io_errors = []
    err_scan = [b"", False]
    err_proto = _StderrProtocolScanner()
    deadline = time.monotonic() + timeout
    sel = selectors.DefaultSelector()
    saved_fl = []
    def _build_err_b():
        eb = b"".join(err_chunks)
        if err_scan[1] and not any(mk in eb for mk in _OUTER_FAULT_MARKERS):
            eb = eb + b"\nSELFTEST_FAULT: fault diagnostic seen beyond retained stderr cap\n"
        if out_truncated:
            eb = eb + b"\nSELFTEST_FAULT: stdout exceeded bounded capture cap\n"
        if io_errors:
            eb = eb + b"\nSELFTEST_FAULT: capture I/O error: " + "; ".join(io_errors).encode("utf-8", "replace") + b"\n"
        return eb
    try:
        for tag, stream in (("out", p.stdout), ("err", p.stderr)):
            if stream is None:
                continue
            if getattr(stream, "closed", False):
                io_errors.append(f"{tag} stream already closed before capture")
                continue
            try:
                fd = stream.fileno()
                fl = fcntl.fcntl(fd, fcntl.F_GETFL)
                fcntl.fcntl(fd, fcntl.F_SETFL, fl | os.O_NONBLOCK)
                saved_fl.append((fd, fl))
                sel.register(fd, selectors.EVENT_READ, tag)
            except (OSError, ValueError) as exc:
                io_errors.append(f"{tag} register failed: {exc}")
                continue
        while sel.get_map():
            rem = deadline - time.monotonic()
            if rem <= 0:
                raise _BoundedTimeout(b"".join(out_chunks), b"".join(err_chunks), err_scan, out_truncated, bool(io_errors), err_proto, out_kept=out_kept, max_out=max_out, err_kept=err_kept, max_err=max_err, io_errors=io_errors)
            try:
                events = sel.select(min(rem, 0.05))
            except InterruptedError:
                continue
            for key, _ in events:
                tag = key.data
                fd = key.fd
                batch = 0
                eof = False
                while batch < 65536:
                    try:
                        chunk = os.read(fd, 8192)
                    except BlockingIOError:
                        break
                    except InterruptedError:
                        continue
                    except OSError as exc:
                        io_errors.append(f"{tag} read failed: {exc}")
                        eof = True
                        break
                    if not chunk:
                        eof = True
                        break
                    batch += len(chunk)
                    if tag == "err":
                        _scan_fault_chunk(err_scan, chunk)
                        err_proto.feed(chunk)
                        if err_kept < max_err:
                            take = chunk[:max_err - err_kept]
                            err_chunks.append(take)
                            err_kept += len(take)
                    else:
                        if out_kept < max_out:
                            take = chunk[:max_out - out_kept]
                            out_chunks.append(take)
                            out_kept += len(take)
                            if len(take) < len(chunk):
                                out_truncated = True
                        else:
                            out_truncated = True
                if eof:
                    try:
                        sel.unregister(fd)
                    except (KeyError, ValueError):
                        pass
    finally:
        sel.close()
        for fd, fl in saved_fl:
            try:
                fcntl.fcntl(fd, fcntl.F_SETFL, fl)
            except (OSError, ValueError):
                pass
    rem = max(0.0, deadline - time.monotonic())
    try:
        p.wait(timeout=rem)
    except subprocess.TimeoutExpired:
        raise _BoundedTimeout(b"".join(out_chunks), b"".join(err_chunks), err_scan, out_truncated, bool(io_errors), err_proto, out_kept=out_kept, max_out=max_out, err_kept=err_kept, max_err=max_err, io_errors=io_errors)
    err_proto.finish()
    return b"".join(out_chunks), _build_err_b(), err_proto.summary()


def run(script, argv, env=RUN_ENV, py=(), **kw):
    _ensure_reapable_sigchld()
    kw = {"stdout": subprocess.PIPE, "stderr": subprocess.PIPE, "timeout": 30, **kw}
    timeout = kw.pop("timeout")
    grace_sec = kw.pop("grace_sec", 6.0)
    old_mask = None
    if _CANCEL_SIGS and hasattr(signal, "pthread_sigmask"):
        try:
            old_mask = signal.pthread_sigmask(signal.SIG_BLOCK, _CANCEL_SIGS)
        except (AttributeError, OSError):
            old_mask = None
    preexec = (lambda: signal.pthread_sigmask(signal.SIG_SETMASK, old_mask)) if old_mask is not None else None
    p = None
    try:
        try:
            p = subprocess.Popen([sys.executable, "-I", "-B", *py, script, *argv], env=env,
                                 start_new_session=True, preexec_fn=preexec, **kw)
        finally:
            if old_mask is not None:
                signal.pthread_sigmask(signal.SIG_SETMASK, old_mask)
        stdout, stderr, err_proto = _communicate_bounded(p, timeout)
    except _BoundedTimeout as exc:
        out_b = exc.out_b
        err_b = exc.err_b
        err_scan = exc.err_scan
        err_proto_obj = exc.err_proto
        pre_exited = p.returncode is not None
        if not pre_exited and hasattr(os, "waitid") and hasattr(os, "P_PID") and hasattr(os, "WEXITED") and hasattr(os, "WNOWAIT"):
            while True:
                try:
                    pre_exited = os.waitid(os.P_PID, p.pid, os.WEXITED | os.WNOWAIT | os.WNOHANG) is not None
                    break
                except InterruptedError:
                    continue
                except OSError:
                    break
        sent_sigs = set()
        extra_err = []
        extra_out = []
        cleanup_io_errors = []
        cleanup_out_io_errors = []
        out_trunc_state = [exc.out_truncated]
        cleanup_ok = _terminate_owned_group(
            p, grace_sec=grace_sec, sent_sigs_out=sent_sigs, stderr_chunks_out=extra_err,
            stderr_kept_init=exc.err_kept, stderr_max_keep=exc.max_err,
            stderr_scan_state=err_scan, stderr_io_errors_out=cleanup_io_errors, stderr_proto=err_proto_obj,
            stdout_chunks_out=extra_out, stdout_kept_init=exc.out_kept, stdout_max_keep=exc.max_out,
            stdout_truncated_out=out_trunc_state, stdout_io_errors_out=cleanup_out_io_errors,
        )
        if extra_out:
            out_b = out_b + b"".join(extra_out)
        if extra_err:
            err_b = err_b + b"".join(extra_err)
        if err_scan[1] and not any(mk in err_b for mk in _OUTER_FAULT_MARKERS):
            err_b = err_b + b"\nSELFTEST_FAULT: fault diagnostic seen beyond retained stderr cap\n"
        if out_trunc_state[0]:
            err_b = err_b + b"\nSELFTEST_FAULT: stdout exceeded bounded capture cap\n"
        if exc.io_errors:
            err_b = err_b + b"\nSELFTEST_FAULT: capture I/O error: " + "; ".join(exc.io_errors).encode("utf-8", "replace") + b"\n"
        if cleanup_io_errors:
            err_b = err_b + b"\nSELFTEST_FAULT: cleanup stderr I/O error: " + "; ".join(cleanup_io_errors).encode("utf-8", "replace") + b"\n"
        if cleanup_out_io_errors:
            err_b = err_b + b"\nSELFTEST_FAULT: cleanup stdout I/O error: " + "; ".join(cleanup_out_io_errors).encode("utf-8", "replace") + b"\n"
        err_proto_summary = None
        proto_bad = False
        proto_fault_seen = False
        if err_proto_obj is not None:
            err_proto_obj.finish()
            err_proto_summary = err_proto_obj.summary()
            _, p_fault_lines, _, p_invalid = err_proto_summary
            proto_bad = bool(p_invalid or p_fault_lines > 1)
            proto_fault_seen = bool(p_fault_lines > 0)
        if not cleanup_ok:
            return _RunResult(125, out_b, err_b + b"\nouter cleanup failed: descendants survived timeout",
                              err_proto=err_proto_summary, capture_fault="outer cleanup failed")
        if pre_exited:
            # 主进程在超时前已退出，仅因遗留后代仍持有输出管道才触发超时：
            # 绝不伪装为 TIMEOUT 掩盖崩溃，也绝不按正常退出判通过，保留真实退出码与已收诊断归为 FAULT。
            detail = (b"main process exited before pipe timeout (rc=%r)\n" % (p.returncode,)) + err_b
            return _RunResult(125, out_b, detail, timed_out=False, err_proto=err_proto_summary,
                              capture_fault="main process exited before pipe timeout")
        if p.returncode is None or p.returncode >= 0 or (-p.returncode) not in sent_sigs:
            # 清理期间子进程以非监督器所发信号或非信号方式异常退出（如宽限期内崩溃），按 FAULT 上报，绝不误判为 TIMEOUT。
            detail = (b"process exited abnormally during timeout cleanup (rc=%r, sent=%r)\n" % (
                p.returncode, sorted(sent_sigs))) + err_b
            return _RunResult(125, out_b, detail, timed_out=False, err_proto=err_proto_summary,
                              capture_fault="process exited abnormally during timeout cleanup")
        out_proto_bad = not _is_valid_stdout_protocol(out_b, allow_green=False)
        if err_scan[1] or out_trunc_state[0] or out_proto_bad or exc.io_fault or cleanup_io_errors or cleanup_out_io_errors or proto_bad or proto_fault_seen:
            # 超时前或清理宽限期内子进程已输出未捕获 Traceback、SELFTEST_FAULT、任何 PRECHECK FAULT、畸形/错位 stdout 或 stderr 协议记录、未达 EOF 排空或采集 I/O 故障，归为 FAULT，绝不记为普通 TIMEOUT。
            detail = b"process emitted fault diagnostic during timeout cleanup\n" + err_b
            if b"Traceback (most recent call last):" not in detail and b"SELFTEST_FAULT:" not in detail:
                if proto_bad:
                    detail = detail + b"\nSELFTEST_FAULT: malformed PRECHECK record on stderr before timeout\n"
                elif proto_fault_seen:
                    detail = detail + b"\nSELFTEST_FAULT: PRECHECK FAULT emitted on stderr before timeout\n"
                elif out_proto_bad:
                    detail = detail + b"\nSELFTEST_FAULT: malformed or misplaced PRECHECK record on stdout before timeout\n"
                else:
                    detail = detail + b"\nSELFTEST_FAULT: fault diagnostic seen beyond retained stderr cap\n"
            return _RunResult(125, out_b, detail, timed_out=False, err_proto=err_proto_summary,
                              capture_fault="fault diagnostic or protocol violation during timeout")
        return _RunResult(124, out_b, err_b, timed_out=True, err_proto=err_proto_summary)
    except BaseException:
        if p is not None:
            _terminate_owned_group(p, grace_sec=grace_sec)
        raise
    for stream in (p.stdout, p.stderr):
        try:
            if stream is not None:
                stream.close()
        except OSError:
            pass
    err_out = stderr or b""
    desc_ok, desc_err = _check_no_surviving_descendants()
    if not desc_ok:
        err_out = err_out + (b"\n" if err_out and not err_out.endswith(b"\n") else b"") + (
            f"SELFTEST_FAULT: {desc_err}\n".encode("utf-8")
        )
        return _RunResult(125, stdout or b"", err_out, err_proto=err_proto, capture_fault=desc_err)
    cap_fault = "capture fault in stderr" if b"SELFTEST_FAULT:" in err_out else None
    return _RunResult(p.returncode, stdout or b"", err_out, err_proto=err_proto, capture_fault=cap_fault)


def _read_bounded_reg_file(path, max_bytes):
    """以 O_NOFOLLOW|O_NONBLOCK 打开并核验普通文件后有界读取，返回 (bytes_or_None, err_str_or_None)；文件不存在返回 (b'', None)。"""
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
    try:
        fd = os.open(path, flags)
    except FileNotFoundError:
        return b"", None
    except OSError as exc:
        return None, f"open failed ({exc.strerror or exc})"
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            return None, "non-regular file"
        chunks, total = [], 0
        while total < max_bytes + 1:
            ch = os.read(fd, max_bytes + 1 - total)
            if not ch:
                break
            chunks.append(ch)
            total += len(ch)
        if total > max_bytes:
            return None, f"exceeded {max_bytes} byte cap"
        return b"".join(chunks), None
    except OSError as exc:
        return None, f"read failed ({exc.strerror or exc})"
    finally:
        os.close(fd)


def _read_private_marker(path, max_bytes=8192):
    """安全读取自测私有目录内的标记文件（O_NOFOLLOW|O_NONBLOCK + 普通文件核验 + 有界读取），绝不跟随符号链接、阻塞于 FIFO 或无界读入。"""
    raw, err = _read_bounded_reg_file(path, max_bytes)
    if err is not None:
        return f"SELFTEST_FAULT: marker {err}".encode("utf-8", "replace")
    return raw


def _check_tmp_exec(tmp):
    """核验临时目录允许执行脚本（非 noexec 挂载），防止故障 git 包装夹具被 PATH 静默回退到系统 git。"""
    probe = None
    try:
        fd, probe = tempfile.mkstemp(prefix=".exec-probe-", dir=tmp)
        with os.fdopen(fd, "wb") as f:
            f.write(b"#!/bin/sh\nexit 0\n")
        os.chmod(probe, 0o700)
        p = subprocess.run([probe], stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=5)
        return p.returncode == 0
    except (OSError, subprocess.SubprocessError):
        return False
    finally:
        if probe is not None:
            try:
                os.unlink(probe)
            except OSError:
                pass


def git_fixture(tmp, name, code):
    """把自测的 git 调用约束在指定行为上，其余请求转交真实 git。"""
    d = os.path.join(tmp, name)
    os.makedirs(d)
    script = "import os, subprocess, sys\ngit = %r\nargv = sys.argv[1:]\n%s\nos.execv(git, [git, *argv])" % (
        shutil.which("git"), code)
    path = os.path.join(d, "git")
    with open(path, "w", encoding="utf-8") as f:
        f.write("#!/bin/sh\nexec %s -I -c %s \"$@\"\n" %
                (shlex.quote(sys.executable), shlex.quote(script)))
    os.chmod(path, 0o755)
    return {**RUN_ENV, "PATH": d + os.pathsep + RUN_ENV["PATH"]}


def codes(rc, stdout, stderr, *, allow_empty_red=False, allow_empty_fault=False, err_proto=None):
    """按退出码逐行核验完整记录格式与允许类型，分别返回 (RED 规则码集合, 唯一 FAULT 故障码或 None)；协议不符、含未捕获 Traceback/SELFTEST_FAULT 或退出 1 无红行（除非显式放行断/满管道）返回 None。"""
    if rc not in (0, 1, 2):
        return None
    if b"Traceback (most recent call last):" in stderr or b"SELFTEST_FAULT:" in stderr:
        return None
    if stdout and not stdout.endswith(b"\n"):
        return None
    out_lines = stdout.splitlines(keepends=True)
    red_codes, fault_code, fault_lines = set(), None, 0
    if rc == 0:
        if len(out_lines) != 1 or not out_lines[0].endswith(b"\n") or len(out_lines[0]) > MAX_RECORD_BYTES or not GREEN_LINE.fullmatch(out_lines[0][:-1]):
            return None
    else:
        for raw_out in out_lines:
            if not raw_out.endswith(b"\n") or len(raw_out) > MAX_RECORD_BYTES:
                return None
            m = _match_diag_line(RED_LINE, raw_out[:-1])
            if not m:
                return None
            red_codes.add(m.group(1).decode())
        if rc == 1 and not red_codes and not allow_empty_red:
            return None
    if err_proto is not None:
        err_total, fault_lines, fault_code, invalid_precheck = err_proto
        if invalid_precheck:
            return None
        if rc != 2 and fault_lines > 0:
            return None
        if rc == 2 and fault_lines != 1 and not (allow_empty_fault and fault_lines == 0 and err_total == 0):
            return None
        return red_codes, fault_code
    for raw in stderr.splitlines(keepends=True):
        if not raw.startswith(b"PRECHECK"):
            continue
        if rc != 2 or not raw.endswith(b"\n") or len(raw) > MAX_RECORD_BYTES:
            return None
        m = _match_diag_line(FAULT_LINE, raw[:-1])
        if not m:
            return None
        fault_code = m.group(1).decode()
        fault_lines += 1
    if rc == 2 and fault_lines != 1 and not (allow_empty_fault and fault_lines == 0 and not stderr):
        return None
    return red_codes, fault_code


def _expect_codes(rc, want):
    """将用例期望规范化为 (red_codes, fault_code) 二元组，禁止将 RED 与 FAULT 混入同一集合比较。"""
    if rc == 0:
        if want != set():
            raise ValueError("rc=0 期望空集，实际为 %r" % (want,))
        return set(), None
    if rc == 1:
        if not isinstance(want, set):
            raise ValueError("rc=1 期望红码集合，实际为 %r" % (want,))
        return want, None
    if rc == 2:
        if isinstance(want, tuple) and len(want) == 2 and isinstance(want[0], set) and (want[1] is None or isinstance(want[1], str)):
            return want
        if isinstance(want, set) and len(want) == 1:
            return set(), next(iter(want))
        raise ValueError("rc=2 含红项时须显式传 (red_codes, fault_code) 二元组，实际为 %r" % (want,))
    raise ValueError("不支持的退出码期望：%r" % (rc,))


def _is_valid_cli_protocol(got, *, allow_empty_red=False, allow_empty_fault=False, allow_rcs=(), allow_unescaped_red_obj=None, allow_internal=False):
    """区分有效预检协议输出（或显式声明的非 0/1/2 预期异常退出）与进程崩溃/无记录退出；退出码 0/1/2 始终校验协议，且非预期 INTERNAL 异常一律归为自测故障而非有效检出。"""
    if got is None:
        return True
    rc, out_b, err_b = got
    if getattr(got, "capture_fault", None) or b"Traceback (most recent call last):" in err_b or b"SELFTEST_FAULT:" in err_b:
        return False
    if rc not in (0, 1, 2):
        return rc in allow_rcs
    err_proto = getattr(got, "err_proto", None)
    parsed = codes(rc, out_b, err_b, allow_empty_red=allow_empty_red, allow_empty_fault=allow_empty_fault,
                   err_proto=err_proto)
    if parsed is not None:
        if rc == 2 and parsed[1] == "INTERNAL" and not allow_internal:
            return False
        return True
    if allow_unescaped_red_obj is not None and rc == 1 and out_b.endswith(b"\n") and len(out_b) <= MAX_RECORD_BYTES:
        # 仅放行夹具中已知单个对象名内部的未转义换行（单条完整红行，绝不放行额外记录或跳过 stderr 协议校验）。
        if err_proto is not None:
            _, p_fault_lines, _, p_invalid = err_proto
            if p_invalid or p_fault_lines > 0:
                return False
        else:
            sc = _StderrProtocolScanner()
            sc.feed(err_b)
            sc.finish()
            _, p_fault_lines, _, p_invalid = sc.summary()
            if p_invalid or p_fault_lines > 0:
                return False
        if b"\n" not in allow_unescaped_red_obj:
            return False
        pat = rb"^PRECHECK RED ([A-Z0-9_]+) (" + re.escape(allow_unescaped_red_obj) + rb") ([^\r\n]+)$"
        return _match_diag_line(re.compile(pat), out_b[:-1]) is not None
    return False


def _is_valid_timeout_cli_output(got):
    """核验超时结果的已捕获 stdout/stderr：绝不允许把已写出 PRECHECK FAULT、终端 GREEN 或畸形/错位记录的挂起归为 TIMEOUT。"""
    _, out_b, err_b = got
    if not _is_valid_stdout_protocol(out_b, allow_green=False):
        return False
    err_proto = getattr(got, "err_proto", None)
    if err_proto is not None:
        _, p_fault_lines, _, p_invalid = err_proto
    else:
        sc = _StderrProtocolScanner()
        sc.feed(err_b)
        sc.finish()
        _, p_fault_lines, _, p_invalid = sc.summary()
    return not p_invalid and p_fault_lines == 0


def _record_cli_result(results, name, ok, got, *, allow_empty_red=False, allow_empty_fault=False, allow_rcs=(), allow_unescaped_red_obj=None):
    if got is not None and (getattr(got, "capture_fault", None) or b"Traceback (most recent call last):" in got[2] or b"SELFTEST_FAULT:" in got[2]):
        detail = b"CLI_FAULT(uncaught Python Traceback, rc=%d): %s" % (got[0], got[2][:512])
        results.append((name, False, (125, got[1], detail), "FAULT"))
        return
    if ok:
        results.append((name, True, got, "PASS"))
        return
    if got is None:
        results.append((name, False, None, "FAIL"))
        return
    rc = got[0]
    if getattr(got, "timed_out", False):
        if not _is_valid_timeout_cli_output(got):
            detail = b"CLI_FAULT(invalid or misplaced PRECHECK protocol before timeout, rc=%d): %s" % (rc, (got[2] or got[1])[:512])
            results.append((name, False, (125, got[1], detail), "FAULT"))
            return
        results.append((name, False, got, "TIMEOUT"))
        return
    if rc < 0 or rc == 125:
        results.append((name, False, got, "FAULT"))
        return
    if _is_valid_cli_protocol(got, allow_empty_red=allow_empty_red, allow_empty_fault=allow_empty_fault,
                              allow_rcs=allow_rcs, allow_unescaped_red_obj=allow_unescaped_red_obj):
        results.append((name, False, got, "FAIL"))
        return
    detail = b"CLI_FAULT(missing or invalid PRECHECK protocol, rc=%d): %s" % (rc, (got[2] or got[1])[:512])
    results.append((name, False, (125, got[1], detail), "FAULT"))


def _combine_r47_results(name, got_closed, got_r47_c, r47_status, r47_green):
    """独立分类 R47 的两次运行与金丝雀状态，按 FAULT > TIMEOUT > FAIL > PASS 汇总，避免任一次运行的信号终止/超时/故障被另一次非零退出掩盖。"""
    parts = []
    _record_cli_result(
        parts, "r47_closed",
        got_closed[0] == 0 and got_closed[1] == r47_green,
        _repack_run(got_closed, stderr=b""),
        allow_empty_fault=True,
    )
    _record_cli_result(
        parts, "r47_canary",
        got_r47_c[0] == 0 and got_r47_c[1] == r47_green and r47_status == b"CLEAN\n",
        _repack_run(got_r47_c, stderr=b""),
        allow_empty_fault=True,
    )
    valid_r47_status = (r47_status == b"CLEAN\n") or (
        r47_status.startswith(b"LEAKED:") and len(r47_status) > len(b"LEAKED:")
    )
    if r47_status and not valid_r47_status:
        parts.append(("r47_canary_state", False, (125, got_r47_c[1], b"SELFTEST_FAULT: unexpected r47 canary state " + r47_status[:256]), "FAULT"))
    elif got_r47_c[0] in (0, 1, 2) and not r47_status:
        parts.append(("r47_canary_missing", False, (125, got_r47_c[1], b"SELFTEST_FAULT: r47 canary marker missing (rc=%d)" % got_r47_c[0]), "FAULT"))
    prio = {"FAULT": 3, "TIMEOUT": 2, "FAIL": 1, "PASS": 0}
    worst = max(parts, key=lambda e: prio.get(e[3], 3))
    return (name, worst[1], worst[2], worst[3])


def _is_clean_selftest_fail(got):
    """严格核验外层断言脚本退出 10 的失败协议：零 stdout、stderr 未被 64 KiB 上限截断、无捕获/协议故障、无 Traceback/SELFTEST_FAULT/SELFTEST_PASS、完整换行且每行均为合法 UTF-8 的 SELFTEST_FAIL: 记录。"""
    rc, out_b, err_b = got
    if rc != 10 or out_b != b"":
        return False
    if getattr(got, "capture_fault", None) or getattr(got, "timed_out", False):
        return False
    err_proto = getattr(got, "err_proto", None)
    if err_proto is None:
        sc = _StderrProtocolScanner()
        sc.feed(err_b)
        sc.finish()
        err_proto = sc.summary()
    p_err_total, p_fault_lines, _, p_invalid = err_proto
    if p_invalid or p_fault_lines > 0 or p_err_total != len(err_b):
        return False
    if b"Traceback (most recent call last):" in err_b or b"SELFTEST_FAULT:" in err_b or b"SELFTEST_PASS" in err_b:
        return False
    if not err_b.endswith(b"\n"):
        return False
    try:
        txt = err_b.decode("utf-8")
    except UnicodeDecodeError:
        return False
    lines = txt.splitlines()
    return bool(lines) and all(ln.startswith("SELFTEST_FAIL:") for ln in lines)


def _record_assert_script_result(results, name, got):
    rc, out_b, err_b = got
    err_proto = getattr(got, "err_proto", None)
    if err_proto is None:
        sc = _StderrProtocolScanner()
        sc.feed(err_b)
        sc.finish()
        err_proto = sc.summary()
    p_err_total, p_fault_lines, _, p_invalid = err_proto
    if getattr(got, "capture_fault", None) or p_invalid or p_fault_lines > 0 or p_err_total != len(err_b) or b"Traceback (most recent call last):" in err_b or b"SELFTEST_FAULT:" in err_b:
        detail = b"SCRIPT_FAULT(crashed, truncated stderr, or faulted, rc=%d): %s" % (rc, (err_b or out_b)[:512])
        results.append((name, False, (125, out_b, detail), "FAULT"))
        return
    if getattr(got, "timed_out", False):
        if out_b or err_b or p_err_total > 0:
            detail = b"SCRIPT_FAULT(unexpected output before timeout, rc=%d): %s" % (rc, (err_b or out_b)[:512])
            results.append((name, False, (125, out_b, detail), "FAULT"))
            return
        results.append((name, False, got, "TIMEOUT"))
        return
    if rc == 0 and out_b == b"SELFTEST_PASS\n" and err_b == b"" and p_err_total == 0:
        results.append((name, True, got, "PASS"))
        return
    if _is_clean_selftest_fail(got):
        results.append((name, False, got, "FAIL"))
        return
    detail = b"SCRIPT_FAULT(invalid or contradictory assertion protocol, rc=%d): %s" % (rc, (err_b or out_b)[:512])
    results.append((name, False, (125, out_b, detail), "FAULT"))


def _eval_combined_probe_runner(got_case, cleanup_confirmed, cleanup_failed_detail):
    """归整外层组合探针运行器终态：先拦截全量 stderr 协议摘要（含超出 64 KiB 上限的 PRECHECK FAULT/畸形行）、故障诊断、意外 stdout 与超时，再核对退出码 0 与 CLEANUP_DONE。"""
    out_b = got_case[1] or b""
    err_b = got_case[2] or b""
    err_proto = getattr(got_case, "err_proto", None)
    if err_proto is None:
        sc = _StderrProtocolScanner()
        sc.feed(err_b)
        sc.finish()
        err_proto = sc.summary()
    _, p_fault_lines, _, p_invalid = err_proto
    proto_bad = bool(p_invalid or p_fault_lines > 0)
    if (getattr(got_case, "capture_fault", None)
            or proto_bad or bool(out_b)
            or b"Traceback (most recent call last):" in err_b or b"SELFTEST_FAULT:" in err_b
            or getattr(got_case, "timed_out", False)
            or got_case[0] != 0 or not cleanup_confirmed or cleanup_failed_detail is not None):
        if getattr(got_case, "capture_fault", None) or b"Traceback (most recent call last):" in err_b or b"SELFTEST_FAULT:" in err_b:
            detail = err_b or str(getattr(got_case, "capture_fault", "")).encode("utf-8", "replace")
        elif proto_bad:
            detail = err_b or ("组合探针运行器 stderr 含非法或意外 PRECHECK 协议记录 proto=%r" % (err_proto,)).encode("utf-8")
        elif out_b:
            detail = ("组合探针运行器产生意外 stdout：%r" % (out_b[:256],)).encode("utf-8")
        elif cleanup_failed_detail is not None:
            detail = cleanup_failed_detail.encode("utf-8")
        else:
            detail = err_b or ("组合探针运行器异常退出、清理失败或总超时 rc=%d" % got_case[0]).encode("utf-8")
        return ("探针:runner", False, (125, out_b, detail), "FAULT")
    return ("探针:runner", True, (0, b"", b""), "PASS")


_MAX_PROBE_LOG_BYTES = 1 * 1024 * 1024
_MAX_PROBE_LOG_LINE_BYTES = 16384


def _read_combined_probe_log(path, expected_ids, *, max_total_bytes=_MAX_PROBE_LOG_BYTES, max_line_bytes=_MAX_PROBE_LOG_LINE_BYTES, started_out=None):
    """以 O_NOFOLLOW|O_NONBLOCK + 普通文件核验 + 总字节/单行上限安全读取并解析组合探针日志；尾部截断时保留已完成前置行的诊断并把整轮判为 FAULT。"""
    raw, err = _read_bounded_reg_file(path, max_total_bytes)
    if err is not None:
        return {}, False, "读取探针日志失败：%s" % err
    if not raw:
        return {}, False, None
    trunc_err = None
    if not raw.endswith(b"\n"):
        trunc_err = "探针日志尾部截断或缺少换行"
        last_nl = raw.rfind(b"\n")
        raw = raw[:last_nl + 1] if last_nl >= 0 else b""
    decoded_lines = []
    line_err = None
    for idx, raw_ln in enumerate(raw[:-1].split(b"\n") if raw else [], 1):
        if len(raw_ln) > max_line_bytes:
            line_err = line_err or ("探针日志第 %d 行超过 %d 字节上限" % (idx, max_line_bytes))
            continue
        if not raw_ln or raw_ln != raw_ln.strip() or b"\r" in raw_ln:
            line_err = line_err or ("探针日志第 %d 行格式畸形或为空行" % idx)
            continue
        try:
            decoded_lines.append(raw_ln.decode("utf-8"))
        except UnicodeDecodeError as exc:
            line_err = line_err or ("探针日志第 %d 行含非法 UTF-8 字节：%s" % (idx, exc))
    probe_done, cleanup_confirmed, cleanup_failed_detail = _parse_combined_probe_log(
        decoded_lines, expected_ids, started_out=started_out,
    )
    if line_err is not None or trunc_err is not None:
        cleanup_confirmed = False
        cleanup_failed_detail = cleanup_failed_detail or line_err or trunc_err
    return probe_done, cleanup_confirmed, cleanup_failed_detail


def _parse_combined_probe_log(lines, expected_ids, *, started_out=None):
    """解析组合探针 JSONL 日志：严格校验三元组全字符串字段、合法事件类型与每探针唯一一次 START 后接唯一一次终态的顺序，要求全部预期探针均完成 START→终态后，在末尾出现唯一 CLEANUP_DONE；缺失/重复/乱序 START、未知 ID、非字符串字段、重复终态或后置记录一律判故障。"""
    expected_set = set(expected_ids)
    valid_terminals = {"PASS", "FAIL", "TIMEOUT", "FAULT"}
    probe_started = set()
    probe_done = {}
    cleanup_confirmed = False
    cleanup_done_seen = False
    cleanup_failed_detail = None
    for raw_ln in lines:
        if len(raw_ln) > _MAX_PROBE_LOG_LINE_BYTES:
            cleanup_confirmed = False
            cleanup_failed_detail = cleanup_failed_detail or ("探针日志单行超过 %d 字符上限" % _MAX_PROBE_LOG_LINE_BYTES)
            continue
        ln = raw_ln.strip()
        if not ln:
            continue
        if cleanup_done_seen:
            cleanup_confirmed = False
            cleanup_failed_detail = cleanup_failed_detail or ("探针日志在 CLEANUP_DONE 之后仍出现记录：%r" % ln[:120])
        try:
            rec = json.loads(ln)
            if not isinstance(rec, list) or len(rec) != 3:
                raise ValueError("invalid probe log record")
            kind, pid, detail = rec
            if not isinstance(kind, str) or not isinstance(pid, str) or not isinstance(detail, str):
                raise ValueError("invalid probe log record types")
        except Exception:
            cleanup_confirmed = False
            cleanup_failed_detail = cleanup_failed_detail or ("探针日志损坏：%r" % ln[:120])
            continue
        if kind == "CLEANUP_DONE":
            if pid != "" or detail != "":
                cleanup_confirmed = False
                cleanup_failed_detail = cleanup_failed_detail or ("探针日志 CLEANUP_DONE 字段非法：pid=%r detail=%r" % (pid, detail[:80]))
            elif cleanup_done_seen:
                cleanup_confirmed = False
                cleanup_failed_detail = cleanup_failed_detail or "探针日志重复记录 CLEANUP_DONE"
            elif cleanup_failed_detail is not None:
                cleanup_confirmed = False
            elif probe_started != expected_set or set(probe_done.keys()) != expected_set:
                cleanup_confirmed = False
                cleanup_failed_detail = "探针日志在全部预期探针完成 START 与终态前提前记录 CLEANUP_DONE"
            else:
                cleanup_confirmed = True
            cleanup_done_seen = True
        elif kind == "CLEANUP_FAILED":
            cleanup_confirmed = False
            if pid != "":
                cleanup_failed_detail = cleanup_failed_detail or ("探针日志 CLEANUP_FAILED 字段非法：pid=%r" % (pid,))
            else:
                cleanup_failed_detail = cleanup_failed_detail or (detail or "cleanup failed")
        elif kind == "START":
            if pid not in expected_set or detail != "":
                cleanup_confirmed = False
                cleanup_failed_detail = cleanup_failed_detail or ("探针日志 START 记录非法：pid=%r detail=%r" % (pid, detail[:80]))
            elif pid in probe_done:
                ord_msg = "探针日志在终态之后重复出现 START：%s" % pid
                cleanup_confirmed = False
                cleanup_failed_detail = cleanup_failed_detail or ord_msg
                probe_done[pid] = ("FAULT", ord_msg)
            elif pid in probe_started:
                dup_s_msg = "探针日志重复记录 START：%s" % pid
                cleanup_confirmed = False
                cleanup_failed_detail = cleanup_failed_detail or dup_s_msg
                probe_done[pid] = ("FAULT", dup_s_msg)
            else:
                probe_started.add(pid)
        else:
            if pid not in expected_set:
                cleanup_confirmed = False
                cleanup_failed_detail = cleanup_failed_detail or ("探针日志含未知终态 ID：%r (%r)" % (pid, kind))
                continue
            if kind not in valid_terminals:
                bad_msg = "探针日志含未知终态类型 %s：%r" % (pid, kind)
                cleanup_confirmed = False
                cleanup_failed_detail = cleanup_failed_detail or bad_msg
                probe_done[pid] = ("FAULT", bad_msg)
                continue
            if pid not in probe_started:
                ns_msg = "探针日志缺失前置 START 即出现终态 %s：%r" % (pid, kind)
                cleanup_confirmed = False
                cleanup_failed_detail = cleanup_failed_detail or ns_msg
                probe_done[pid] = ("FAULT", ns_msg)
                continue
            if pid in probe_done:
                dup_msg = "探针日志重复终态 %s：%r vs %r" % (pid, probe_done[pid][0], kind)
                cleanup_confirmed = False
                cleanup_failed_detail = cleanup_failed_detail or dup_msg
                probe_done[pid] = ("FAULT", dup_msg)
            else:
                probe_done[pid] = (kind, detail)
    if started_out is not None:
        started_out.update(probe_started)
    return probe_done, cleanup_confirmed, cleanup_failed_detail


def _probe_result_entry(cname, status, detail):
    """将组合探针日志中的终态记录规整为结果元组；仅显式 FAIL 记为断言失败，未知终态一律归为协议故障 FAULT。"""
    detail_s = detail if isinstance(detail, str) else repr(detail)
    if status == "PASS":
        return (cname, True, (0, b"", b""), "PASS")
    if status == "FAIL":
        return (cname, False, (1, b"", detail_s.encode("utf-8")), "FAIL")
    if status == "TIMEOUT":
        return (cname, False, (124, b"", detail_s.encode("utf-8")), "TIMEOUT")
    if status == "FAULT":
        return (cname, False, (125, b"", detail_s.encode("utf-8")), "FAULT")
    return (cname, False, (125, b"", ("未知探针终态 %r: %s" % (status, detail_s)).encode("utf-8")), "FAULT")


def apply(files, edits):
    files = dict(files)
    for k, v in edits.items():
        if v is None:
            files.pop(k, None)
        else:
            files[k] = v
    return files


def build(tmp):
    assert len({c[0] for c in CASES}) == len(CASES), "用例名重复"
    os.makedirs(tmp, exist_ok=True)
    if not _check_tmp_exec(tmp):
        raise RuntimeError(f"临时目录 {tmp!r} 不可执行（可能为 noexec 挂载），无法运行 git 包装夹具")
    repo = Repo(os.path.join(os.fsencode(tmp), "仓库 r".encode("utf-8")))  # 非 ASCII 且含空格的仓库路径
    base = repo.commit(BASE)
    heads, parents = {}, {}
    for case in CASES:
        name, edits = case[:2]
        parents[name] = repo.commit(apply(BASE, case[6])) if len(case) > 6 else base
        heads[name] = repo.commit(apply(BASE, edits), parents[name])
    # 两次遍历同一树都要计费；固定小预算模拟超过单份预算一半的真实 Git 树。
    budget_tree = apply(BASE, {F + f"verification/budget/F{i:03d}".encode(): X for i in range(100)})
    repo.budget_base = repo.commit(budget_tree)
    repo.budget_head = repo.commit(budget_tree, repo.budget_base)
    # 第 3 条：暂存区与工作树里放上会被判红的东西，并用普通文件掩盖提交里的符号链接（R5-B6）。
    git(repo.path, "read-tree", base)
    for path in ("lakefile.lean", "Chan/Thm/link.lean"):
        git(repo.path, "update-index", "--add", "--cacheinfo", "100644,%s,%s" % (
            repo.blob(b"module\n").decode(), FM + path))
    os.makedirs(os.path.join(repo.path, b(FM + "Chan/Thm")))
    with open(os.path.join(repo.path, b(FM + "Chan/Thm/link.lean")), "wb") as f:
        f.write(b"module\n")
    # 缺失对象：整仓复制一份（测试仓库的对象都是松散对象），删掉绿例被审提交的根树对象。
    green = heads["proof 改 Thm"]
    git(repo.path, "update-ref", "refs/heads/test-base", base)
    git(repo.path, "update-ref", "HEAD", green)
    git(repo.path, "tag", "-a", "-m", "test", "annotated", green)
    git(repo.path, "update-ref", "refs/heads/ambig-ref", base)
    git(repo.path, "update-ref", "refs/tags/ambig-ref", green)
    git(repo.path, "update-ref", "refs/tags/desc-tag", base)
    repo.describe_rev = f"desc-tag-1-g{green[:7]}"
    git(repo.path, "update-ref", f"refs/heads/{green[:8]}", base)
    # 存在同名 refs/tags/HEAD 时，HEAD 必须严格解析仓库自身 HEAD，不得回退到标签。
    repo.head_tag_branch = os.path.join(os.path.dirname(repo.path), b"head-tag-branch")
    shutil.copytree(repo.path, repo.head_tag_branch)
    git(repo.head_tag_branch, "update-ref", "refs/heads/head-cur", green)
    git(repo.head_tag_branch, "symbolic-ref", "HEAD", "refs/heads/head-cur")
    git(repo.head_tag_branch, "update-ref", "refs/tags/HEAD", base)
    repo.head_tag_detached = os.path.join(os.path.dirname(repo.path), b"head-tag-detached")
    shutil.copytree(repo.path, repo.head_tag_detached)
    git(repo.head_tag_detached, "update-ref", "--no-deref", "HEAD", green)
    git(repo.head_tag_detached, "update-ref", "refs/tags/HEAD", base)
    repo.head_tag_unborn = os.path.join(os.path.dirname(repo.path), b"head-tag-unborn")
    shutil.copytree(repo.path, repo.head_tag_unborn)
    git(repo.head_tag_unborn, "symbolic-ref", "HEAD", "refs/heads/unborn-branch")
    git(repo.head_tag_unborn, "update-ref", "refs/tags/HEAD", green)
    # 缺失完整 SHA 但存在同名分支时，不得静默解析到该分支指向的另一提交。
    repo.missing_sha = "1" * 40
    git(repo.path, "update-ref", "refs/heads/" + repo.missing_sha, green)
    # 仓库级短名（如 ORIG_HEAD）与 refs/heads/ORIG_HEAD 共存时：短名被拒，完整 refs/ 引用明确指向分支。
    with open(os.path.join(repo.path, b".git", b"ORIG_HEAD"), "wb") as f:
        f.write(base.encode() + b"\n")
    git(repo.path, "update-ref", "refs/heads/ORIG_HEAD", green)
    # 仅有下级引用的前缀名不得经 for-each-ref 展开扫描，show-ref --verify --hash 精确拒绝前缀名、放行完整名。
    git(repo.path, "update-ref", "refs/heads/prefix-only/child", green)
    # 根树中的非受管目录条目指向 blob 时仍应报 TREE_FORM，且不读非受管子树正文。
    repo.bad_root_dir = repo.commit(apply(BASE, root_edit(b"rust", (b"40000", b"not a tree\n"))), base)
    # 根树中含 Git 保留路径名（. / .. / .git / git~1 及其反斜杠分段/NTFS/HFS+ 变体）且未改受管路径：候选报 TREE_FORM，基线报 BASE_FORM。
    repo.reserved_roots = {
        name: repo.commit(apply(BASE, {name: X}), base)
        for name in (b".", b"..", b".git", b".GIT", b".git.", b".git ", b".git::$DATA",
                     b"GIT~1", b"git~1.", b"git~1::$DATA", ".g\u200cit".encode("utf-8"),
                     b"foo\\.git", b".git\\foo", b"a\\..\\b")
    }
    repo.reserved_base_head = repo.commit(apply(BASE, {}), repo.reserved_roots[b".git"])
    repo.reserved_dot_base_head = repo.commit(apply(BASE, {}), repo.reserved_roots[b".git."])
    repo.reserved_backslash_base_head = repo.commit(apply(BASE, {}), repo.reserved_roots[b"foo\\.git"])
    repo.legit_git2 = repo.commit(apply(BASE, {b"git~2": X}), base)
    repo.legit_soft_hyphen = repo.commit(apply(BASE, {".g\u00adit".encode("utf-8"): X}), base)
    repo.legit_hfs_dot = repo.commit(apply(BASE, {".g\u200cit.".encode("utf-8"): X}), base)
    repo.nongit = os.path.join(os.path.dirname(repo.path), b"not-a-git-repo")
    os.makedirs(repo.nongit)
    # 位于合法仓库内部的非仓库子目录（含无 .git 与空伪 .git 两种）：严禁向上发现外层仓库。
    repo.nested_subdir = os.path.join(repo.path, b"nested-nonrepo")
    os.makedirs(repo.nested_subdir)
    repo.nested_fake_git = os.path.join(repo.path, b"nested-fake-git")
    os.makedirs(os.path.join(repo.nested_fake_git, b".git"))
    # 含冒号路径会截断 GIT_CEILING_DIRECTORIES 分隔符；用 --git-dir 精确绑定连带含空伪 .git 的子目录也一并挡住。
    colon_repo = os.path.join(os.path.dirname(repo.path), b"colon:repo")
    shutil.copytree(repo.path, colon_repo)
    repo.nested_colon_subdir = os.path.join(colon_repo, b"sub")
    os.makedirs(repo.nested_colon_subdir)
    repo.nested_colon_fake_git = os.path.join(colon_repo, b"nested-fake-git")
    os.makedirs(os.path.join(repo.nested_colon_fake_git, b".git"), exist_ok=True)
    # 仅含 HEAD、无 objects/refs 的伪 .git 子目录：可通过 HEAD 形态预检，但 --git-dir 精确绑定必须拒绝，若退化为 -C 则会向上发现外层 colon:repo。
    repo.nested_colon_fake_git_head = os.path.join(colon_repo, b"nested-fake-git-head")
    os.makedirs(os.path.join(repo.nested_colon_fake_git_head, b".git"), exist_ok=True)
    with open(os.path.join(repo.nested_colon_fake_git_head, b".git", b"HEAD"), "wb") as f:
        f.write(b"ref: refs/heads/main\n")
    # 链接工作树（.git 为 gitfile）与裸仓库本身均应合法可用；裸仓库子目录 objects 不应向上发现外层裸仓库。
    repo.linked_wt = os.path.join(os.path.dirname(repo.path), b"linked-wt")
    git(repo.path, "worktree", "add", "--detach", repo.linked_wt, base)
    repo.linked_wt_crlf = os.path.join(os.path.dirname(repo.path), b"linked-wt-crlf")
    git(repo.path, "worktree", "add", "--detach", repo.linked_wt_crlf, base)
    wt_crlf_gd = open(os.path.join(repo.linked_wt_crlf, b".git"), "rb").read()[8:].rstrip(b"\r\n")
    wt_crlf_cd = os.path.join(wt_crlf_gd, b"commondir")
    cd_raw = open(wt_crlf_cd, "rb").read().rstrip(b"\r\n")
    with open(wt_crlf_cd, "wb") as f:
        f.write(cd_raw + b"\r\n\n")
    # 主仓库位于含换行符的上级目录时，git worktree add 生成的 gitfile 目标内部带 LF，必须照常放行。
    parent_lf = os.path.join(os.path.dirname(repo.path), b"parent\nline")
    repo_under_lf = os.path.join(parent_lf, b"repo")
    shutil.copytree(repo.path, repo_under_lf)
    repo.linked_wt_lf = os.path.join(os.path.dirname(repo.path), b"linked-wt-lf")
    git(repo_under_lf, "worktree", "add", "--detach", repo.linked_wt_lf, base)
    # 符号链接加 .. 路径与经符号链接访问相对 gitfile：必须按文件系统语义解析，不得词法折叠到错误的同名仓库。
    wrong_tree = os.path.join(os.path.dirname(repo.path), b"sym-wrong")
    real_tree = os.path.join(os.path.dirname(repo.path), b"sym-real")
    os.makedirs(os.path.join(real_tree, b"sub"))
    shutil.copytree(repo.path, os.path.join(wrong_tree, b"work"))
    shutil.copytree(repo.path, os.path.join(real_tree, b"work"))
    # wrong_tree/work 的 HEAD 指向红例（proof 改 decl，在 proof/x 上判红），real_tree/work 的 HEAD 指向绿例（proof 改 Thm）。
    git(os.path.join(wrong_tree, b"work"), "update-ref", "--no-deref", "HEAD", heads["proof 改 decl 的路径"])
    git(os.path.join(real_tree, b"work"), "update-ref", "--no-deref", "HEAD", green)
    os.symlink(os.path.join(real_tree, b"sub"), os.path.join(wrong_tree, b"link"))
    repo.symlink_dotdot_work = os.path.join(wrong_tree, b"link", b"..", b"work")
    # 相对 gitfile：real_tree/submod/.git 写 gitdir: ../target.git（HEAD=绿例），wrong_tree/target.git（HEAD=红例）；
    # 经 wrong_tree/submod-link -> real_tree/submod 访问时必须绑定 real_tree/target.git。
    git(os.path.dirname(repo.path), "clone", "--bare", "-q", os.path.join(wrong_tree, b"work"),
        os.path.join(wrong_tree, b"target.git"))
    git(os.path.dirname(repo.path), "clone", "--bare", "-q", os.path.join(real_tree, b"work"),
        os.path.join(real_tree, b"target.git"))
    git(os.path.join(wrong_tree, b"target.git"), "update-ref", "--no-deref", "HEAD", heads["proof 改 decl 的路径"])
    git(os.path.join(real_tree, b"target.git"), "update-ref", "--no-deref", "HEAD", green)
    real_submod = os.path.join(real_tree, b"submod")
    os.makedirs(real_submod)
    with open(os.path.join(real_submod, b".git"), "wb") as f:
        f.write(b"gitdir: ../target.git\n")
    repo.symlink_rel_gitfile = os.path.join(wrong_tree, b"submod-link")
    os.symlink(real_submod, repo.symlink_rel_gitfile)
    # 无效 gitfile 目标：中间分量不存在或为普通文件，后接 .. 指向现存 target.git；必须按原路径校验为 GIT，不得折叠到 target.git。
    repo.bad_gitfile_missing_mid = os.path.join(real_tree, b"bad-gitfile-missing")
    os.makedirs(repo.bad_gitfile_missing_mid)
    with open(os.path.join(repo.bad_gitfile_missing_mid, b".git"), "wb") as f:
        f.write(b"gitdir: nonexistent/../../target.git\n")
    repo.bad_gitfile_file_mid = os.path.join(real_tree, b"bad-gitfile-file")
    os.makedirs(repo.bad_gitfile_file_mid)
    with open(os.path.join(repo.bad_gitfile_file_mid, b"notadir"), "wb") as f:
        f.write(b"x")
    with open(os.path.join(repo.bad_gitfile_file_mid, b".git"), "wb") as f:
        f.write(b"gitdir: notadir/../../target.git\n")
    repo.bare = os.path.join(os.path.dirname(repo.path), b"bare.git")
    git(os.path.dirname(repo.path), "clone", "--bare", "-q", repo.path, repo.bare)
    # 裸仓库 HEAD 为指向仅存在于 packed-refs 的分支的符号链接（悬空文件系统链接，但 Git 可正常解析）：必须合法放行。
    repo.bare_symlink_packed = os.path.join(os.path.dirname(repo.path), b"bare-symlink-packed.git")
    git(os.path.dirname(repo.path), "clone", "--bare", "-q", repo.path, repo.bare_symlink_packed)
    git(repo.bare_symlink_packed, "pack-refs", "--all")
    os.remove(os.path.join(repo.bare_symlink_packed, b"HEAD"))
    os.symlink(b"refs/heads/test-base", os.path.join(repo.bare_symlink_packed, b"HEAD"))
    # 引用存在但目标对象缺失、符号引用指向不存在目标或松散引用文件损坏：必须报 GIT 仓库故障，不得误报 BAD_REV。
    repo.dangling_repo = os.path.join(os.path.dirname(repo.path), b"dangling-repo")
    shutil.copytree(repo.path, repo.dangling_repo)
    os.makedirs(os.path.join(repo.dangling_repo, b".git/refs/heads"), exist_ok=True)
    with open(os.path.join(repo.dangling_repo, b".git/refs/heads/dangling-ref"), "wb") as f:
        f.write(b"1" * 40 + b"\n")
    with open(os.path.join(repo.dangling_repo, b".git/refs/heads/corrupt-ref"), "wb") as f:
        f.write(b"not-a-sha\n")
    with open(os.path.join(repo.dangling_repo, b".git/refs/heads/sym-corrupt"), "wb") as f:
        f.write(b"ref: refs/heads/corrupt-ref\n")
    with open(os.path.join(repo.dangling_repo, b".git/refs/heads/sym-missing"), "wb") as f:
        f.write(b"ref: refs/heads/deleted-branch\n")
    # HEAD -> refs/heads/sym-missing -> 已删除分支：须与直接传 refs/heads/sym-missing 一致报 GIT，而非误报未出生分支 BAD_REV。
    repo.head_sym_missing = os.path.join(os.path.dirname(repo.path), b"head-sym-missing")
    shutil.copytree(repo.dangling_repo, repo.head_sym_missing)
    with open(os.path.join(repo.head_sym_missing, b".git/HEAD"), "wb") as f:
        f.write(b"ref: refs/heads/sym-missing\n")
    # core.preferSymlinkRefs 布局：.git/HEAD 为文件系统符号链接指向 refs/heads/sym-missing。
    repo.head_symlink_sym_missing = os.path.join(os.path.dirname(repo.path), b"head-symlink-sym-missing")
    shutil.copytree(repo.dangling_repo, repo.head_symlink_sym_missing)
    os.remove(os.path.join(repo.head_symlink_sym_missing, b".git/HEAD"))
    os.symlink(b"refs/heads/sym-missing", os.path.join(repo.head_symlink_sym_missing, b".git/HEAD"))
    # Git 接受 ref: 后无空格或使用制表符的 HEAD 写法。
    repo.head_ref_nospace = os.path.join(os.path.dirname(repo.path), b"head-ref-nospace")
    shutil.copytree(repo.dangling_repo, repo.head_ref_nospace)
    with open(os.path.join(repo.head_ref_nospace, b".git/HEAD"), "wb") as f:
        f.write(b"ref:refs/heads/sym-missing\n")
    repo.head_ref_tab = os.path.join(os.path.dirname(repo.path), b"head-ref-tab")
    shutil.copytree(repo.dangling_repo, repo.head_ref_tab)
    with open(os.path.join(repo.head_ref_tab, b".git/HEAD"), "wb") as f:
        f.write(b"ref:\trefs/heads/sym-missing\n")
    # SHA-256 仓库：含受管文件以实测 32 字节树条目解析与 blob 核验；64 位完整 OID 放行，40 位前缀报 BAD_REV。
    repo.sha256_repo = os.path.join(os.path.dirname(repo.path), b"sha256-repo")
    os.makedirs(repo.sha256_repo)
    git(repo.sha256_repo, "init", "-q", "--object-format=sha256")

    def sha256_tree(blob_data):
        blob = git(repo.sha256_repo, "hash-object", "-w", "--stdin", data=blob_data).strip()
        thm = git(repo.sha256_repo, "mktree", data=b"100644 blob " + blob + b"\tB.lean\n").strip()
        chan = git(repo.sha256_repo, "mktree", data=b"040000 tree " + thm + b"\tThm\n").strip()
        fm = git(repo.sha256_repo, "mktree", data=b"040000 tree " + chan + b"\tChan\n").strip()
        return git(repo.sha256_repo, "mktree", data=b"040000 tree " + fm + b"\tformal_math\n").strip().decode()

    repo.sha256_base = git(repo.sha256_repo, "commit-tree", sha256_tree(MOD), "-m", "base").strip().decode()
    repo.sha256_head = git(repo.sha256_repo, "commit-tree", sha256_tree(X),
                           "-p", repo.sha256_base, "-m", "head").strip().decode()
    repo.dangling_detached = os.path.join(os.path.dirname(repo.path), b"dangling-detached")
    shutil.copytree(repo.path, repo.dangling_detached)
    with open(os.path.join(repo.dangling_detached, b".git/HEAD"), "wb") as f:
        f.write(b"1" * 40 + b"\n")
    repo.corrupt = os.path.join(os.path.dirname(repo.path), b"corrupt")
    shutil.copytree(repo.path, repo.corrupt)
    tree = git(repo.corrupt, "rev-parse", green + "^{tree}").strip().decode()
    os.remove(os.path.join(repo.corrupt, b".git/objects", tree[:2].encode(), tree[2:].encode()))
    # 输出被篡改的 git：cat-file --batch 的输出后面多出一个字节（真实 git 不会这样，用来锁住输出核对）。
    repo.wrapped = {}
    for flag in ("--batch", "--batch-check"):
        d = repo.wrapped[flag] = os.path.join(os.fsdecode(os.path.dirname(repo.path)), "wrapped-git" + flag)
        os.makedirs(d)
        with open(os.path.join(d, "git"), "w", encoding="utf-8") as f:
            f.write('#!/bin/sh\nfor a in "$@"; do case "$a" in %s|%s=*) %s "$@"; s=$?; printf x; exit $s;; esac; done\n'
                    'exec %s "$@"\n' % ((flag,) * 2 + (shlex.quote(shutil.which("git")),) * 2))
        os.chmod(os.path.join(d, "git"), 0o755)
    tmp = os.fsdecode(os.path.dirname(repo.path))
    cap = 4 * 1024**3
    if sys.platform == "linux":
        import resource
        cur_soft, cur_hard = resource.getrlimit(resource.RLIMIT_AS)
        exp_hard = cap if cur_hard == resource.RLIM_INFINITY else min(cap, cur_hard)
        exp_soft = exp_hard if cur_soft == resource.RLIM_INFINITY else min(exp_hard, cur_soft)
    else:
        exp_soft = exp_hard = cap
    offline = f"""\
if os.environ.get("GIT_ALLOW_PROTOCOL") != "" or "protocol.allow=never" not in argv:
    sys.exit("missing offline Git policy")
for setting in ("core.packedGitLimit=256m", "pack.windowMemory=128m", "core.deltaBaseCacheLimit=64m"):
    if not any(a == "-c" and b == setting for a, b in zip(argv, argv[1:])):
        sys.exit("missing Git memory config: " + setting)
if sys.platform == "linux":
    import resource
    if resource.getrlimit(resource.RLIMIT_AS) != ({exp_soft}, {exp_hard}):
        sys.exit("Git address space does not match inherited/capped limit")
args = argv[:]
while args and args[0] in ("-c", "-C", "--git-dir"):
    args = args[2:]
if args == ["--version"]:
    print("git version 2.30.0 (Fixture Git)")
    sys.exit(0)
if args[:1] == ["rev-parse"] and (len(args) != 6 or
        args[1:5] != ["--symbolic-full-name", "--verify", "--quiet", "--end-of-options"] or args[5].startswith("-") or
        any(token in args[5] for token in ("^", "~", ":", "@{{", ".."))):
    sys.exit("rev-parse arguments outside the Git 2.30.0 whitelist: %r" % args)
"""
    repo.offline = git_fixture(tmp, "offline-git", offline)
    if sys.platform == "linux":
        low_soft = 512 * 1024**2
        soft_cap = low_soft if cur_soft == resource.RLIM_INFINITY else min(cur_soft, low_soft)
        soft_exp_hard = cap if cur_hard == resource.RLIM_INFINITY else min(cap, cur_hard)
        soft_exp_soft = min(soft_exp_hard, soft_cap)
        repo.soft_as = git_fixture(tmp, "soft-as-git", f"""\
import resource
if resource.getrlimit(resource.RLIMIT_AS) != ({soft_exp_soft}, {soft_exp_hard}):
    sys.exit("Git did not preserve the caller's lower address-space soft limit")
""")
    repo.large_commit = {}
    for label, rev in (("base", base), ("head", green)):
        repo.large_commit[label] = git_fixture(tmp, "large-commit-" + label, f"""\
args = argv[:]
while args and args[0] in ("-c", "-C", "--git-dir"):
    args = args[2:]
if args[:1] == ["merge-base"] or args[:2] in (["cat-file", "commit"], ["cat-file", "--batch"]):
    sys.exit("oversized commit reached history or body read")
if args[:1] == ["cat-file"] and args[1].startswith("--batch-check"):
    oid = {rev.encode()!r}
    p = subprocess.Popen([git, *argv], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    while True:
        line = sys.stdin.buffer.readline()
        if not line:
            break
        p.stdin.write(line)
        p.stdin.flush()
        out = p.stdout.readline()
        sys.stdout.buffer.write(oid + b" commit 1048577\\n" if out.startswith(oid + b" ") else out)
        sys.stdout.buffer.flush()
    p.stdin.close()
    rest = p.stdout.read()
    if rest:
        sys.stdout.buffer.write(rest)
        sys.stdout.buffer.flush()
    sys.exit(p.wait())
""")
    repo.old_git = git_fixture(tmp, "old-git", """\
if argv[-1:] == ["--version"] and "-C" not in argv and "--git-dir" not in argv:
    print("git version 2.29.9")
    sys.exit(0)
sys.exit("old Git must not read repository objects")
""")
    repo.git_238 = git_fixture(tmp, "git-238", """\
args = argv[:]
while args and args[0] in ("-c", "-C", "--git-dir"):
    args = args[2:]
if args == ["--version"]:
    print("git version 2.38.5 (Fixture Git)")
    sys.exit(0)
if args[:1] == ["symbolic-ref"] and "--no-recurse" in args:
    sys.stderr.write("error: unknown option `no-recurse'\\n")
    sys.exit(129)
""")
    repo.warn_show_ref = git_fixture(tmp, "warn-show-ref", """\
args = argv[:]
while args and args[0] in ("-c", "-C", "--git-dir"):
    args = args[2:]
if args[:1] in (["show-ref"], ["hash-object"], ["cat-file"], ["symbolic-ref"]):
    sys.stderr.write("warning: core.fsyncObjectFiles is deprecated; use core.fsync instead\\n")
    sys.stderr.flush()
""")
    repo.warn_config_repo = os.path.join(os.path.dirname(repo.path), b"warn-config-repo")
    shutil.copytree(repo.path, repo.warn_config_repo)
    git(repo.warn_config_repo, "config", "core.fsyncObjectFiles", "true")
    wrong = heads["目录条目指向内容恰似树的 blob"]
    blob = git(repo.path, "rev-parse", wrong + ":" + FM + "Chan/Thm/Sub").strip()
    repo.blob_metadata = git_fixture(tmp, "blob-metadata-git", f"""\
if "--batch" in argv or any(a.startswith("--batch-check") for a in argv):
    oid = {blob!r}
    is_body = "--batch" in argv
    p = subprocess.Popen([git, *argv], stdin=subprocess.PIPE, stdout=None if is_body else subprocess.PIPE)
    while True:
        line = sys.stdin.buffer.readline()
        if not line:
            break
        if is_body and line.strip() == oid:
            p.kill()
            p.wait()
            sys.exit("blob body must not be requested")
        p.stdin.write(line)
        p.stdin.flush()
        if not is_body:
            out = p.stdout.readline()
            sys.stdout.buffer.write(oid + b" blob 16777217\\n" if out.startswith(oid + b" ") else out)
            sys.stdout.buffer.flush()
    p.stdin.close()
    if not is_body:
        rest = p.stdout.read()
        if rest:
            sys.stdout.buffer.write(rest)
            sys.stdout.buffer.flush()
    sys.exit(p.wait())
""")
    root = git(repo.path, "rev-parse", green + "^{tree}").strip()
    repo.root_size = int(git(repo.path, "cat-file", "-s", root))
    sibling = heads["proof 改 decl 的路径"]
    repo.merge = git(repo.path, "commit-tree", root, "-p", sibling, "-p", green, "-m", "merge").strip().decode()
    repo.huge_mid = git(repo.path, "commit-tree", root, "-p", base, "-F", "-", data=b"x" * (1024 * 1024)).strip().decode()
    repo.huge_head = git(repo.path, "commit-tree", root, "-p", repo.huge_mid, "-m", "head").strip().decode()
    repo.bad_ancestor = {}
    repo.bad_commit_heads = {}
    ident = b"author t <t@t> 0 +0000\ncommitter t <t@t> 0 +0000\n"
    base_b = base.encode()
    for label, body, direct_key in (
            ("tree OID 太短", b"tree bad\nparent " + base_b + b"\n" + ident + b"\nfixture\n", None),
            ("tree OID 不是十六进制", b"tree " + b"g" * len(root) + b"\nparent " + base_b + b"\n" + ident + b"\nfixture\n", None),
            ("命中基线后仍有畸形 parent", b"tree " + root + b"\nparent " + base_b + b"\nparent bad\n" + ident + b"\nfixture\n", "bad_parent_self"),
            ("命中基线后紧跟缺少对象名的 parent 头", b"tree " + root + b"\nparent " + base_b + b"\nparent\n" + ident + b"\nfixture\n", "bare_parent"),
            ("命中基线后紧跟 CRLF 空值 parent 头", b"tree " + root + b"\nparent " + base_b + b"\nparent\r\n" + ident + b"\nfixture\n", "crlf_parent"),
            ("author 头后再次出现 parent 头", b"tree " + root + b"\nparent " + base_b + b"\n" + ident + b"parent " + base_b + b"\n\nfixture\n", "parent_after_ident"),
            ("缺少 author 头", b"tree " + root + b"\nparent " + base_b + b"\ncommitter t <t@t> 0 +0000\n\nfixture\n", "no_author"),
            ("缺少 committer 头", b"tree " + root + b"\nparent " + base_b + b"\nauthor t <t@t> 0 +0000\n\nfixture\n", "no_committer"),
            ("重复 author 头", b"tree " + root + b"\nparent " + base_b + b"\nauthor t <t@t> 0 +0000\n" + ident + b"\nfixture\n", "dup_author"),
            ("身份行缺少邮箱", b"tree " + root + b"\nparent " + base_b + b"\nauthor t t@t 0 +0000\ncommitter t <t@t> 0 +0000\n\nfixture\n", "bad_ident"),
            ("身份行时间戳超界", b"tree " + root + b"\nparent " + base_b + b"\nauthor t <t@t> " + b"9" * 5000 + b" +0000\ncommitter t <t@t> 0 +0000\n\nfixture\n", "huge_ts_ident"),
            ("身份行显式正号时间戳超界", b"tree " + root + b"\nparent " + base_b + b"\nauthor t <t@t> +9223372036854775808 +0000\ncommitter t <t@t> 0 +0000\n\nfixture\n", "plus_overflow_ident"),
            ("身份行零填充时间戳", b"tree " + root + b"\nparent " + base_b + b"\nauthor t <t@t> 01 +0000\ncommitter t <t@t> 0 +0000\n\nfixture\n", "zero_pad_ident"),
            ("身份行非零负号回绕时间戳", b"tree " + root + b"\nparent " + base_b + b"\nauthor t <t@t> -18446744073709551615 +0000\ncommitter t <t@t> 0 +0000\n\nfixture\n", "neg_wrap_ident"),
            ("普通附加头字段值含 NUL", b"tree " + root + b"\nparent " + base_b + b"\n" + ident + b"extra a\x00b\n\nfixture\n", "nul_extra"),
            ("gpgsig 续行含 NUL", b"tree " + root + b"\nparent " + base_b + b"\n" + ident + b"gpgsig sig\n a\x00b\n\nfixture\n", "nul_cont"),
            ("committer 后紧跟无头续行", b"tree " + root + b"\nparent " + base_b + b"\n" + ident + b" cont\n\nfixture\n", "bad_cont"),
            ("提交头缺少结尾换行符", b"tree " + root + b"\nparent " + base_b + b"\nauthor t <t@t> 0 +0000\ncommitter t <t@t> 0 +0000", "unterm_hdr"),
            ("附加头缺少空格分隔", b"tree " + root + b"\nparent " + base_b + b"\n" + ident + b"malformed\r\n\nfixture\n", "bad_extra"),
            ("扩展头字段名含非法控制字符", b"tree " + root + b"\nparent " + base_b + b"\n" + ident + b"bad\tkey val\n\nfixture\n", "bad_extra_key"),
            ("扩展头仅有尾随空格且无续行", b"tree " + root + b"\nparent " + base_b + b"\n" + ident + b"encoding \n\nfixture\n", "empty_extra"),
            ("扩展头值仅为垂直制表符且无续行", b"tree " + root + b"\nparent " + base_b + b"\n" + ident + b"encoding \x0b\n\nfixture\n", "vt_extra"),
            ("扩展头首行与续行均为空白", b"tree " + root + b"\nparent " + base_b + b"\n" + ident + b"gpgsig \n \n\nfixture\n", "empty_cont_extra"),
            ("扩展头续行仅为换页符", b"tree " + root + b"\nparent " + base_b + b"\n" + ident + b"gpgsig \n \x0c\n\nfixture\n", "ff_cont_extra")):
        mid = git(repo.path, "hash-object", "-t", "commit", "-w", "--literally", "--stdin", data=body).strip().decode()
        if direct_key == "bad_parent_self":
            repo.bad_parent_self = mid
            child_body = b"tree " + root + b"\nparent " + mid.encode() + b"\n" + ident + b"\nchild\n"
            repo.bad_parent_child = git(repo.path, "hash-object", "-t", "commit", "-w", "--literally",
                                        "--stdin", data=child_body).strip().decode()
        elif direct_key is not None:
            repo.bad_commit_heads[label] = mid
        # commit-tree 会解读父对象；只替换合法头中的父提交，保证畸形对象只出现在中间。
        good_body = git(repo.path, "cat-file", "commit", green)
        bad_head = good_body.replace(b"\nparent " + base_b + b"\n", b"\nparent " + mid.encode() + b"\n", 1)
        assert bad_head != good_body
        repo.bad_ancestor[label] = git(repo.path, "hash-object", "-t", "commit", "-w", "--literally",
                                       "--stdin", data=bad_head).strip().decode()
    msg_parent_body = (b"tree " + root + b"\nparent " + base_b + b"\n" + ident +
                       b"gpgsig -----BEGIN PGP SIGNATURE-----\n iQIzBAABCAAd\n -----END PGP SIGNATURE-----\n\nparent bad\nbody\x00tail\n")
    repo.msg_parent_head = git(repo.path, "hash-object", "-t", "commit", "-w", "--literally",
                               "--stdin", data=msg_parent_body).strip().decode()
    ext_header_body = (b"tree " + root + b"\nparent " + base_b + b"\n" + ident +
                       b"HG:extra branch=default\ngpgsig \n -----BEGIN PGP SIGNATURE-----\n iQIzBAABCAAd\n -----END PGP SIGNATURE-----\n\next-header\n")
    repo.ext_header_head = git(repo.path, "hash-object", "-t", "commit", "-w", "--literally",
                               "--stdin", data=ext_header_body).strip().decode()
    plus_ts_body = (b"tree " + root + b"\nparent " + base_b +
                    b"\nauthor t <t@t> +1796098446 +0000\ncommitter t <t@t> +1796098446 +0000\n\nplus-ts\n")
    repo.plus_ts_head = git(repo.path, "hash-object", "-t", "commit", "-w", "--literally",
                            "--stdin", data=plus_ts_body).strip().decode()
    plus_ts_child_body = b"tree " + root + b"\nparent " + repo.plus_ts_head.encode() + b"\n" + ident + b"\nplus-ts-child\n"
    repo.plus_ts_child = git(repo.path, "hash-object", "-t", "commit", "-w", "--literally",
                             "--stdin", data=plus_ts_child_body).strip().decode()
    git(repo.path, "update-ref", "refs/heads/Release", green)
    git(repo.path, "symbolic-ref", "refs/heads/AliasCase", "refs/heads/release")
    ext_sym = os.path.join(os.path.dirname(repo.path), b"ext-symref-target")
    with open(ext_sym, "wb") as f:
        f.write(b"ref: refs/heads/release\n")
    os.symlink(ext_sym, os.path.join(repo.path, b".git/refs/heads/ExtSym"))
    os.makedirs(os.path.join(repo.path, b".git/refs/tags/refs/heads"), exist_ok=True)
    with open(os.path.join(repo.path, b".git/refs/tags/HEAD"), "wb") as f:
        f.write(b"ref: refs/heads/release\n")
    os.symlink(b"HEAD", os.path.join(repo.path, b".git/refs/tags/SymLocalHead"))
    with open(os.path.join(repo.path, b".git/refs/tags/refs/heads/local"), "wb") as f:
        f.write(b"ref: refs/heads/release\n")
    os.symlink(b"./refs/heads/local", os.path.join(repo.path, b".git/refs/tags/SymDotRefs"))
    with open(os.path.join(repo.path, b".git/refs/tags/refs/heads/release"), "wb") as f:
        f.write(green.encode() + b"\n")
    os.symlink(b"refs/heads/release", os.path.join(repo.path, b".git/refs/tags/SymExactRefs"))
    with open(os.path.join(repo.path, b".git/refs/tags/refs/heads/valid.lock"), "wb") as f:
        f.write(green.encode() + b"\n")
    os.symlink(b"refs/heads/valid.lock", os.path.join(repo.path, b".git/refs/tags/SymLockOid"))
    with open(os.path.join(repo.path, b".git/refs/tags/refs/heads/valid"), "wb") as f:
        f.write(green.encode() + b"\n")
    os.symlink(b"refs/heads//valid", os.path.join(repo.path, b".git/refs/tags/SymSlash"))
    with open(os.path.join(repo.path, b".git/refs/tags/refs/heads/bad.lock"), "wb") as f:
        f.write(green.encode() + b" garbage\n")
    os.symlink(b"refs/heads/bad.lock", os.path.join(repo.path, b".git/refs/tags/SymLockBad"))
    with open(os.path.join(repo.path, b".git/refs/tags/refs/heads/case.lock"), "wb") as f:
        f.write(b"ref: refs/heads/release\n")
    os.symlink(b"refs/heads/case.lock", os.path.join(repo.path, b".git/refs/tags/SymLockCase"))
    os.symlink(b"refs/heads/Release", os.path.join(repo.path, b".git/refs/tags/SymValidRefs"))
    os.symlink(b"../heads/Release", os.path.join(repo.path, b".git/refs/tags/SymRelOid"))
    os.symlink(b"../heads", os.path.join(repo.path, b".git/refs/tags/sym-dir"))
    os.symlink(b"/nonexistent/fm-dangling-ref-target", os.path.join(repo.path, b".git/refs/tags/dangling-symlink"))
    os.makedirs(os.path.join(repo.path, b".git/refs/tags/empty-ns-dir"), exist_ok=True)
    repo.packed_under_sym_dir = os.path.join(os.path.dirname(repo.path), b"packed-under-sym-dir")
    shutil.copytree(repo.path, repo.packed_under_sym_dir, symlinks=True)
    git(repo.packed_under_sym_dir, "update-ref", "refs/tags/sym-dir-packed/packed-only", green)
    git(repo.packed_under_sym_dir, "pack-refs", "--all")
    shutil.rmtree(os.path.join(repo.packed_under_sym_dir, b".git/refs/tags/sym-dir-packed"), ignore_errors=True)
    os.symlink(b"../heads", os.path.join(repo.packed_under_sym_dir, b".git/refs/tags/sym-dir-packed"))
    repo.head_nonstd_symlink = os.path.join(os.path.dirname(repo.path), b"head-nonstd-symlink")
    shutil.copytree(repo.path, repo.head_nonstd_symlink, symlinks=True)
    with open(os.path.join(repo.head_nonstd_symlink, b".git/head-oid"), "wb") as f:
        f.write(green.encode() + b"\n")
    os.remove(os.path.join(repo.head_nonstd_symlink, b".git/HEAD"))
    os.symlink(b"head-oid", os.path.join(repo.head_nonstd_symlink, b".git/HEAD"))
    repo.fifo_head_repo = os.path.join(os.path.dirname(repo.path), b"fifo-head-repo")
    shutil.copytree(repo.path, repo.fifo_head_repo, symlinks=True)
    os.remove(os.path.join(repo.fifo_head_repo, b".git/HEAD"))
    os.mkfifo(os.path.join(repo.fifo_head_repo, b".git/HEAD"))
    repo.fifo_packed_repo = os.path.join(os.path.dirname(repo.path), b"fifo-packed-repo")
    shutil.copytree(repo.path, repo.fifo_packed_repo, symlinks=True)
    packed_p = os.path.join(repo.fifo_packed_repo, b".git/packed-refs")
    if os.path.lexists(packed_p):
        os.remove(packed_p)
    os.mkfifo(packed_p)
    repo.fifo_ref_repo = os.path.join(os.path.dirname(repo.path), b"fifo-ref-repo")
    shutil.copytree(repo.path, repo.fifo_ref_repo, symlinks=True)
    os.mkfifo(os.path.join(repo.fifo_ref_repo, b".git/refs/tags/fifo-ref"))
    repo.head_to_fifo_repo = os.path.join(os.path.dirname(repo.path), b"head-to-fifo-repo")
    shutil.copytree(repo.path, repo.head_to_fifo_repo, symlinks=True)
    os.mkfifo(os.path.join(repo.head_to_fifo_repo, b".git/refs/tags/fifo-ref"))
    with open(os.path.join(repo.head_to_fifo_repo, b".git/HEAD"), "wb") as f:
        f.write(b"ref: refs/tags/fifo-ref\n")
    repo.fifo_commondir_wt = os.path.join(os.path.dirname(repo.path), b"fifo-commondir-wt")
    git(repo.path, "worktree", "add", "--detach", repo.fifo_commondir_wt, base)
    fifo_cd_gd = open(os.path.join(repo.fifo_commondir_wt, b".git"), "rb").read()[8:].rstrip(b"\r\n")
    os.remove(os.path.join(fifo_cd_gd, b"commondir"))
    os.mkfifo(os.path.join(fifo_cd_gd, b"commondir"))
    with open(os.path.join(repo.path, b".git/refs/heads/HugeRef"), "wb") as f:
        f.write(b"ref: " + b"a" * 70000 + b"\n")
    git(repo.path, "update-ref", "refs/worktree/Topic", green)
    git(repo.linked_wt, "update-ref", "refs/worktree/topic", green)
    # precheck.py 按 OID 排序取批；让 bad_tail 的 OID 严格大于 green，保证命中基线的提交先被检查。
    bad_tail = ""
    for nonce in range(256):
        bad_tail_body = f"tree bad\n\nfixture-{nonce}\n".encode()
        cand = git(repo.path, "hash-object", "-t", "commit", "-w", "--literally", "--stdin",
                   data=bad_tail_body).strip().decode()
        if cand > green:
            bad_tail = cand
            break
    assert bad_tail > green, "需要命中基线的父提交在批次 OID 顺序中排在畸形提交之前"
    batch_merge = (b"tree " + root + b"\nparent " + green.encode() + b"\nparent " + bad_tail.encode() +
                   b"\nauthor t <t@t> 0 +0000\ncommitter t <t@t> 0 +0000\n\nbatch\n")
    repo.bad_ancestor["同批命中基线后仍有畸形提交"] = git(
        repo.path, "hash-object", "-t", "commit", "-w", "--literally", "--stdin", data=batch_merge).strip().decode()
    repo.merge_bytes = int(git(repo.path, "cat-file", "-s", repo.merge)) + max(
        int(git(repo.path, "cat-file", "-s", parent)) for parent in (sibling, green))

    def forbid_bodies(name, forbidden):
        return git_fixture(tmp, name, f"""\
if "--batch" in argv:
    p = subprocess.Popen([git, *argv], stdin=subprocess.PIPE)
    while True:
        line = sys.stdin.buffer.readline()
        if not line:
            break
        if line.strip() in {set(o.encode() for o in forbidden)!r}:
            p.kill()
            p.wait()
            sys.exit("ancestor body was requested after the limit")
        p.stdin.write(line)
        p.stdin.flush()
    p.stdin.close()
    sys.exit(p.wait())
if "merge-base" in argv:
    sys.exit("unbounded ancestry walk")
""")

    repo.huge_mid_guard = forbid_bodies("huge-intermediate", [repo.huge_mid])
    repo.merge_guard = forbid_bodies("merge-budget", [sibling, green])
    # 高扇出合并提交（4 个父提交）：发现数在入队前即受 MAX_ANCESTOR_COMMITS 约束，不读任何父提交正文。
    fan_parents = [git(repo.path, "commit-tree", root, "-p", base, "-m", f"fan-{i}").strip().decode() for i in range(4)]
    fan_args = ["commit-tree", root]
    for fp in fan_parents:
        fan_args += ["-p", fp]
    repo.fanout_head = git(repo.path, *fan_args, "-m", "fanout").strip().decode()
    repo.fanout_guard = forbid_bodies("fanout-budget", fan_parents)
    # 提交头中的 tree / parent OID 为大写十六进制时，root_tree 与 is_ancestor 均接受并统一按小写比对。
    upper_body = (b"tree " + root.upper() + b"\nparent " + base.encode().upper() +
                  b"\nauthor t <t@t> 0 +0000\ncommitter t <t@t> 0 +0000\n\nupper-oid\n")
    repo.upper_head = git(repo.path, "hash-object", "-t", "commit", "-w", "--literally",
                          "--stdin", data=upper_body).strip().decode()
    # 候选提交中路径已超长（全长 > 1024 或单段 > 255）的目录在入队前剪枝，不读其子树正文。
    long_dir_path = F + b"verification/" + b"/".join([b"a" * 250] * 4)
    repo.pruned_head = repo.commit(apply(BASE, {long_dir_path + b"/Inner/x.lean": X}), base)
    pruned_tree = git(repo.path, "rev-parse", repo.pruned_head + ":" + long_dir_path.decode()).strip().decode()
    long_seg_dir = F + b"verification/" + b"s" * 256
    repo.pruned_seg_head = repo.commit(apply(BASE, {long_seg_dir + b"/Inner/x.lean": X}), base)
    pruned_seg_tree = git(repo.path, "rev-parse", repo.pruned_seg_head + ":" + long_seg_dir.decode()).strip().decode()
    repo.pruned_guard = forbid_bodies("pruned-long-dir", [pruned_tree, pruned_seg_tree])
    # 剪枝超长目录与同级缺对象子树并存：即使后续遇缺失对象退 2，剪枝时已确定的 PATH_GRAMMAR 红项仍须先输出。
    repo.pruned_and_missing = repo.commit(
        apply(BASE, {long_seg_dir + b"/Inner/x.lean": X, F + b"verification/zzz/missing": (b"40000", MISSING)}), base)
    # 非规范模式超长目录：剪枝不展开子树，且同时报出 MODE 与 PATH_GRAMMAR。
    repo.pruned_bad_mode = repo.commit(
        apply(BASE, as_raw(F + b"verification", {b"s" * 256: (b"040000", {b"Inner": {b"x.lean": X}})})), base)
    repo.no_for_each_ref = git_fixture(tmp, "no-for-each-ref", """\
if "for-each-ref" in argv or "rev-parse" in argv:
    sys.exit("for-each-ref and rev-parse must not be used for exact single-ref lookup")
""")
    chain_cur = base
    for step in range(6):
        chain_cur = git(repo.path, "commit-tree", root, "-p", chain_cur, "-m", f"chain-{step}").strip().decode()
    repo.chain_head = chain_cur
    repo.chain_count = os.path.join(tmp, "chain-cat-file.log")
    repo.chain_guard = git_fixture(tmp, "chain-cat-file", f"""\
if "cat-file" in argv and ("--batch" in argv or any(a.startswith("--batch-check") for a in argv)):
    with open({repo.chain_count!r}, "a", encoding="utf-8") as log:
        log.write("body\\n" if "--batch" in argv else "meta\\n")
""")
    for name, allowed in (("no-tree-body", [base.encode(), green.encode()]),
                          ("root-only", [base.encode(), green.encode(), root])):
        repo.wrapped[name] = git_fixture(tmp, name, f"""\
if any(a.endswith("^{{tree}}") for a in argv):
    sys.exit("root tree must not be peeled before the metadata check")
if "--batch" in argv:
    p = subprocess.Popen([git, *argv], stdin=subprocess.PIPE)
    while True:
        line = sys.stdin.buffer.readline()
        if not line:
            break
        if line.strip() not in {set(allowed)!r}:
            p.kill()
            p.wait()
            sys.exit("tree body must not be requested after the limit")
        p.stdin.write(line)
        p.stdin.flush()
    p.stdin.close()
    sys.exit(p.wait())
""")
    return repo, base, heads, parents


def special(script, repo, base, heads):
    """参数、祖先、输出环境类用例：(名字, 通过与否, 实际)。"""
    green, red = heads["proof 改 Thm"], heads["decl 改 proof 的路径"]
    r = repo.path
    results = []

    def expect(name, got, rc, want, extra=True, *, allow_empty_red=False, allow_rcs=(), allow_unescaped_red_obj=None):
        ok = got[0] == rc and codes(got[0], got[1], got[2], allow_empty_red=allow_empty_red,
                                    err_proto=getattr(got, "err_proto", None)) == _expect_codes(rc, want) and extra
        _record_cli_result(results, name, ok, got, allow_empty_red=allow_empty_red,
                           allow_rcs=allow_rcs, allow_unescaped_red_obj=allow_unescaped_red_obj)

    def expect_green(name, got, sha, role="proof"):
        expect(name, got, 0, set(), got[1] == b"PRECHECK GREEN OK %s role=%s\n" % (sha.encode(), role.encode()))

    sibling = heads["proof 改 decl 的路径"]
    expect("规则 1：基线不是祖先", run(script, [r, green, sibling, "proof/x"]), 2, {"NOT_ANCESTOR"})
    expect("规则 1：基线是后代", run(script, [r, green, base, "proof/x"]), 2, {"NOT_ANCESTOR"})
    expect_green("规则 1：基线等于被审", run(script, [r, base, base, "proof/x"]), base)
    for name, head in repo.bad_ancestor.items():
        got = run(script, [r, base, head, "proof/x"])
        expect("R19 祖先头：" + name, got, 2, {"GIT"}, not got[1])
    expect("无参数", run(script, []), 2, {"USAGE"})
    expect("多余参数", run(script, [r, base, green, "proof/x", "y"]), 2, {"USAGE"})
    expect("选项缩写", run(script, ["--trusted", r, base, green, "infra/x"]), 2, {"USAGE"})
    expect("选项带值", run(script, ["--trusted-change-approved=1", r, base, green, "infra/x"]), 2, {"USAGE"})
    expect("选项重复", run(script, ["--trusted-change-approved"] * 2 + [r, base, green]), 2, {"USAGE"})
    expect("选项放在后面", run(script, [r, base, green, "infra/x", "--trusted-change-approved"]), 2, {"USAGE"})
    expect("--rev 类参数", run(script, [r, "--output=x", green, "proof/x"]), 2, {"USAGE"})
    expect("空仓库参数", run(script, ["", base, green, "proof/x"]), 2, {"USAGE"})
    expect("基线解析不出", run(script, [r, "nope", green, "proof/x"]), 2, {"BAD_REV"})
    expect("基线是树对象", run(script, [r, base + "^{tree}", green, "proof/x"]), 2, {"BAD_REV"})
    expect("被审带范围语法", run(script, [r, base, base + ".." + green, "proof/x"]), 2, {"BAD_REV"})
    expect("被审提交的根树对象缺失", run(script, [repo.corrupt, base, green, "proof/x"]), 2, {"GIT"})
    for flag, label in (("--batch", "R2-M4"), ("--batch-check", "R3-M8")):
        wrapped_env = {**RUN_ENV, "PATH": repo.wrapped[flag] + os.pathsep + RUN_ENV["PATH"]}
        expect("%s cat-file %s 输出尾随多余字节" % (label, flag), run(script, [r, base, green, "proof/x"], env=wrapped_env),
               2, {"GIT"})
    argv = [r, base, green, "proof/x"]
    expect_green("Git 2.30.0、离线策略与宿主 Git 内存限额", run(script, argv, env=repo.offline), green)
    if sys.platform == "linux":
        low_as = """\
import resource, runpy, sys
kind = resource.RLIMIT_AS
soft, hard = resource.getrlimit(kind)
low = 512 * 1024**2
target = low if soft == resource.RLIM_INFINITY else min(soft, low)
if hard != resource.RLIM_INFINITY:
    target = min(target, hard)
resource.setrlimit(kind, (target, hard))
sys.argv.pop(0)
runpy.run_path(sys.argv[0], run_name="__main__")
"""
        expect_green("R9 预检 Git 继承 512 MiB 地址空间软限额",
                     run(script, argv, env=repo.soft_as, py=("-c", low_as)), green)
    for label, oid in (("base", base), ("head", green)):
        got = run(script, argv, env=repo.large_commit[label])
        expect(f"R8 {label} 超限：不遍历历史、不读正文", got, 2, {"COMMIT_LIMIT"}, oid.encode() in got[2])
    expect_green("R18 多跳祖先", run(script, [r, base, repo.merge, "proof/x"]), repo.merge)
    expect_green("R18 合并提交的第二个 parent 是基线", run(script, [r, green, repo.merge, "proof/x"]), repo.merge)
    got = run(script, [r, base, repo.huge_head, "proof/x"], env=repo.huge_mid_guard)
    expect("R18 超大中间提交只读元数据", got, 2, {"COMMIT_LIMIT"}, repo.huge_mid.encode() in got[2])
    for limit, value, label in (("MAX_ANCESTOR_COMMITS", 2, "累计提交数"),
                                ("MAX_ANCESTOR_BYTES", repo.merge_bytes, "累计提交字节")):
        harness = ("import runpy, sys; main = runpy.run_path(sys.argv[1])['main']; "
                   "main.__globals__[%r] = %r; raise SystemExit(main(sys.argv[1:]))" % (limit, value))
        got = run(script, [r, base, repo.merge, "proof/x"], env=repo.merge_guard, py=("-c", harness))
        expect(f"R18 {label}超限，整批父提交不读正文", got, 2, {"COMMIT_LIMIT"}, label.encode() in got[2])
    root_guard = """\
import os, runpy, sys
m = runpy.run_path(sys.argv[1])
try:
    m["root_tree"](m["resolve_git_dir"](os.fsencode(sys.argv[2])), os.fsencode(sys.argv[3]))
except m["Fault"] as f:
    m["emit"](2, b"FAULT", *f.args)
    raise SystemExit(2)
m["emit"](1, b"GREEN", "OK", os.fsencode(sys.argv[3]), "role=-")
raise SystemExit(0)
"""
    expect("R8 单独读取根树前仍拒绝超大提交", run(script, [r, green], env=repo.large_commit["head"],
           py=("-c", root_guard)), 2, {"COMMIT_LIMIT"})
    if sys.platform == "linux":
        for name, executable in (("missing", b"/no-such-fm-prlimit"), ("failed", b"/usr/bin/false")):
            # 专门检查祖先正文读取的 prlimit 启动失败不会被解释为一次有效的祖先检查。
            fail_launch = """\
import runpy, sys
main = runpy.run_path(sys.argv[1])["main"]
g = main.__globals__
real_run = g["subprocess"].run
real_popen = g["subprocess"].Popen
real_spawn = g["spawn_process"]
def rewrite(argv):
    if b"--batch" in argv:
        assert argv[0] == b"/usr/bin/prlimit" and argv[1].startswith(b"--as=") and argv[2] == b"--"
        return [%r, *argv[1:]]
    return argv
g["subprocess"].run = lambda argv, **kw: real_run(rewrite(argv), **kw)
g["subprocess"].Popen = lambda argv, **kw: real_popen(rewrite(argv), **kw)
g["spawn_process"] = lambda argv, **kw: real_spawn(rewrite(argv), **kw)
raise SystemExit(main(sys.argv[1:]))
""" % executable
            expect(f"R8 Git 限额 {name}：中止，不降级", run(script, argv, py=("-c", fail_launch)), 2, {"GIT"})
    if os.path.exists(repo.chain_count):
        os.unlink(repo.chain_count)
    got = run(script, [r, sibling, repo.chain_head, "proof/x"], env=repo.chain_guard)
    chain_lines = open(repo.chain_count, encoding="utf-8").read().splitlines() if os.path.exists(repo.chain_count) else []
    # 7 跳非祖先回溯：仓库探测 1 次 + 两端点复用 1 次 meta + 1 次 body，is_ancestor 复用 1 次 meta + 1 次 body（总共 5 次，非 15 次）。
    expect("R33 线性祖先链复用常驻 cat-file 进程", got, 2, {"NOT_ANCESTOR"},
           chain_lines.count("meta") == 3 and chain_lines.count("body") == 2)
    # 即使子进程把 stdout 管道写满并已读走对应条数，剩余未读的 stdin 仍远超单管容量，先写完再读必死锁。
    small_pipe = """\
try:
    import os, runpy, sys
    m = runpy.run_path(sys.argv[1])
    m["main"].__globals__["GIT_TIMEOUT_SEC"] = 1.5
    cap = 65536
    if sys.platform == "linux":
        import fcntl
        r_fd, w_fd = os.pipe()
        try:
            try:
                fcntl.fcntl(w_fd, 1031, 4096)
            except OSError:
                pass
            cap = fcntl.fcntl(w_fd, 1032)
        finally:
            os.close(r_fd)
            os.close(w_fd)
    stub = (
        "import sys\\n"
        "while True:\\n"
        "    line = sys.stdin.buffer.readline()\\n"
        "    if not line:\\n"
        "        break\\n"
        "    sys.stdout.buffer.write(line.strip() + b' blob 1\\\\n')\\n"
        "    sys.stdout.buffer.flush()\\n"
    )
    real_spawn = m["spawn_process"]
    spawned_fd = [None]
    wrote_in = [0]
    real_os_write = m["os"].write
    def track_write(fd, buf):
        n = real_os_write(fd, buf)
        if fd == spawned_fd[0]:
            wrote_in[0] += n
        return n
    def backpressure_spawn(argv, **kw):
        p = real_spawn([os.fsencode(sys.executable), b"-I", b"-c", stub.encode("ascii")], **kw)
        if sys.platform == "linux":
            for s in (p.stdin, p.stdout):
                if s is not None:
                    try:
                        fcntl.fcntl(s.fileno(), 1031, cap)
                    except OSError:
                        pass
        spawned_fd[0] = p.stdin.fileno()
        return p
    m["main"].__globals__["spawn_process"] = backpressure_spawn
    m["os"].write = track_write
    count = (cap // 40) * 3 + 64
    oids = [f"{i:040x}".encode() for i in range(count)]
    assert len(oids) * 41 > cap * 3 and len(oids) * 48 > cap * 3
    backpressure_msg = "cat-file " + "".join(map(chr, (36755, 20837, 20889, 20837, 36229, 26102)))
    try:
        res = m["objects"](os.fsencode(sys.argv[2]), oids)
    except m["Fault"] as exc:
        if spawned_fd[0] is not None and wrote_in[0] > 0 and exc.args == ("GIT", b"cat-file", backpressure_msg):
            raise AssertionError(f"objects deadlocked on backpressure pipe: {exc.args}")
        raise
    finally:
        m["os"].write = real_os_write
    assert len(res) == len(oids)
    sys.stdout.write("SELFTEST_PASS\\n")
except AssertionError as exc:
    sys.stderr.write(f"SELFTEST_FAIL: {exc}\\n")
    raise SystemExit(10)
except BaseException as exc:
    sys.stderr.write(f"SELFTEST_FAULT: {type(exc).__name__}: {exc}\\n")
    raise SystemExit(125)
"""
    got_pipe = run(script, [r], py=("-c", small_pipe), timeout=5)
    _record_assert_script_result(results, "R34 小容量管道下批量 cat-file 交替读写不死锁", got_pipe)
    got = run(script, argv, env=repo.old_git)
    expect("R5 Git 2.29.9 被拒且不读取对象", got, 2, {"GIT_VERSION"}, b"old Git" not in got[2])
    expect_green("R8 直接引用可用", run(script, [r, "refs/heads/test-base", "HEAD", "proof/x"], env=repo.offline), green)
    expect("R8 不解引用附注标签（短名）", run(script, [r, base, "annotated", "proof/x"]), 2, {"BAD_REV"})
    expect("R8 不解引用附注标签（完整引用）", run(script, [r, base, "refs/tags/annotated", "proof/x"]), 2, {"BAD_REV"})
    expect("R8 解析前拒绝历史表达式", run(script, [r, base, "HEAD~1", "proof/x"], env=repo.offline), 2, {"BAD_REV"})
    expect("R30 拒绝 git describe 形式", run(script, [r, base, repo.describe_rev, "proof/x"]), 2, {"BAD_REV"})
    expect("R30 拒绝 refs/ 前缀伪造的 git describe",
           run(script, [r, base, "refs/heads/" + repo.describe_rev, "proof/x"], env=repo.no_for_each_ref), 2, {"BAD_REV"})
    expect("R30 拒绝同名分支与标签的歧义短名", run(script, [r, "ambig-ref", green, "proof/x"]), 2, {"BAD_REV"})
    expect_green("R30 完整引用名消除歧义",
                 run(script, [r, "refs/heads/ambig-ref", "refs/tags/ambig-ref", "proof/x"]), green)
    expect("R30 拒绝十六进制分支名与对象前缀歧义", run(script, [r, base, green[:8], "proof/x"]), 2, {"BAD_REV"})
    expect("R35 拒绝普通分支短名", run(script, [r, "test-base", green, "proof/x"]), 2, {"BAD_REV"})
    expect("R35 拒绝仓库级短名 ORIG_HEAD", run(script, [r, base, "ORIG_HEAD", "proof/x"]), 2, {"BAD_REV"})
    got = run(script, [r, base, "refs/heads/ORIG_HEAD", "proof/x"])
    expect("R35 完整引用 refs/heads/ORIG_HEAD 解析到分支", got, 0, set(),
           got[1] == b"PRECHECK GREEN OK %s role=proof\n" % green.encode())
    got = run(script, [r, base.upper(), green.upper(), "proof/x"])
    expect("R35 接受大写完整提交 OID 并规范为小写输出", got, 0, set(),
           got[1] == b"PRECHECK GREEN OK %s role=proof\n" % green.encode())
    expect_green("R35 接受提交头中的大写十六进制 tree 与 parent OID",
                 run(script, [r, base, repo.upper_head, "proof/x"]), repo.upper_head)
    expect("R35 候选超长全路径目录在入队前剪枝且不读子树正文",
           run(script, ["--trusted-change-approved", r, base, repo.pruned_head, "infra/x"], env=repo.pruned_guard),
           1, {"PATH_GRAMMAR"})
    expect("R35 候选超长单段目录在入队前剪枝且不读子树正文",
           run(script, ["--trusted-change-approved", r, base, repo.pruned_seg_head, "infra/x"], env=repo.pruned_guard),
           1, {"PATH_GRAMMAR"})
    expect("R36 剪枝超长目录遇同级缺对象退 2 时仍先报告 PATH_GRAMMAR",
           run(script, ["--trusted-change-approved", r, base, repo.pruned_and_missing, "infra/x"]),
           2, ({"PATH_GRAMMAR"}, "GIT"))
    expect("R48 base 与 head 为同一提交且 parent 头畸形时报 GIT",
           run(script, [r, repo.bad_parent_self, repo.bad_parent_self, "main"]),
           2, {"GIT"})
    expect("R49 base 的 parent 头畸形且 head 为正常子提交时报 GIT",
           run(script, [r, repo.bad_parent_self, repo.bad_parent_child, "main"]),
           2, {"GIT"})
    expect("R49 非规范模式超长目录剪枝时同时报告 MODE 与 PATH_GRAMMAR",
           run(script, ["--trusted-change-approved", r, base, repo.pruned_bad_mode, "infra/x"], env=repo.pruned_guard),
           1, {"MODE", "PATH_GRAMMAR"})
    expect("R36 单引用查询不用 for-each-ref 且拒绝仅有下级引用的前缀",
           run(script, [r, base, "refs/heads/prefix-only", "proof/x"], env=repo.no_for_each_ref),
           2, {"BAD_REV"})
    expect_green("R36 单引用查询精确命中完整下级引用",
                 run(script, [r, base, "refs/heads/prefix-only/child", "proof/x"], env=repo.no_for_each_ref), green)
    for rname, rhead in repo.reserved_roots.items():
        esc_rname = b"".join(bytes([c]) if 0x21 <= c < 0x7F and c != 0x5C else b"\\x%02x" % c for c in rname)
        got_rn = run(script, [r, base, rhead, "main"])
        expect("R37 候选根树含 Git 保留名 " + rname.decode("utf-8", "replace"),
               got_rn, 1, {"TREE_FORM"}, b"PRECHECK RED TREE_FORM " + esc_rname + b" " in got_rn[1])
    expect("R37 基线根树含 Git 保留名 .git 报 BASE_FORM",
           run(script, [r, repo.reserved_roots[b".git"], repo.reserved_base_head, "main"]),
           2, {"BASE_FORM"})
    expect("R38 基线根树含 Git 保留名变体 .git. 报 BASE_FORM",
           run(script, [r, repo.reserved_roots[b".git."], repo.reserved_dot_base_head, "main"]),
           2, {"BASE_FORM"})
    got_r39_bs = run(script, [r, repo.reserved_roots[b"foo\\.git"], repo.reserved_backslash_base_head, "main"])
    expect("R39 基线根树含反斜杠保留名 foo\\.git 报 BASE_FORM",
           got_r39_bs, 2, {"BASE_FORM"}, b"PRECHECK FAULT BASE_FORM foo\\x5c.git " in got_r39_bs[2])
    expect_green("R39 根树合法文件名 git~2 不得误拒",
                 run(script, [r, base, repo.legit_git2, "main"]), repo.legit_git2, role="-")
    expect_green("R40 根树含 U+00AD 软连字符的合法文件名 .g\\u00adit 不得误拒",
                 run(script, [r, base, repo.legit_soft_hyphen, "main"]), repo.legit_soft_hyphen, role="-")
    expect_green("R41 根树含 HFS 字符且带尾点的合法文件名 .g\\u200cit. 不得误拒（NTFS 与 HFS 规则不叠加）",
                 run(script, [r, base, repo.legit_hfs_dot, "main"]), repo.legit_hfs_dot, role="-")
    # 长文件名保留名检查须为常数额外内存，不得整串 decode/join/split 分配大对象。
    reserved_mem = """\
try:
    import runpy, sys, tracemalloc
    m = runpy.run_path(sys.argv[1])
    fn = m["is_reserved_git_name"]
    samples = [
        b"a" * (2 * 1024 * 1024),
        b"\\\\" * (1024 * 1024),
        ("\\u200c".encode("utf-8") * 300000) + b"x",
    ]
    tracemalloc.start()
    for s in samples:
        assert fn(s) is False
    _, peak = tracemalloc.get_traced_memory()
    tracemalloc.stop()
    assert peak < 65536, f"peak={peak}"
    sys.stdout.write("SELFTEST_PASS\\n")
except AssertionError as exc:
    sys.stderr.write(f"SELFTEST_FAIL: {exc}\\n")
    raise SystemExit(10)
except BaseException as exc:
    sys.stderr.write(f"SELFTEST_FAULT: {type(exc).__name__}: {exc}\\n")
    raise SystemExit(125)
"""
    got_mem = run(script, [], py=("-c", reserved_mem))
    _record_assert_script_result(results, "R44 保留名检查对百万字节输入保持常数额外内存（不整串 decode/join/split）", got_mem)
    fan_harness = ("import runpy, sys; main = runpy.run_path(sys.argv[1])['main']; "
                   "main.__globals__['MAX_ANCESTOR_COMMITS'] = 3; raise SystemExit(main(sys.argv[1:]))")
    got = run(script, [r, base, repo.fanout_head, "proof/x"], env=repo.fanout_guard, py=("-c", fan_harness))
    expect("R37 高扇出祖先在入队前受上限约束且不读父提交正文", got, 2, {"COMMIT_LIMIT"}, "累计提交数".encode() in got[2])
    expect("R37 仓库不存在时完整引用报 GIT 而非 BAD_REV",
           run(script, [r + b"/nope", "refs/heads/test-base", "refs/heads/test-base", "proof/x"]), 2, {"GIT"})
    expect("R37 非仓库目录时完整引用报 GIT 而非 BAD_REV",
           run(script, [repo.nongit, "refs/heads/test-base", "refs/heads/test-base", "proof/x"]), 2, {"GIT"})
    expect("R37 非仓库目录时 HEAD 报 GIT 而非 BAD_REV",
           run(script, [repo.nongit, "HEAD", "HEAD", "proof/x"]), 2, {"GIT"})
    expect("R38 外层仓库内的非仓库子目录不得向上发现外层仓库（SHA）",
           run(script, [repo.nested_subdir, base, green, "proof/x"]), 2, {"GIT"})
    expect("R38 外层仓库内的非仓库子目录不得向上发现外层仓库（HEAD）",
           run(script, [repo.nested_subdir, "refs/heads/test-base", "HEAD", "proof/x"]), 2, {"GIT"})
    expect("R38 外层仓库内含伪空 .git 的子目录不得向上发现外层仓库",
           run(script, [repo.nested_fake_git, base, green, "proof/x"]), 2, {"GIT"})
    expect("R38 含冒号路径的外层仓库子目录不得向上发现外层仓库",
           run(script, [repo.nested_colon_subdir, base, green, "proof/x"]), 2, {"GIT"})
    expect("R39 含冒号路径且含伪空 .git 的外层仓库子目录不得向上发现外层仓库",
           run(script, [repo.nested_colon_fake_git, base, green, "proof/x"]), 2, {"GIT"})
    expect("R39 含冒号路径且含仅带 HEAD 伪 .git 的外层仓库子目录不得向上发现外层仓库",
           run(script, [repo.nested_colon_fake_git_head, base, green, "proof/x"]), 2, {"GIT"})
    expect_green("R39 链接工作树（.git gitfile）正常可用",
                 run(script, [repo.linked_wt, base, green, "proof/x"]), green)
    expect_green("R44 含内部换行的 gitfile 目标（主仓库上级目录名含换行）正常可用",
                 run(script, [repo.linked_wt_lf, base, green, "proof/x"]), green)
    expect_green("R40 符号链接加 .. 路径按文件系统语义绑定真实仓库（HEAD=绿例而非误折叠的红例仓库）",
                 run(script, [repo.symlink_dotdot_work, base, "HEAD", "proof/x"]), green)
    expect_green("R40 经符号链接访问相对 gitfile 按真实目录解析（HEAD=绿例而非误折叠的红例仓库）",
                 run(script, [repo.symlink_rel_gitfile, base, "HEAD", "proof/x"]), green)
    expect("R41 无效 gitfile 目标（不存在中间目录加 ..）报 GIT 而非折叠到现存仓库",
           run(script, [repo.bad_gitfile_missing_mid, base, "HEAD", "proof/x"]), 2, {"GIT"})
    expect("R41 无效 gitfile 目标（普通文件中间分量加 ..）报 GIT 而非折叠到现存仓库",
           run(script, [repo.bad_gitfile_file_mid, base, "HEAD", "proof/x"]), 2, {"GIT"})
    expect_green("R38 裸仓库本身正常可用",
                 run(script, [repo.bare, base, green, "proof/x"]), green)
    expect_green("R43 裸仓库 HEAD 为指向 packed-refs 分支的符号链接正常可用",
                 run(script, [repo.bare_symlink_packed, base, "HEAD", "proof/x"]), base)
    expect("R38 裸仓库子目录 objects 不得向上发现裸仓库",
           run(script, [os.path.join(repo.bare, b"objects"), base, green, "proof/x"]), 2, {"GIT"})
    expect("R38 引用存在但目标对象缺失报 GIT 而非 BAD_REV",
           run(script, [repo.dangling_repo, base, "refs/heads/dangling-ref", "proof/x"], env=repo.no_for_each_ref),
           2, {"GIT"})
    expect("R39 损坏松散引用文件报 GIT 而非 BAD_REV",
           run(script, [repo.dangling_repo, base, "refs/heads/corrupt-ref", "proof/x"], env=repo.no_for_each_ref),
           2, {"GIT"})
    expect("R39 符号引用指向损坏松散引用报 GIT 而非 BAD_REV",
           run(script, [repo.dangling_repo, base, "refs/heads/sym-corrupt", "proof/x"], env=repo.no_for_each_ref),
           2, {"GIT"})
    expect("R40 符号引用指向已删除分支报 GIT 而非 BAD_REV",
           run(script, [repo.dangling_repo, base, "refs/heads/sym-missing", "proof/x"], env=repo.no_for_each_ref),
           2, {"GIT"})
    expect("R45 健康仓库带配置弃用警告时不存在的引用仍报 BAD_REV 而非 GIT",
           run(script, [repo.warn_config_repo, base, "refs/heads/no-such-branch", "proof/x"], env=repo.warn_show_ref),
           2, {"BAD_REV"})
    expect("R45 带配置弃用警告时悬空引用仍报 GIT",
           run(script, [repo.dangling_repo, base, "refs/heads/dangling-ref", "proof/x"], env=repo.warn_show_ref),
           2, {"GIT"})
    expect("R41 HEAD 经链式符号引用指向已删除分支报 GIT（单跳保留直接目标）",
           run(script, [repo.head_sym_missing, base, "HEAD", "proof/x"], env=repo.no_for_each_ref),
           2, {"GIT"})
    expect_green("R42 Git 2.38.5 不传 --no-recurse 正常解析 HEAD",
                 run(script, [r, "refs/heads/test-base", "HEAD", "proof/x"], env=repo.git_238), green)
    expect("R42 Git 2.38.5 回退路径下 HEAD 经链式符号引用指向已删除分支报 GIT",
           run(script, [repo.head_sym_missing, base, "HEAD", "proof/x"], env=repo.git_238), 2, {"GIT"})
    expect("R42 Git 2.38.5 回退路径下符号链接 HEAD 指向失效符号引用报 GIT",
           run(script, [repo.head_symlink_sym_missing, base, "HEAD", "proof/x"], env=repo.git_238), 2, {"GIT"})
    expect_green("R42 Git 2.38.5 回退路径下符号链接 HEAD 指向 packed-refs 分支正常放行",
                 run(script, [repo.bare_symlink_packed, base, "HEAD", "proof/x"], env=repo.git_238), base)
    expect("R43 Git 2.38.5 回退路径识别 ref: 后无空格写法报 GIT",
           run(script, [repo.head_ref_nospace, base, "HEAD", "proof/x"], env=repo.git_238), 2, {"GIT"})
    expect("R43 Git 2.38.5 回退路径识别 ref: 后制表符写法报 GIT",
           run(script, [repo.head_ref_tab, base, "HEAD", "proof/x"], env=repo.git_238), 2, {"GIT"})
    for label, bad_head in repo.bad_commit_heads.items():
        got = run(script, [r, base, bad_head, "proof/x"])
        expect("R53 候选提交头畸形报 GIT 且无绿行：" + label, got, 2, {"GIT"}, not got[1])
    expect_green("R51 含 gpgsig 续行且提交消息出现 parent bad 与正文 NUL 不误拒",
                 run(script, [r, base, repo.msg_parent_head, "proof/x"]), repo.msg_parent_head)
    expect_green("R54 合法扩展头 HG:extra 与首行空值但续行非空的 gpgsig 不误拒",
                 run(script, [r, base, repo.ext_header_head, "proof/x"]), repo.ext_header_head)
    expect_green("R56 候选端点身份行含 Git 接受的显式正号时间戳正常放行",
                 run(script, [r, base, repo.plus_ts_head, "proof/x"]), repo.plus_ts_head)
    expect_green("R56 中间祖先身份行含 Git 接受的显式正号时间戳正常放行",
                 run(script, [r, base, repo.plus_ts_child, "proof/x"]), repo.plus_ts_child)
    # R57/R58/R66：非 Linux 平台（模拟原生 Windows：无 resource、无 select.poll、无 SIGALRM/setitimer/pthread_sigmask/pthread_kill）导入与运行均须直接报 GIT 退 2 且不启动 Git。
    non_linux = """\
import os, runpy, select, signal, subprocess, sys, types
marker_path = sys.argv[1]
sys.platform = "win32"
sys.modules["resource"] = None
win_select = types.ModuleType("select")
win_select.select = select.select
sys.modules["select"] = win_select
for attr in ("SIGALRM", "ITIMER_REAL", "setitimer", "getitimer", "pthread_sigmask", "pthread_kill", "SIGHUP"):
    if hasattr(signal, attr):
        delattr(signal, attr)
launched = [0]
class _LaunchedFail(BaseException):
    pass
def boom(*a, **kw):
    launched[0] += 1
    with open(marker_path, "a", encoding="ascii") as mf:
        mf.write("LAUNCHED\\n")
    raise _LaunchedFail("git should not be launched on non-linux")
subprocess.run = boom
subprocess.Popen = boom
if hasattr(os, "fork"):
    os.fork = boom
sys.argv = sys.argv[2:]
exit_code = 0
try:
    runpy.run_path(sys.argv[0], run_name="__main__")
except SystemExit as se:
    exit_code = se.code if isinstance(se.code, int) else 1
except _LaunchedFail:
    sys.stderr.write(f"SELFTEST_FAIL: git launched {launched[0]} time(s) on non-linux\\n")
    raise SystemExit(10)
except ModuleNotFoundError as exc:
    if exc.name == "resource":
        sys.stderr.write(f"SELFTEST_FAIL: resource imported at top level: {exc}\\n")
        raise SystemExit(10)
    raise
if launched[0]:
    sys.stderr.write(f"SELFTEST_FAIL: git launched {launched[0]} time(s) on non-linux\\n")
    raise SystemExit(10)
raise SystemExit(exit_code)
"""
    # 真实阻塞标准错误路径（无 SIGALRM 平台拒进无保护阻塞写，按契约静默退 2 且不启动 Git、不挂起、无 Traceback；私有目录标记文件断言零启动）。
    with tempfile.TemporaryDirectory(prefix="precheck-win-blk-") as _nl_dir1:
        win_blk_marker = os.path.join(_nl_dir1, "blk.mark")
        got_blk = run(win_blk_marker, [script, r, base, green, "proof/x"], py=("-c", non_linux))
        win_blk_mark = _read_private_marker(win_blk_marker)
        if win_blk_mark.startswith(b"SELFTEST_FAULT:"):
            got_blk = _repack_run(got_blk, capture_fault=win_blk_mark.decode("utf-8", "replace"))
        win_blk_launched = bool(win_blk_mark)
    _record_cli_result(
        results,
        "R57/R66 非 Linux 平台（模拟无 resource/poll/SIGALRM 的 Windows）阻塞 stderr 直接退 2 且不启动 Git",
        got_blk[0] == 2 and not got_blk[1] and not got_blk[2] and not win_blk_launched,
        got_blk,
        allow_rcs=(10,) if _is_clean_selftest_fail(got_blk) else (),
    )
    # 即使调用方提供已设 O_NONBLOCK 的共享标准错误管道，无 SIGALRM 平台也不得走免定时快路径，仍按契约拒进无保护写并静默退 2 且不启动 Git。
    with tempfile.TemporaryDirectory(prefix="precheck-win-nb-") as _nl_dir2:
        win_nb_marker = os.path.join(_nl_dir2, "nb.mark")
        r_nl, w_nl = os.pipe()
        r_nl_f = os.fdopen(r_nl, "rb", buffering=0)
        try:
            import fcntl as _nl_fcntl
            _nl_fcntl.fcntl(w_nl, _nl_fcntl.F_SETFL, _nl_fcntl.fcntl(w_nl, _nl_fcntl.F_GETFL) | os.O_NONBLOCK)
            got_nl = run(win_nb_marker, [script, r, base, green, "proof/x"], py=("-c", non_linux), stderr=w_nl)
            os.close(w_nl); w_nl = None
            nl_chunks = []
            nl_scan = [b"", False]
            nl_io_errs = []
            nl_proto = _StderrProtocolScanner()
            _drain_stream_bounded(
                r_nl_f, nl_chunks, 0, scan_state=nl_scan, until_eof=True,
                io_errors_out=nl_io_errs, proto_scanner=nl_proto, stream_tag="stderr",
            )
            nl_proto.finish()
            nl_err = b"".join(nl_chunks)
            if nl_scan[1] and not any(mk in nl_err for mk in _OUTER_FAULT_MARKERS):
                nl_err = nl_err + b"\nSELFTEST_FAULT: fault diagnostic seen beyond retained stderr cap\n"
            if nl_io_errs:
                nl_err = nl_err + b"\nSELFTEST_FAULT: custom stderr drain failed: " + "; ".join(nl_io_errs).encode("utf-8", "replace") + b"\n"
            nl_cap_fault = getattr(got_nl, "capture_fault", None)
            if nl_cap_fault is None and nl_io_errs:
                nl_cap_fault = "; ".join(nl_io_errs)
            win_nb_mark = _read_private_marker(win_nb_marker)
            if nl_cap_fault is None and win_nb_mark.startswith(b"SELFTEST_FAULT:"):
                nl_cap_fault = win_nb_mark.decode("utf-8", "replace")
            got = _repack_run(got_nl, stderr=nl_err, err_proto=nl_proto.summary(), capture_fault=nl_cap_fault)
            win_nb_launched = bool(win_nb_mark)
        finally:
            r_nl_f.close()
            if w_nl is not None:
                os.close(w_nl)
    _record_cli_result(
        results,
        "R57/R66 非 Linux 平台共享 O_NONBLOCK stderr 管道不跳过定时保护且直接退 2 不启动 Git",
        got[0] == 2 and not getattr(got, "capture_fault", None) and not got[1] and not got[2] and not win_nb_launched,
        got,
        allow_rcs=(10,) if _is_clean_selftest_fail(got) else (),
    )
    darwin_sim = """\
import os, runpy, subprocess, sys
marker_path = sys.argv[1]
sys.platform = "darwin"
launched = [0]
class _LaunchedFail(BaseException):
    pass
def boom(*a, **kw):
    launched[0] += 1
    with open(marker_path, "a", encoding="ascii") as mf:
        mf.write("LAUNCHED\\n")
    raise _LaunchedFail("git should not be launched on non-linux")
subprocess.run = boom
subprocess.Popen = boom
if hasattr(os, "fork"):
    os.fork = boom
sys.argv = sys.argv[2:]
exit_code = 0
try:
    runpy.run_path(sys.argv[0], run_name="__main__")
except SystemExit as se:
    exit_code = se.code if isinstance(se.code, int) else 1
except _LaunchedFail:
    sys.stderr.write(f"SELFTEST_FAIL: git launched {launched[0]} time(s) on darwin\\n")
    raise SystemExit(10)
if launched[0]:
    sys.stderr.write(f"SELFTEST_FAIL: git launched {launched[0]} time(s) on darwin\\n")
    raise SystemExit(10)
raise SystemExit(exit_code)
"""
    with tempfile.TemporaryDirectory(prefix="precheck-dar-") as _nl_dir3:
        dar_marker = os.path.join(_nl_dir3, "dar.mark")
        got_dar = run(dar_marker, [script, r, base, green, "proof/x"], py=("-c", darwin_sim))
        dar_mark = _read_private_marker(dar_marker)
        if dar_mark.startswith(b"SELFTEST_FAULT:"):
            got_dar = _repack_run(got_dar, capture_fault=dar_mark.decode("utf-8", "replace"))
        dar_launched = bool(dar_mark)
    expect("R57 非 Linux 平台（模拟 darwin 含 SIGALRM）输出 prlimit GIT 故障并退 2 且不启动 Git",
           got_dar, 2, {"GIT"}, not got_dar[1] and b"prlimit" in got_dar[2] and b"Traceback" not in got_dar[2] and not dar_launched,
           allow_rcs=(10,) if _is_clean_selftest_fail(got_dar) else ())
    # R57：基线提交头损坏且非祖先时，须在祖先关系判定前即报 GIT 而非 NOT_ANCESTOR。
    got = run(script, [r, repo.bad_parent_self, sibling, "proof/x"])
    expect("R57 坏 parent 基线遇非祖先候选报 GIT 而非 NOT_ANCESTOR", got, 2, {"GIT"}, not got[1])
    got = run(script, [r, repo.bad_commit_heads["缺少 author 头"], sibling, "proof/x"])
    expect("R57 缺 author 基线遇非祖先候选报 GIT 而非 NOT_ANCESTOR", got, 2, {"GIT"}, not got[1])
    # R57/R58/R59：大小写不敏感文件系统上核验松散引用大小写、相对符号链接跟随、lstat/读取故障闭环、旧版 HEAD 单跳闭环与工作树私有引用归属隔离。
    case_probe = """\
import builtins, ctypes, errno as _errno, fcntl, importlib.util as _pimportlib_util, io, json as _pjson, os, runpy, select as _pselect, selectors as _pselectors, shlex, signal, signal as _probe_sig, subprocess, sys, tempfile, time
sys.dont_write_bytecode = True
_st_shared_spec = _pimportlib_util.spec_from_file_location("_selftest_shared", sys.argv[7])
_st_shared_mod = _pimportlib_util.module_from_spec(_st_shared_spec)
_st_shared_spec.loader.exec_module(_st_shared_mod)
_InnerStderrProtocolScanner = _st_shared_mod._StderrProtocolScanner
_InnerStdoutProtocolValid = _st_shared_mod._is_valid_stdout_protocol
class _ProbeTimeout(Exception):
    pass
class _ProbeFault(Exception):
    pass
def _check_inner_rc(rc, label, expected_sig=None, allowed_sigs=(), allowed_rcs=None):
    if rc is None:
        raise _ProbeFault(f"{label} did not exit")
    if rc == 125:
        raise _ProbeFault(f"{label} reported infrastructure fault rc=125")
    ok_sigs = set(allowed_sigs)
    if expected_sig is not None:
        ok_sigs.add(expected_sig)
    if rc < 0:
        if (-rc) not in ok_sigs:
            raise _ProbeFault(f"{label} killed by unexpected signal {rc}")
        return
    if allowed_rcs is not None and rc not in allowed_rcs:
        raise _ProbeFault(f"{label} exited with unexpected rc={rc} (allowed={sorted(allowed_rcs)!r})")
def _make_inner_res(base_dir, label):
    tok = f"PROBE_TOK_{os.getpid()}_{label}_{time.monotonic_ns()}"
    path = os.path.join(base_dir, f"res-{label}-{os.getpid()}.txt")
    try:
        os.unlink(path)
    except OSError:
        pass
    return path, tok
_INNER_RES_MAX_BYTES = 65536
def _read_inner_res(path, max_bytes=_INNER_RES_MAX_BYTES):
    raw, err = _st_shared_mod._read_bounded_reg_file(path, max_bytes)
    if err is not None:
        raise _ProbeFault(f"inner result file {path} {err}")
    if raw and not raw.endswith(b"\\n"):
        raise _ProbeFault(f"inner result file {path} truncated or missing trailing newline: {raw[:256]!r}")
    try:
        return raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise _ProbeFault(f"inner result file {path} contains invalid UTF-8: {exc}")
def _unlink_quiet(path):
    try:
        os.unlink(path)
    except OSError:
        pass
_INNER_FAULT_MARKERS = (b"Traceback (most recent call last):", b"SELFTEST_FAULT:")
_INNER_FAULT_OVERLAP = max(len(m) for m in _INNER_FAULT_MARKERS) - 1
def _scan_inner_fault_chunk(scan_state, chunk):
    if not chunk or scan_state[1]:
        return
    win = scan_state[0] + chunk
    if any(mk in win for mk in _INNER_FAULT_MARKERS):
        scan_state[1] = True
        scan_state[0] = b""
    elif _INNER_FAULT_OVERLAP:
        scan_state[0] = win[-_INNER_FAULT_OVERLAP:]
class _InnerErrBytes(bytes):
    def __new__(cls, data=b"", err_proto=None):
        obj = super().__new__(cls, data)
        obj.err_proto = err_proto
        return obj
class _BoundedInnerTimeout(Exception):
    def __init__(self, out_b, err_b, err_scan, out_truncated=False, io_fault=False, err_proto=None, out_kept=0, max_out=4 * 1024 * 1024, err_kept=0, max_err=65536, io_errors=None):
        super().__init__("bounded inner communicate timeout")
        self.out_b = out_b
        self.err_b = err_b
        self.err_scan = err_scan
        self.out_truncated = out_truncated
        self.io_errors = list(io_errors) if io_errors is not None else []
        self.io_fault = bool(io_fault or self.io_errors)
        self.err_proto = err_proto
        self.out_kept = out_kept
        self.max_out = max_out
        self.err_kept = err_kept
        self.max_err = max_err
def _communicate_bounded_inner(proc, timeout, *, max_out=4 * 1024 * 1024, max_err=65536):
    out_chunks, err_chunks = [], []
    out_kept, err_kept = 0, 0
    out_truncated = False
    io_errors = []
    err_scan = [b"", False]
    err_proto = _InnerStderrProtocolScanner()
    deadline = time.monotonic() + timeout
    sel = _pselectors.DefaultSelector()
    saved_fl = []
    def _build_err_b():
        eb = b"".join(err_chunks)
        if err_scan[1] and not any(mk in eb for mk in _INNER_FAULT_MARKERS):
            eb = eb + b"\\nSELFTEST_FAULT: fault diagnostic seen beyond retained stderr cap\\n"
        if out_truncated:
            eb = eb + b"\\nSELFTEST_FAULT: stdout exceeded bounded capture cap\\n"
        if io_errors:
            eb = eb + b"\\nSELFTEST_FAULT: capture I/O error: " + "; ".join(io_errors).encode("utf-8", "replace") + b"\\n"
        return eb
    try:
        for tag, stream in (("out", proc.stdout), ("err", proc.stderr)):
            if stream is None:
                continue
            if getattr(stream, "closed", False):
                io_errors.append(f"{tag} stream already closed before capture")
                continue
            try:
                fd = stream.fileno()
                fl = fcntl.fcntl(fd, fcntl.F_GETFL)
                fcntl.fcntl(fd, fcntl.F_SETFL, fl | os.O_NONBLOCK)
                saved_fl.append((fd, fl))
                sel.register(fd, _pselectors.EVENT_READ, tag)
            except (OSError, ValueError) as exc:
                io_errors.append(f"{tag} register failed: {exc}")
                continue
        while sel.get_map():
            rem = deadline - time.monotonic()
            if rem <= 0:
                raise _BoundedInnerTimeout(b"".join(out_chunks), b"".join(err_chunks), err_scan, out_truncated, bool(io_errors), err_proto=err_proto, out_kept=out_kept, max_out=max_out, err_kept=err_kept, max_err=max_err, io_errors=io_errors)
            try:
                events = sel.select(min(rem, 0.05))
            except InterruptedError:
                continue
            for key, _ in events:
                tag = key.data
                fd = key.fd
                batch = 0
                eof = False
                while batch < 65536:
                    try:
                        chunk = os.read(fd, 8192)
                    except BlockingIOError:
                        break
                    except InterruptedError:
                        continue
                    except OSError as exc:
                        io_errors.append(f"{tag} read failed: {exc}")
                        eof = True
                        break
                    if not chunk:
                        eof = True
                        break
                    batch += len(chunk)
                    if tag == "err":
                        _scan_inner_fault_chunk(err_scan, chunk)
                        err_proto.feed(chunk)
                        if err_kept < max_err:
                            take = chunk[:max_err - err_kept]
                            err_chunks.append(take)
                            err_kept += len(take)
                    else:
                        if out_kept < max_out:
                            take = chunk[:max_out - out_kept]
                            out_chunks.append(take)
                            out_kept += len(take)
                            if len(take) < len(chunk):
                                out_truncated = True
                        else:
                            out_truncated = True
                if eof:
                    try:
                        sel.unregister(fd)
                    except (KeyError, ValueError):
                        pass
    finally:
        sel.close()
        for fd, fl in saved_fl:
            try:
                fcntl.fcntl(fd, fcntl.F_SETFL, fl)
            except (OSError, ValueError):
                pass
    rem = max(0.0, deadline - time.monotonic())
    try:
        proc.wait(timeout=rem)
    except subprocess.TimeoutExpired:
        raise _BoundedInnerTimeout(b"".join(out_chunks), b"".join(err_chunks), err_scan, out_truncated, bool(io_errors), err_proto=err_proto, out_kept=out_kept, max_out=max_out, err_kept=err_kept, max_err=max_err, io_errors=io_errors)
    err_proto.finish()
    return b"".join(out_chunks), _InnerErrBytes(_build_err_b(), err_proto=err_proto.summary())
def _communicate_inner(proc, timeout, label, timeout_msg):
    try:
        return _communicate_bounded_inner(proc, timeout)
    except _BoundedInnerTimeout as exc:
        out_b = exc.out_b
        err_b = exc.err_b
        err_scan = exc.err_scan
        err_proto = exc.err_proto
        pre_exited = proc.returncode is not None
        if not pre_exited and hasattr(os, "waitid") and hasattr(os, "P_PID") and hasattr(os, "WEXITED") and hasattr(os, "WNOWAIT"):
            while True:
                try:
                    pre_exited = os.waitid(os.P_PID, proc.pid, os.WEXITED | os.WNOWAIT | os.WNOHANG) is not None
                    break
                except InterruptedError:
                    continue
                except OSError:
                    break
        kill_sent = False
        kill_err = None
        if not pre_exited:
            if proc.poll() is not None:
                pre_exited = True
            else:
                try:
                    proc.kill()
                    # CPython Popen.send_signal() internally polls and silently returns without os.kill() if child already exited.
                    if proc.returncode is not None:
                        pre_exited = True
                    else:
                        kill_sent = True
                except OSError as ke:
                    kill_err = ke
        reap_err = None
        try:
            proc.wait(timeout=1.0)
        except (OSError, subprocess.TimeoutExpired) as re_exc:
            reap_err = re_exc
        late_io_errors = []
        inner_out_trunc = [exc.out_truncated]
        late_err = _read_nonblock_stream(proc.stderr, max_keep=exc.max_err, kept_init=exc.err_kept, seed=err_b, scan_state=err_scan, io_errors_out=late_io_errors, proto_scanner=err_proto, stream_tag="stderr", require_eof=True)
        if late_err:
            err_b = err_b + late_err
        late_out = _read_nonblock_stream(proc.stdout, max_keep=exc.max_out, kept_init=exc.out_kept, scan_fault=False, io_errors_out=late_io_errors, truncated_out=inner_out_trunc, stream_tag="stdout", require_eof=True)
        if late_out:
            out_b = out_b + late_out
        proto_fault = False
        proto_summary = None
        if err_proto is not None:
            err_proto.finish()
            proto_summary = err_proto.summary()
            _, p_fault_lines, _, p_invalid = proto_summary
            proto_fault = bool(p_invalid or p_fault_lines > 0)
        out_proto_bad = not _InnerStdoutProtocolValid(out_b, allow_green=False)
        if pre_exited:
            raise _ProbeFault(f"{label} inner process exited before pipe timeout rc={proc.returncode} stderr={err_b[:256]!r}")
        if not kill_sent:
            raise _ProbeFault(f"{label} inner timeout kill failed err={kill_err!r} rc={proc.returncode} stderr={err_b[:256]!r}")
        if reap_err is not None or proc.returncode is None:
            raise _ProbeFault(f"{label} inner process reap failed after timeout kill err={reap_err!r} rc={proc.returncode} stderr={err_b[:256]!r}")
        if proc.returncode != -signal.SIGKILL:
            raise _ProbeFault(f"{label} inner process exited abnormally before/during timeout kill rc={proc.returncode} stderr={err_b[:256]!r}")
        if err_scan[1] or inner_out_trunc[0] or out_proto_bad or exc.io_fault or late_io_errors or proto_fault:
            raise _ProbeFault(f"{label} inner process faulted before/during timeout proto={proto_summary!r} out_trunc={inner_out_trunc[0]} out_bad={out_proto_bad} io_err={exc.io_errors + late_io_errors!r} stderr={err_b[:256]!r}")
        raise _ProbeTimeout(timeout_msg)
def _read_nonblock_stream(stream, max_keep=65536, *, seed=b"", scan_fault=True, scan_state=None, io_errors_out=None, proto_scanner=None, kept_init=0, truncated_out=None, stream_tag="stderr", require_eof=False):
    if stream is None:
        return b""
    local_io_errors = []
    if getattr(stream, "closed", False):
        local_io_errors.append(f"cleanup {stream_tag} stream closed before drain")
        if io_errors_out is not None:
            io_errors_out.extend(local_io_errors)
        return f"\\nSELFTEST_FAULT: cleanup {stream_tag} I/O error: ".encode("utf-8") + "; ".join(local_io_errors).encode("utf-8", "replace") + b"\\n"
    try:
        fd = stream.fileno()
    except (OSError, ValueError) as exc:
        local_io_errors.append(f"cleanup {stream_tag} fileno failed: {exc}")
        if io_errors_out is not None:
            io_errors_out.extend(local_io_errors)
        return f"\\nSELFTEST_FAULT: cleanup {stream_tag} I/O error: ".encode("utf-8") + "; ".join(local_io_errors).encode("utf-8", "replace") + b"\\n"
    chunks = []
    kept = kept_init
    if scan_state is not None:
        st = scan_state
    else:
        tail = seed[-_INNER_FAULT_OVERLAP:] if (scan_fault and _INNER_FAULT_OVERLAP) else b""
        st = [tail, bool(scan_fault and any(mk in seed for mk in _INNER_FAULT_MARKERS))]
    fl = None
    sel = None
    got_eof = False
    had_io_err = False
    end_t = time.monotonic() + 0.5
    try:
        fl = fcntl.fcntl(fd, fcntl.F_GETFL)
        fcntl.fcntl(fd, fcntl.F_SETFL, fl | os.O_NONBLOCK)
        if require_eof:
            sel = _pselectors.DefaultSelector()
            sel.register(fd, _pselectors.EVENT_READ)
        while time.monotonic() < end_t:
            try:
                chunk = os.read(fd, 8192)
            except BlockingIOError:
                if not require_eof:
                    break
                rem = end_t - time.monotonic()
                if rem <= 0:
                    break
                try:
                    sel.select(min(rem, 0.05))
                except InterruptedError:
                    pass
                continue
            except InterruptedError:
                continue
            except OSError as exc:
                had_io_err = True
                local_io_errors.append(f"cleanup {stream_tag} read failed: {exc}")
                break
            if not chunk:
                got_eof = True
                break
            if scan_fault:
                _scan_inner_fault_chunk(st, chunk)
            if proto_scanner is not None:
                proto_scanner.feed(chunk)
            if kept < max_keep:
                take = chunk[:max_keep - kept]
                chunks.append(take)
                kept += len(take)
                if truncated_out is not None and len(take) < len(chunk):
                    truncated_out[0] = True
            elif truncated_out is not None:
                truncated_out[0] = True
    except (OSError, ValueError) as exc:
        had_io_err = True
        local_io_errors.append(f"cleanup {stream_tag} fcntl failed: {exc}")
    finally:
        if sel is not None:
            try:
                sel.close()
            except (OSError, ValueError):
                pass
        if fl is not None:
            try:
                fcntl.fcntl(fd, fcntl.F_SETFL, fl)
            except (OSError, ValueError):
                pass
    if require_eof and not got_eof and not had_io_err and not local_io_errors:
        local_io_errors.append(f"cleanup {stream_tag} drain did not reach EOF before deadline")
    out = b"".join(chunks)
    if scan_fault and st[1] and not any(mk in out for mk in _INNER_FAULT_MARKERS) and not any(mk in seed for mk in _INNER_FAULT_MARKERS):
        out = out + b"\\nSELFTEST_FAULT: fault diagnostic seen beyond retained stderr cap\\n"
    if local_io_errors:
        if io_errors_out is not None:
            io_errors_out.extend(local_io_errors)
        out = out + f"\\nSELFTEST_FAULT: cleanup {stream_tag} I/O error: ".encode("utf-8") + "; ".join(local_io_errors).encode("utf-8", "replace") + b"\\n"
    return out
def _drain_custom_pipe_eof(r_fd, expected_prefix, label, timeout=0.5, max_extra=4 * 1024 * 1024):
    fl = None
    sel = None
    buf = bytearray()
    got_eof = False
    end_t = time.monotonic() + timeout
    cap = len(expected_prefix) + max_extra
    try:
        fl = fcntl.fcntl(r_fd, fcntl.F_GETFL)
        fcntl.fcntl(r_fd, fcntl.F_SETFL, fl | os.O_NONBLOCK)
        sel = _pselectors.DefaultSelector()
        sel.register(r_fd, _pselectors.EVENT_READ)
        while time.monotonic() < end_t:
            try:
                ch = os.read(r_fd, 65536)
            except BlockingIOError:
                rem = end_t - time.monotonic()
                if rem <= 0:
                    break
                try:
                    sel.select(min(rem, 0.05))
                except InterruptedError:
                    pass
                continue
            except InterruptedError:
                continue
            except OSError as exc:
                raise _ProbeFault(f"{label} custom stdout pipe read failed: {exc}")
            if not ch:
                got_eof = True
                break
            if len(buf) + len(ch) > cap:
                raise _ProbeFault(f"{label} custom stdout pipe exceeded bounded capture cap")
            buf.extend(ch)
    finally:
        if sel is not None:
            try:
                sel.close()
            except (OSError, ValueError):
                pass
        if fl is not None:
            try:
                fcntl.fcntl(r_fd, fcntl.F_SETFL, fl)
            except (OSError, ValueError):
                pass
    if not got_eof:
        raise _ProbeFault(f"{label} custom stdout pipe drain did not reach EOF before deadline")
    if len(buf) < len(expected_prefix) or bytes(buf[:len(expected_prefix)]) != expected_prefix:
        raise _ProbeFault(f"{label} custom stdout pipe prefill mismatch len={len(buf)} want_prefix={len(expected_prefix)}")
    return bytes(buf[len(expected_prefix):])
def _communicate_inner_custom_out(proc, timeout, label, timeout_msg, r_fd, prefill):
    try:
        _, err_b = _communicate_inner(proc, timeout, label, timeout_msg)
    except _ProbeTimeout:
        extra_to = _drain_custom_pipe_eof(r_fd, prefill, label)
        if not _InnerStdoutProtocolValid(extra_to, allow_green=False, allow_red=True):
            raise _ProbeFault(f"{label} custom stdout emitted invalid or misplaced record before timeout extra={extra_to[:256]!r}")
        raise
    extra = _drain_custom_pipe_eof(r_fd, prefill, label)
    return extra, err_b
def _wrap_assert_script(body_code, res_path, tok):
    indented = "\\n".join(("    " + ln if ln else "") for ln in body_code.splitlines())
    return (
        f"_RES_PATH = {res_path!r}\\n"
        f"_RES_TOK = {tok!r}\\n"
        "def _write_res(tag, msg=''):\\n"
        "    try:\\n"
        "        safe = str(msg).replace(chr(92), chr(92) * 2).replace(chr(10), chr(92) + 'n').replace(chr(13), chr(92) + 'r')\\n"
        "        with open(_RES_PATH, 'w', encoding='utf-8') as _rf:\\n"
        "            _rf.write(_RES_TOK + ':' + tag + (':' + safe if (safe or tag in ('FAIL', 'FAULT')) else '') + chr(10))\\n"
        "            _rf.flush()\\n"
        "    except BaseException:\\n"
        "        import os as _os_res\\n"
        "        _os_res._exit(125)\\n"
        "try:\\n"
        + indented + "\\n"
        "    _write_res('PASS')\\n"
        "except AssertionError as _ae:\\n"
        "    _write_res('FAIL', str(_ae))\\n"
        "    raise SystemExit(10)\\n"
        "except BaseException as _exc:\\n"
        "    _write_res('FAULT', f'{type(_exc).__name__}: {_exc}')\\n"
        "    raise SystemExit(125)\\n"
    )
def _wrap_main_runner(res_path, tok, setup_lines, argv_expr="[sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[3], 'proof/x']"):
    indented = "\\n".join(("    " + ln if ln else "") for ln in setup_lines)
    return (
        f"_RES_PATH = {res_path!r}\\n"
        f"_RES_TOK = {tok!r}\\n"
        "def _w_res(tag, val=''):\\n"
        "    try:\\n"
        "        with open(_RES_PATH, 'a', encoding='utf-8') as _rf:\\n"
        "            _rf.write(_RES_TOK + ':' + tag + (':' + val if val != '' else '') + chr(10))\\n"
        "            _rf.flush()\\n"
        "    except BaseException:\\n"
        "        import os as _os_res\\n"
        "        _os_res._exit(125)\\n"
        "try:\\n"
        + indented + "\\n"
        "    _w_res('ENTER')\\n"
        f"    _rc = m['main']({argv_expr})\\n"
        "    _rc = 0 if _rc is None else _rc\\n"
        "    _w_res('MAIN_RC', str(_rc))\\n"
        "except BaseException as _exc:\\n"
        "    _w_res('FAULT', f'{type(_exc).__name__}: {_exc}')\\n"
        "    raise SystemExit(125)\\n"
        "raise SystemExit(_rc)\\n"
    )
def _verify_assert_res(rc, label, res_path, tok, err_bytes=b"", out_bytes=None, allow_fault_lines=0):
    _check_inner_rc(rc, label, allowed_rcs=(0, 10))
    if b"Traceback (most recent call last):" in err_bytes or b"SELFTEST_FAULT:" in err_bytes:
        raise _ProbeFault(f"{label} inner script emitted fault diagnostic rc={rc} stderr={err_bytes[:256]!r}")
    if out_bytes:
        raise _ProbeFault(f"{label} inner script emitted unexpected stdout rc={rc} stdout={out_bytes[:256]!r}")
    err_proto = getattr(err_bytes, "err_proto", None)
    if err_proto is None:
        _sc_a = _InnerStderrProtocolScanner()
        _sc_a.feed(err_bytes)
        _sc_a.finish()
        err_proto = _sc_a.summary()
    if err_proto[0] != len(err_bytes):
        raise _ProbeFault(f"{label} inner script stderr exceeded retained cap proto={err_proto!r} kept={len(err_bytes)}")
    if err_proto[3]:
        raise _ProbeFault(f"{label} inner script emitted malformed PRECHECK record on stderr proto={err_proto!r} stderr={err_bytes[:256]!r}")
    if err_proto[1] > allow_fault_lines:
        raise _ProbeFault(f"{label} inner script emitted unexpected PRECHECK FAULT on stderr (count={err_proto[1]}, allowed={allow_fault_lines}) proto={err_proto!r} stderr={err_bytes[:256]!r}")
    raw_txt = _read_inner_res(res_path)
    if rc == 0 and raw_txt == f"{tok}:PASS\\n":
        return
    if rc == 10 and raw_txt.endswith("\\n") and "\\n" not in raw_txt[:-1] and "\\r" not in raw_txt[:-1]:
        body = raw_txt[:-1]
        if body == f"{tok}:FAIL" or body.startswith(f"{tok}:FAIL:"):
            msg = body[len(tok) + 6:] if body.startswith(f"{tok}:FAIL:") else "(empty assertion message)"
            if f"{tok}:FAIL" not in msg and f"{tok}:PASS" not in msg and f"{tok}:FAULT:" not in msg:
                raise AssertionError(f"{label} failed: {msg}")
    raise _ProbeFault(f"{label} exited without valid assertion marker rc={rc} res={raw_txt!r} stderr={err_bytes[:256]!r}")
def _verify_runner_res(rc, label, res_path, tok, expected_sig=None, expected_rc=None, require_armed=False, require_enter=False, err_bytes=b"", out_bytes=None, allowed_sigs=(), require_direct_exit_rcs=(), allow_atexit_cancel_tb=False, expected_fault_code=None, allow_empty_fault=False, allowed_tags=()):
    _check_inner_rc(rc, label, expected_sig=expected_sig, allowed_sigs=allowed_sigs, allowed_rcs=(0, 1, 2))
    if b"SELFTEST_FAULT:" in err_bytes or (
        b"Traceback (most recent call last):" in err_bytes
        and not (allow_atexit_cancel_tb and rc == 0 and b"atexit" in err_bytes and b"CancelledBySignal" in err_bytes)
    ):
        raise _ProbeFault(f"{label} inner runner emitted fault diagnostic rc={rc} stderr={err_bytes[:256]!r}")
    err_proto = getattr(err_bytes, "err_proto", None)
    if err_proto is None:
        _sc_r = _InnerStderrProtocolScanner()
        _sc_r.feed(err_bytes)
        _sc_r.finish()
        err_proto = _sc_r.summary()
    p_err_total, p_fault_lines, p_fault_code, p_invalid = err_proto
    if p_invalid:
        raise _ProbeFault(f"{label} inner runner emitted malformed PRECHECK record on stderr proto={err_proto!r} stderr={err_bytes[:256]!r}")
    if p_fault_lines > 1:
        raise _ProbeFault(f"{label} inner runner emitted duplicate PRECHECK FAULT records ({p_fault_lines}) proto={err_proto!r} stderr={err_bytes[:256]!r}")
    raw_txt = _read_inner_res(res_path)
    lines = raw_txt[:-1].split("\\n") if raw_txt else []
    allowed_extra = set(allowed_tags)
    enter_seen = False
    armed_seen = False
    main_rc_seen = False
    main_rcs = []
    prefix = f"{tok}:"
    for idx, ln in enumerate(lines):
        if not ln or ln != ln.strip() or "\\r" in ln or not ln.startswith(prefix):
            raise _ProbeFault(f"{label} malformed runner record at line {idx + 1}: {ln!r} lines={lines!r}")
        rest = ln[len(prefix):]
        if rest.startswith("FAULT:"):
            raise _ProbeFault(f"{label} inner runner fault: {rest[6:]}")
        if main_rc_seen:
            raise _ProbeFault(f"{label} unexpected record after MAIN_RC at line {idx + 1}: {ln!r} lines={lines!r}")
        if rest == "ENTER":
            if enter_seen or idx != 0:
                raise _ProbeFault(f"{label} misplaced or duplicate ENTER at line {idx + 1}: lines={lines!r}")
            enter_seen = True
        elif rest == "ARMED":
            if not require_armed:
                raise _ProbeFault(f"{label} unexpected ARMED record when not required: lines={lines!r}")
            armed_seen = True
        elif rest.startswith("MAIN_RC:"):
            val = rest[8:]
            if not (val and val.isdigit() and val.isascii()):
                raise _ProbeFault(f"{label} malformed MAIN_RC value {val!r} lines={lines!r}")
            main_rcs.append(val)
            main_rc_seen = True
        elif rest in allowed_extra:
            if require_armed and not armed_seen:
                raise _ProbeFault(f"{label} tag {rest!r} appeared before ARMED: lines={lines!r}")
        else:
            raise _ProbeFault(f"{label} unexpected runner record tag {rest!r} at line {idx + 1}: lines={lines!r}")
    if require_enter and not enter_seen:
        raise _ProbeFault(f"{label} exited (rc={rc}) before entering main lines={lines!r} stderr={err_bytes[:256]!r}")
    if require_armed and not armed_seen:
        raise _ProbeFault(f"{label} exited (rc={rc}) before trigger armed lines={lines!r} stderr={err_bytes[:256]!r}")
    direct_rcs = set(require_direct_exit_rcs)
    if rc < 0:
        if allow_atexit_cancel_tb:
            if main_rcs != ["0"]:
                raise _ProbeFault(f"{label} atexit signal exit missing unique MAIN_RC:0 main_rcs={main_rcs!r} on signal {rc} lines={lines!r}")
        elif main_rcs:
            raise _ProbeFault(f"{label} emitted contradictory MAIN_RC={main_rcs!r} on signal {rc} lines={lines!r}")
        if p_fault_lines > 0:
            raise _ProbeFault(f"{label} emitted contradictory PRECHECK FAULT (count={p_fault_lines}, code={p_fault_code}) on signal {rc} proto={err_proto!r}")
        if out_bytes is not None:
            if allow_atexit_cancel_tb:
                if not _InnerStdoutProtocolValid(out_bytes, allow_green=True, allow_red=False, require_nonempty=True):
                    raise _ProbeFault(f"{label} atexit signal exit missing valid GREEN stdout stdout={out_bytes[:256]!r}")
            elif not _InnerStdoutProtocolValid(out_bytes, allow_green=True, allow_red=True):
                raise _ProbeFault(f"{label} emitted malformed or misplaced stdout record on signal {rc} stdout={out_bytes[:256]!r}")
    else:
        if rc in direct_rcs:
            if not enter_seen:
                raise _ProbeFault(f"{label} exited (rc={rc}) before entering main lines={lines!r} stderr={err_bytes[:256]!r}")
            if main_rcs and main_rcs != [str(rc)]:
                raise _ProbeFault(f"{label} exited with mismatched MAIN_RC={main_rcs!r} for rc={rc} lines={lines!r} stderr={err_bytes[:256]!r}")
        elif main_rcs != [str(rc)]:
            raise _ProbeFault(f"{label} exited without unique matching main() marker rc={rc} main_rcs={main_rcs!r} lines={lines!r} stderr={err_bytes[:256]!r}")
        if rc == 2:
            if p_fault_lines != 1 and not (allow_empty_fault and p_fault_lines == 0 and p_err_total == 0):
                raise _ProbeFault(f"{label} invalid rc=2 protocol: expected 1 PRECHECK FAULT, got {p_fault_lines} (proto={err_proto!r}) stderr={err_bytes[:256]!r}")
            if p_fault_lines == 1 and p_fault_code == "INTERNAL" and expected_fault_code != "INTERNAL":
                raise _ProbeFault(f"{label} unexpected PRECHECK FAULT INTERNAL (proto={err_proto!r}) stderr={err_bytes[:256]!r}")
            if out_bytes is not None and not _InnerStdoutProtocolValid(out_bytes, allow_green=False, allow_red=True):
                raise _ProbeFault(f"{label} invalid rc=2 stdout protocol stdout={out_bytes[:256]!r}")
        else:
            if p_fault_lines > 0:
                raise _ProbeFault(f"{label} emitted unexpected PRECHECK FAULT on rc={rc} proto={err_proto!r}")
            if out_bytes is not None and not _InnerStdoutProtocolValid(out_bytes, allow_green=(rc == 0), allow_red=(rc == 1), require_nonempty=True):
                raise _ProbeFault(f"{label} invalid rc={rc} stdout protocol stdout={out_bytes[:256]!r}")
        if rc in direct_rcs and main_rcs:
            raise AssertionError(f"{label} returned normally from main() with MAIN_RC={main_rcs!r} instead of direct exit lines={lines!r}")
    if expected_sig is not None:
        if rc == -expected_sig:
            return
        if rc < 0 and (-rc) in set(allowed_sigs):
            raise AssertionError(f"{label} expected signal {-expected_sig}, terminated by signal {rc}")
        raise AssertionError(f"{label} expected signal {-expected_sig}, main() returned {rc}")
    if expected_rc is not None:
        assert rc == expected_rc, f"{label} expected rc={expected_rc}, got {rc}"
    if rc == 2 and expected_fault_code is not None and p_fault_lines == 1 and p_fault_code != expected_fault_code:
        raise AssertionError(f"{label} expected PRECHECK FAULT {expected_fault_code}, got {p_fault_code} (proto={err_proto!r})")
def _block_cancel():
    sigs = g["CANCEL_SIGNALS"] if "g" in globals() else ()
    if sigs and hasattr(signal, "pthread_sigmask"):
        try:
            return signal.pthread_sigmask(signal.SIG_BLOCK, sigs)
        except (AttributeError, OSError):
            return None
    return None
def _restore_cancel(old_mask):
    if old_mask is not None and hasattr(signal, "pthread_sigmask"):
        try:
            signal.pthread_sigmask(signal.SIG_SETMASK, old_mask)
        except (AttributeError, OSError):
            pass
def _probe_owned_child(pid):
    if hasattr(os, "waitid") and hasattr(os, "P_PID") and hasattr(os, "WEXITED") and hasattr(os, "WNOWAIT"):
        while True:
            try:
                info = os.waitid(os.P_PID, pid, os.WEXITED | os.WNOWAIT | os.WNOHANG)
                return "exited" if info is not None else "alive"
            except InterruptedError:
                continue
            except ChildProcessError:
                return "unowned"
            except OSError:
                return "unowned"
    return "unowned"
_PR_SET_CHILD_SUBREAPER = 36
if os.getpid() == 1:
    raise RuntimeError("refusing to run probe supervisor as Linux PID 1")
_libc = ctypes.CDLL(None)
if _libc.prctl(_PR_SET_CHILD_SUBREAPER, 1, 0, 0, 0) != 0:
    raise RuntimeError("PR_SET_CHILD_SUBREAPER failed")
_probe_log_path = sys.argv[6]
def _probe_emit(kind, pid, detail="", log_path=None):
    target = _probe_log_path if log_path is None else log_path
    with open(target, "a", encoding="utf-8") as _pf:
        _pf.write(_pjson.dumps([kind, pid, detail], ensure_ascii=False) + chr(10))
        _pf.flush()
def _list_direct_children():
    my_pid = os.getpid()
    pids = set()
    task_dir = "/proc/self/task"
    try:
        for tid in os.listdir(task_dir):
            try:
                txt = open(f"{task_dir}/{tid}/children", "r", encoding="ascii").read()
            except OSError:
                continue
            for tok in txt.split():
                if tok.isdigit():
                    pids.add(int(tok))
    except OSError:
        pass
    if pids:
        return pids
    try:
        for ent in os.listdir("/proc"):
            if not ent.isdigit():
                continue
            try:
                stat_s = open(f"/proc/{ent}/stat", "r", encoding="ascii", errors="ignore").read()
            except OSError:
                continue
            rp = stat_s.rfind(")")
            if rp < 0:
                continue
            fields = stat_s[rp + 2:].split()
            if len(fields) >= 2 and fields[1].isdigit() and int(fields[1]) == my_pid:
                pids.add(int(ent))
    except OSError:
        pass
    return pids
def _drain_descendants(timeout_sec=3.0):
    end = time.monotonic() + timeout_sec
    while True:
        reaped_any = False
        while True:
            try:
                wpid, _ = os.waitpid(-1, os.WNOHANG)
            except ChildProcessError:
                return True
            except InterruptedError:
                continue
            if wpid == 0:
                break
            reaped_any = True
        for cpid in _list_direct_children():
            if _probe_owned_child(cpid) != "alive":
                continue
            try:
                if os.getpgid(cpid) == cpid:
                    os.killpg(cpid, signal.SIGKILL)
            except OSError:
                pass
            try:
                os.kill(cpid, signal.SIGKILL)
            except OSError:
                pass
        if time.monotonic() >= end:
            while True:
                try:
                    wpid, _ = os.waitpid(-1, os.WNOHANG)
                except ChildProcessError:
                    return True
                except InterruptedError:
                    continue
                if wpid == 0:
                    return False
        if not reaped_any:
            time.sleep(0.01)
def _cap_detail(text, max_bytes=2048):
    raw = text.encode("utf-8", "replace")
    if len(raw) <= max_bytes:
        return text
    return raw[:max_bytes].decode("utf-8", "ignore") + "...(truncated)"
def _write_all_fd(fd, data):
    view = memoryview(data)
    off = 0
    while off < len(view):
        try:
            n = os.write(fd, view[off:])
        except InterruptedError:
            continue
        if n <= 0:
            break
        off += n
def _drain_nonblock_pipe(fd, chunks, kept_bytes, max_keep=65536, max_read=262144, deadline=None, io_errors=None, truncated_out=None, until_eof=False):
    eof = False
    read_total = 0
    sel = None
    try:
        if until_eof:
            sel = _pselectors.DefaultSelector()
            sel.register(fd, _pselectors.EVENT_READ)
        while until_eof or read_total < max_read:
            if deadline is not None and time.monotonic() >= deadline:
                break
            try:
                blk = os.read(fd, 65536 if until_eof else min(65536, max_read - read_total))
            except BlockingIOError:
                if not until_eof:
                    break
                if deadline is None:
                    break
                rem = deadline - time.monotonic()
                if rem <= 0:
                    break
                try:
                    sel.select(min(rem, 0.05))
                except InterruptedError:
                    pass
                continue
            except InterruptedError:
                continue
            except OSError as exc:
                if io_errors is not None:
                    io_errors.append(f"result pipe read failed: {exc}")
                eof = True
                break
            if not blk:
                eof = True
                break
            read_total += len(blk)
            if kept_bytes < max_keep:
                take = blk[:max_keep - kept_bytes]
                chunks.append(take)
                kept_bytes += len(take)
                if len(take) < len(blk) and truncated_out is not None:
                    truncated_out[0] = True
            elif truncated_out is not None:
                truncated_out[0] = True
    finally:
        if sel is not None:
            try:
                sel.close()
            except (OSError, ValueError):
                pass
    return kept_bytes, eof
def _kill_and_reap_child(child_pid, wait_sec=2.0):
    state = _probe_owned_child(child_pid)
    if state == "unowned":
        return None, True, False
    kill_sent = False
    if state == "alive":
        try:
            if os.getpgid(child_pid) == child_pid:
                os.killpg(child_pid, signal.SIGKILL)
                kill_sent = True
        except OSError:
            pass
        try:
            os.kill(child_pid, signal.SIGKILL)
            kill_sent = True
        except OSError:
            pass
    end = time.monotonic() + wait_sec
    while True:
        try:
            wpid, st = os.waitpid(child_pid, os.WNOHANG)
        except ChildProcessError:
            return None, True, kill_sent
        except InterruptedError:
            continue
        if wpid == child_pid:
            return st, True, kill_sent
        if time.monotonic() >= end:
            return None, False, kill_sent
        time.sleep(0.01)
def _run_forked_probe(pid, fn, limit=8.0, log_path=None):
    _probe_emit("START", pid, "", log_path=log_path)
    r_fd, w_fd = os.pipe()
    child = None
    child_reaped = False
    timed_out = False
    timeout_kill_sent = False
    wait_st = None
    chunks = []
    kept = 0
    pipe_eof = False
    pipe_io_errors = []
    pipe_truncated = [False]
    drained = True
    leaked_descendants = False
    leaked_desc_err = None
    try:
        old_fm = _block_cancel()
        try:
            fl_r = fcntl.fcntl(r_fd, fcntl.F_GETFL)
            fcntl.fcntl(r_fd, fcntl.F_SETFL, fl_r | os.O_NONBLOCK)
            child = os.fork()
            if child == 0:
                try:
                    os.close(r_fd)
                    try:
                        os.setpgrp()
                    except OSError:
                        pass
                    _restore_cancel(old_fm)
                    if _libc.prctl(_PR_SET_CHILD_SUBREAPER, 1, 0, 0, 0) != 0:
                        try:
                            _write_all_fd(w_fd, (_pjson.dumps(["FAULT", "child PR_SET_CHILD_SUBREAPER failed"], ensure_ascii=False) + chr(10)).encode("utf-8"))
                        except OSError:
                            pass
                        try:
                            os.close(w_fd)
                        except OSError:
                            pass
                        os._exit(0)
                    status, detail = "PASS", ""
                    try:
                        fn()
                    except AssertionError as exc:
                        status, detail = "FAIL", f"{type(exc).__name__}: {exc}"
                    except _ProbeTimeout as exc:
                        status, detail = "TIMEOUT", f"{type(exc).__name__}: {exc}"
                    except BaseException as exc:
                        if isinstance(exc, (KeyboardInterrupt, SystemExit)) or exc.__class__.__name__ == "CancelledBySignal":
                            try:
                                m["cleanup_active_procs"]()
                            except BaseException:
                                pass
                            os._exit(130)
                        status, detail = "FAULT", f"{type(exc).__name__}: {exc}"
                    try:
                        m["cleanup_active_procs"]()
                    except BaseException as cexc:
                        if status != "FAULT":
                            status, detail = "FAULT", f"cleanup {type(cexc).__name__}: {cexc}"
                    detail = _cap_detail(detail, 2048)
                    payload = (_pjson.dumps([status, detail], ensure_ascii=False) + chr(10)).encode("utf-8")
                    try:
                        _write_all_fd(w_fd, payload)
                    except OSError:
                        pass
                    try:
                        os.close(w_fd)
                    except OSError:
                        pass
                    os._exit(0)
                finally:
                    os._exit(130)
            os.close(w_fd)
            w_fd = None
            try:
                os.setpgid(child, child)
            except OSError:
                pass
        finally:
            if child != 0:
                _restore_cancel(old_fm)
        deadline = time.monotonic() + limit
        while True:
            kept, pipe_eof = _drain_nonblock_pipe(r_fd, chunks, kept, deadline=deadline, io_errors=pipe_io_errors, truncated_out=pipe_truncated)
            old_wm = _block_cancel()
            try:
                try:
                    wpid, st = os.waitpid(child, os.WNOHANG)
                except InterruptedError:
                    wpid, st = 0, 0
                if wpid == child:
                    wait_st = st
                    child_reaped = True
            finally:
                _restore_cancel(old_wm)
            if child_reaped:
                break
            rem = deadline - time.monotonic()
            if rem <= 0:
                old_km = _block_cancel()
                try:
                    try:
                        wpid, st = os.waitpid(child, os.WNOHANG)
                    except InterruptedError:
                        wpid, st = 0, 0
                    if wpid == child:
                        wait_st = st
                        child_reaped = True
                    else:
                        timed_out = True
                        wait_st, child_reaped, timeout_kill_sent = _kill_and_reap_child(child)
                finally:
                    _restore_cancel(old_km)
                break
            if not pipe_eof:
                try:
                    rlist, _, _ = _pselect.select([r_fd], [], [], min(0.01, rem))
                except InterruptedError:
                    continue
                if rlist:
                    kept, pipe_eof = _drain_nonblock_pipe(r_fd, chunks, kept, deadline=deadline, io_errors=pipe_io_errors, truncated_out=pipe_truncated)
            else:
                time.sleep(min(0.01, rem))
    finally:
        old_cm = _block_cancel()
        try:
            if w_fd is not None:
                try:
                    os.close(w_fd)
                except OSError:
                    pass
            if child is not None and child != 0 and not child_reaped:
                wait_st, child_reaped, _ = _kill_and_reap_child(child)
            if child is not None and child != 0:
                if not timed_out and child_reaped:
                    while True:
                        try:
                            os.waitpid(-1, os.WNOHANG)
                        except ChildProcessError:
                            break
                        except InterruptedError:
                            continue
                        except OSError as _dexc:
                            leaked_descendants = True
                            leaked_desc_err = f"descendant ownership check failed ({_dexc.strerror or _dexc})"
                            break
                        leaked_descendants = True
                        break
                drained = _drain_descendants()
            if not pipe_eof:
                kept, pipe_eof = _drain_nonblock_pipe(r_fd, chunks, kept, deadline=time.monotonic() + 0.5, io_errors=pipe_io_errors, truncated_out=pipe_truncated, until_eof=True)
            try:
                os.close(r_fd)
            except OSError:
                pass
        finally:
            _restore_cancel(old_cm)
    if not drained or not child_reaped:
        _probe_emit("FAULT", pid, "sub-probe descendants survived cleanup", log_path=log_path)
        return
    if leaked_descendants:
        _probe_emit("FAULT", pid, leaked_desc_err or "sub-probe leaked surviving descendant(s) on exit", log_path=log_path)
        return
    if pipe_io_errors:
        _probe_emit("FAULT", pid, f"sub-probe result pipe I/O error: {'; '.join(pipe_io_errors)}", log_path=log_path)
        return
    if pipe_truncated[0]:
        _probe_emit("FAULT", pid, "sub-probe result pipe output exceeded 64 KiB cap", log_path=log_path)
        return
    if not pipe_eof:
        _probe_emit("FAULT", pid, "sub-probe result pipe drain did not reach EOF", log_path=log_path)
        return
    raw_bytes = b"".join(chunks)
    parsed = None
    if raw_bytes and raw_bytes.endswith(b"\\n") and b"\\n" not in raw_bytes[:-1]:
        line_b = raw_bytes[:-1]
        if line_b == line_b.strip():
            try:
                _obj = _pjson.loads(line_b.decode("utf-8"))
                if isinstance(_obj, list) and len(_obj) == 2 and isinstance(_obj[0], str) and isinstance(_obj[1], str):
                    parsed = (_obj[0], _obj[1])
            except Exception:
                parsed = None
    if parsed is not None and parsed[0] == "FAULT":
        _probe_emit("FAULT", pid, parsed[1], log_path=log_path)
        return
    if raw_bytes and (parsed is None or parsed[0] not in ("PASS", "FAIL", "TIMEOUT", "FAULT")):
        _probe_emit("FAULT", pid, f"sub-probe status malformed: {raw_bytes[:200]!r}", log_path=log_path)
        return
    if timed_out:
        if timeout_kill_sent and wait_st is not None and os.WIFSIGNALED(wait_st) and os.WTERMSIG(wait_st) == signal.SIGKILL:
            if raw_bytes:
                _probe_emit("FAULT", pid, f"sub-probe emitted status {parsed[0]!r} before SIGKILL timeout", log_path=log_path)
                return
            _probe_emit("TIMEOUT", pid, f"sub-probe exceeded {limit:.1f}s", log_path=log_path)
            return
        if not timeout_kill_sent:
            _probe_emit("FAULT", pid, f"sub-probe timeout kill failed wait_status={wait_st}", log_path=log_path)
            return
        if wait_st is not None and os.WIFEXITED(wait_st) and os.WEXITSTATUS(wait_st) == 0:
            _probe_emit("FAULT", pid, f"sub-probe exited cleanly after timeout kill race wait_status={wait_st}", log_path=log_path)
            return
        _probe_emit("FAULT", pid, f"sub-probe exited abnormally before timeout kill wait_status={wait_st}", log_path=log_path)
        return
    if wait_st is None or not os.WIFEXITED(wait_st) or os.WEXITSTATUS(wait_st) != 0:
        _probe_emit("FAULT", pid, f"sub-probe exited abnormally wait_status={wait_st}", log_path=log_path)
        return
    if not raw_bytes:
        _probe_emit("FAULT", pid, "sub-probe produced no status", log_path=log_path)
        return
    if parsed is None or parsed[0] not in ("PASS", "FAIL", "TIMEOUT", "FAULT"):
        _probe_emit("FAULT", pid, f"sub-probe status malformed: {raw_bytes[:200]!r}", log_path=log_path)
        return
    _probe_emit(parsed[0], pid, parsed[1], log_path=log_path)
m = runpy.run_path(sys.argv[1])
g = m["lookup_ref"].__globals__
_probe_cleanup_emitted = [False]
def _finish_probe_cleanup(cancel_sig=None, log_path=None):
    old_f = _block_cancel()
    clean_err = None
    drained_ok = False
    leaked_before_drain = False
    try:
        try:
            m["cleanup_active_procs"]()
        except BaseException as exc:
            clean_err = f"cleanup_active_procs {type(exc).__name__}: {exc}"
        if cancel_sig is None:
            while True:
                try:
                    os.waitpid(-1, os.WNOHANG)
                except ChildProcessError:
                    break
                except InterruptedError:
                    continue
                except OSError as _fexc:
                    leaked_before_drain = True
                    if clean_err is None:
                        clean_err = f"final descendant ownership check failed ({_fexc.strerror or _fexc})"
                    break
                leaked_before_drain = True
                break
        drained_ok = bool(_drain_descendants())
        if log_path is not None or not _probe_cleanup_emitted[0]:
            if log_path is None:
                _probe_cleanup_emitted[0] = True
            if clean_err is None and drained_ok and not leaked_before_drain:
                _probe_emit("CLEANUP_DONE", "", "", log_path=log_path)
            else:
                reason = clean_err or ("descendants survived _drain_descendants()" if not drained_ok else "descendants leaked before final cleanup")
                _probe_emit("CLEANUP_FAILED", "", reason, log_path=log_path)
    finally:
        if cancel_sig is not None:
            try:
                _probe_sig.signal(cancel_sig, _probe_sig.SIG_DFL)
                _probe_sig.pthread_sigmask(_probe_sig.SIG_UNBLOCK, {cancel_sig})
            except (AttributeError, OSError, ValueError):
                pass
            os.kill(os.getpid(), cancel_sig)
        else:
            _restore_cancel(old_f)
    return clean_err is None and drained_ok and not leaked_before_drain
_orig_excepthook = sys.excepthook
def _probe_excepthook(etype, eval_obj, etb):
    if etype.__name__ == "CancelledBySignal":
        _finish_probe_cleanup(getattr(eval_obj, "signum", _probe_sig.SIGTERM))
        return
    _finish_probe_cleanup(None)
    _orig_excepthook(etype, eval_obj, etb)
sys.excepthook = _probe_excepthook
for _s in g["CANCEL_SIGNALS"]:
    try:
        if _probe_sig.getsignal(_s) != _probe_sig.SIG_IGN:
            _probe_sig.signal(_s, m["_raise_cancel"])
    except (OSError, ValueError):
        pass
def _fixture_git_dir(p):
    dot = os.path.join(p, b".git")
    if os.path.isdir(dot):
        return os.path.realpath(dot)
    raw = open(dot, "rb").read().strip()
    target = raw[7:].strip()
    return os.path.realpath(target if os.path.isabs(target) else os.path.join(p, target))
gitdir = _fixture_git_dir(os.fsencode(sys.argv[2]))
wt_gitdir = _fixture_git_dir(os.fsencode(sys.argv[3]))
want = os.fsencode(sys.argv[4])
real_lstat = g["os"].lstat
def fake_lstat(p):
    try:
        return real_lstat(p)
    except FileNotFoundError:
        parent, leaf = os.path.split(p)
        if os.path.isdir(parent):
            for e in os.listdir(parent):
                if e.lower() == leaf.lower():
                    return real_lstat(os.path.join(parent, e))
        raise
real_git = g["git"]
def fake_git(gd, *args, **kw):
    if args and args[0] == b"check-ref-format":
        return real_git(gd, *args, **kw)
    if args and args[0] == b"symbolic-ref":
        return (1, b"")
    return (0, want + b"\\n", b"") if kw.get("capture_err") else (0, want + b"\\n")
real_open = builtins.open
def _probe_fn_00a_ref_case_symlink():
    # P00a
    g["os"].lstat = fake_lstat
    g["git"] = fake_git
    for gd, ref in ((gitdir, b"refs/heads/release"), (wt_gitdir, b"refs/heads/release"),
                    (gitdir, b"refs/heads/AliasCase"), (gitdir, b"refs/tags/SymExactRefs"),
                    (wt_gitdir, b"refs/worktree/Topic")):
        try:
            m["lookup_ref"](gd, ref, ref, len(want))
        except m["Fault"] as f:
            assert f.args[0] == "BAD_REV", f"unexpected fault for {ref}: {f.args}"
        else:
            raise AssertionError(f"case-folded ref accepted: {ref}")
    for gd, ref in ((gitdir, b"refs/heads/ExtSym"), (gitdir, b"refs/tags/SymLocalHead"),
                    (gitdir, b"refs/tags/SymDotRefs"), (gitdir, b"refs/tags/SymLockOid"),
                    (gitdir, b"refs/tags/SymSlash"), (gitdir, b"refs/tags/SymLockCase"),
                    (gitdir, b"refs/tags/SymRelOid"), (gitdir, b"refs/tags/sym-dir/Release")):
        try:
            m["lookup_ref"](gd, ref, ref, len(want))
        except m["Fault"] as f:
            assert f.args[0] == "GIT", f"unexpected fault for non-standard symlink {ref}: {f.args}"
        else:
            raise AssertionError(f"non-standard symlink ref accepted: {ref}")
    try:
        assert m["lookup_ref"](wt_gitdir, b"refs/worktree/topic", b"refs/worktree/topic", len(want)) == want
        assert m["lookup_ref"](gitdir, b"refs/heads/Release", b"refs/heads/Release", len(want)) == want
    except m["Fault"] as f_ok:
        raise AssertionError(f"valid loose ref rejected: {f_ok.args}")
    try:
        m["lookup_ref"](gitdir, b"refs/heads/HugeRef", b"refs/heads/HugeRef", len(want))
    except m["Fault"] as f:
        assert f.args[0] == "GIT", f"unexpected fault for HugeRef: {f.args}"
    else:
        raise AssertionError("oversized loose ref accepted")
_run_forked_probe('00a_ref_case_symlink', _probe_fn_00a_ref_case_symlink)
def _probe_fn_00b_ref_lstat_open_err():
    # P00b
    g["os"].lstat = fake_lstat
    g["git"] = fake_git
    for suffix, gd, ref in ((b"/refs/heads/Release", gitdir, b"refs/heads/Release"),
                            (b"/commondir", wt_gitdir, b"refs/worktree/topic")):
        def eacces_lstat(p, _suf=suffix):
            if isinstance(p, bytes) and p.endswith(_suf):
                raise PermissionError(13, "Permission denied")
            return fake_lstat(p)
        g["os"].lstat = eacces_lstat
        try:
            try:
                m["lookup_ref"](gd, ref, ref, len(want))
            except m["Fault"] as f:
                assert f.args[0] == "GIT", f"unexpected fault for lstat EACCES {ref}: {f.args}"
            else:
                raise AssertionError(f"lstat EACCES accepted: {ref}")
        finally:
            g["os"].lstat = fake_lstat
    def fail_open(path, *a, **kw):
        if isinstance(path, bytes) and path.endswith(b"/refs/heads/Release"):
            raise PermissionError(13, "Permission denied")
        return real_open(path, *a, **kw)
    builtins.open = fail_open
    try:
        try:
            m["lookup_ref"](gitdir, b"refs/heads/Release", b"refs/heads/Release", len(want))
        except m["Fault"] as f:
            assert f.args[0] == "GIT", f"unexpected fault for unreadable Release: {f.args}"
        else:
            raise AssertionError("unreadable loose ref accepted")
    finally:
        builtins.open = real_open
_run_forked_probe('00b_ref_lstat_open_err', _probe_fn_00b_ref_lstat_open_err)
def _probe_fn_00c_old_head_single_hop():
    # P00c
    g["os"].lstat = fake_lstat
    g["git"] = lambda gd, *args, **kw: (0, b"refs/heads/Release\\n")
    for raw_head in (b"ref:refs/heads/Release\\n", b"ref:\\trefs/heads/Release\\n"):
        def head_ok(path, *a, _raw=raw_head, **kw):
            if isinstance(path, bytes) and path.endswith(b"/HEAD"):
                return io.BytesIO(_raw)
            return real_open(path, *a, **kw)
        builtins.open = head_ok
        try:
            try:
                got_ht = m["direct_head_target"](gitdir, (2, 38, 0))
            except m["Fault"] as f_ht:
                raise AssertionError(f"valid old HEAD {raw_head!r} rejected: {f_ht.args}")
            assert got_ht == b"refs/heads/Release", f"unexpected old HEAD target: {got_ht!r}"
        finally:
            builtins.open = real_open
    for mode in ("oserror", "huge", "nonref"):
        def head_open(path, *a, _mode=mode, **kw):
            if isinstance(path, bytes) and path.endswith(b"/HEAD"):
                if _mode == "oserror":
                    raise PermissionError(13, "Permission denied")
                if _mode == "huge":
                    return io.BytesIO(b"ref: " + b"a" * 70000 + b"\\n")
                return io.BytesIO(want + b"\\n")
            return real_open(path, *a, **kw)
        builtins.open = head_open
        try:
            try:
                m["direct_head_target"](gitdir, (2, 38, 0))
            except m["Fault"] as f:
                assert f.args[0] == "GIT", f"unexpected fault for old HEAD {mode}: {f.args}"
            else:
                raise AssertionError(f"old HEAD fallback accepted: {mode}")
        finally:
            builtins.open = real_open
    g["os"].lstat = real_lstat
    # R121: resolve(HEAD) must re-verify direct HEAD target and show-ref --verify --hash HEAD snapshot consistency before accepting the resolved OID.
    orig_dht_121 = g["direct_head_target"]
    orig_lref_121 = g["lookup_ref"]
    orig_git_121 = g["git"]
    other_oid = (b"0" if want[:1] != b"0" else b"1") + want[1:]
    try:
        # (a) HEAD switched target branch between direct_head_target and post-check -> GIT fault.
        dht_calls = [0]
        def _switch_dht(repo_arg, gv):
            dht_calls[0] += 1
            return b"refs/heads/a" if dht_calls[0] == 1 else b"refs/heads/b"
        g["direct_head_target"] = _switch_dht
        g["lookup_ref"] = lambda *a, **kw: want
        g["git"] = lambda gd, *args, **kw: (0, want + b"\\n")
        try:
            m["resolve"](gitdir, b"HEAD", (2, 39, 0), len(want))
        except m["Fault"] as f_sw:
            assert f_sw.args[0] == "GIT" and f_sw.args[1] == b"HEAD", f"unexpected fault on HEAD target switch (R121): {f_sw.args}"
        else:
            raise AssertionError("resolve(HEAD) accepted stale commit after HEAD switched branch (R121)")
        # (b) HEAD target stayed same, but current show-ref HEAD OID moved -> GIT fault.
        g["direct_head_target"] = lambda repo_arg, gv: b"refs/heads/a"
        g["lookup_ref"] = lambda *a, **kw: want
        g["git"] = lambda gd, *args, **kw: (0, other_oid + b"\\n")
        try:
            m["resolve"](gitdir, b"HEAD", (2, 39, 0), len(want))
        except m["Fault"] as f_mv:
            assert f_mv.args[0] == "GIT" and f_mv.args[1] == b"HEAD", f"unexpected fault on HEAD OID move (R121): {f_mv.args}"
        else:
            raise AssertionError("resolve(HEAD) accepted stale commit after HEAD OID changed (R121)")
        # (c) Consistent symbolic HEAD target and OID -> succeeds with want.
        g["git"] = lambda gd, *args, **kw: (0, want + b"\\n")
        assert m["resolve"](gitdir, b"HEAD", (2, 39, 0), len(want)) == want, "consistent HEAD snapshot failed resolve()"
        # (d)-(g) R122: Detached HEAD must be read atomically once via O_NOFOLLOW (_read_detached_head_oid),
        # so switching .git/HEAD to a symbolic ref or symlink (even pointing to the SAME commit) is rejected
        # as GIT HEAD, and consistent detached HEAD only validates object existence via cat-file -e (never re-reads HEAD).
        with tempfile.TemporaryDirectory(prefix="det-head-") as det_td:
            det_gd = os.fsencode(det_td)
            det_head = os.path.join(det_gd, b"HEAD")
            g["direct_head_target"] = lambda repo_arg, gv: None
            # (d) Detached HEAD concurrently replaced by symbolic ref pointing to the SAME commit want -> GIT fault.
            with open(det_head, "wb") as _fh:
                _fh.write(b"ref: refs/heads/switched\\n")
            g["git"] = lambda gd, *args, **kw: (0, want + b"\\n") if b"show-ref" in args else (0, b"")
            try:
                m["resolve"](det_gd, b"HEAD", (2, 39, 0), len(want))
            except m["Fault"] as f_ds:
                assert f_ds.args[0] == "GIT" and f_ds.args[1] == b"HEAD", f"unexpected fault on detached->sym HEAD switch (R122): {f_ds.args}"
            else:
                raise AssertionError("resolve(HEAD) accepted commit after detached HEAD switched to branch pointing to same SHA (R122)")
            # (e) Detached HEAD concurrently replaced by symlink pointing to a branch -> GIT fault (O_NOFOLLOW).
            os.unlink(det_head)
            os.symlink(b"refs/heads/switched", det_head)
            try:
                m["resolve"](det_gd, b"HEAD", (2, 39, 0), len(want))
            except m["Fault"] as f_dl:
                assert f_dl.args[0] == "GIT" and f_dl.args[1] == b"HEAD", f"unexpected fault on detached->symlink HEAD switch (R122): {f_dl.args}"
            else:
                raise AssertionError("resolve(HEAD) accepted commit after detached HEAD switched to symlink (R122)")
            # (f) Consistent detached HEAD (lowercase and uppercase hex) -> single atomic read + cat-file -e only (no show-ref HEAD second read).
            for det_raw in (want + b"\\n", want.upper() + b"\\n"):
                os.unlink(det_head)
                with open(det_head, "wb") as _fh:
                    _fh.write(det_raw)
                det_git_calls = []
                def _det_cat_ok(gd, *args, **kw):
                    det_git_calls.append(args)
                    assert args == (b"cat-file", b"-e", want), f"detached HEAD made unexpected git call: {args!r}"
                    return (0, b"")
                g["git"] = _det_cat_ok
                assert m["resolve"](det_gd, b"HEAD", (2, 39, 0), len(want)) == want and det_git_calls == [(b"cat-file", b"-e", want)], f"consistent detached HEAD snapshot failed resolve({det_raw!r}): calls={det_git_calls!r}"
            # (g) Detached HEAD pointing to missing object (cat-file -e returns 1) -> GIT fault.
            g["git"] = lambda gd, *args, **kw: (1, b"")
            try:
                m["resolve"](det_gd, b"HEAD", (2, 39, 0), len(want))
            except m["Fault"] as f_dm:
                assert f_dm.args[0] == "GIT" and f_dm.args[1] == b"HEAD", f"unexpected fault on missing detached HEAD object: {f_dm.args}"
            else:
                raise AssertionError("resolve(HEAD) accepted detached HEAD pointing to missing object")
    finally:
        g["direct_head_target"] = orig_dht_121
        g["lookup_ref"] = orig_lref_121
        g["git"] = orig_git_121
_run_forked_probe('00c_old_head_single_hop', _probe_fn_00c_old_head_single_hop)
def _probe_fn_00d_nonstd_head_symlink():
    # P00d
    g["os"].lstat = fake_lstat
    nonstd_gd = os.path.join(os.fsencode(sys.argv[5]), b".git")
    g["git"] = fake_git
    try:
        m["direct_head_target"](nonstd_gd, (2, 39, 0))
    except m["Fault"] as f:
        assert f.args[0] == "GIT", f"unexpected fault for nonstd HEAD symlink: {f.args}"
    else:
        raise AssertionError("nonstd HEAD symlink accepted as detached HEAD")
_run_forked_probe('00d_nonstd_head_symlink', _probe_fn_00d_nonstd_head_symlink)
g["git"] = real_git
g["os"].lstat = real_lstat
def _probe_fn_00e_probe_supervisor():
    # P00e: Verify probe supervisor cleans detached new-session descendants on timeout, handles >64KiB diagnostics without pipe deadlock, and turns unexpected inner SIGKILL into FAULT.
    with tempfile.TemporaryDirectory(prefix="probe-sup-") as td:
        sub_log = os.path.join(td, "sub.jsonl")
        inline_fails = []
        det_pid_file = os.path.join(td, "detached.pid")
        def _hang_detached():
            subprocess.Popen(
                [b"/bin/sh", b"-c", b'sleep 30 & echo $! > "$1.tmp" && mv "$1.tmp" "$1"; wait', b"det-sh", os.fsencode(det_pid_file)],
                stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                start_new_session=True,
            )
            time.sleep(30)
        _run_forked_probe("t_detached", _hang_detached, limit=0.8, log_path=sub_log)
        if not os.path.exists(det_pid_file):
            inline_fails.append("detached grandchild did not start before timeout")
        else:
            with open(det_pid_file, "r", encoding="ascii") as _f_det:
                g_pid = int(_f_det.read().strip())
            try:
                os.kill(g_pid, 0)
                inline_fails.append(f"detached grandchild pid={g_pid} survived probe timeout cleanup")
            except ProcessLookupError:
                pass
        def _fail_big_diag():
            raise AssertionError("D" * 131072)
        _run_forked_probe("t_big_diag", _fail_big_diag, limit=2.0, log_path=sub_log)
        def _sigkill_inner():
            p_k = subprocess.Popen(
                [sys.executable, "-I", "-c", "import os, signal, sys; sys.stdout.buffer.write(b'STARTED'); sys.stdout.buffer.flush(); os.kill(os.getpid(), signal.SIGKILL)"],
                stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            )
            try:
                k_out, _ = p_k.communicate(timeout=2.0)
                assert k_out == b"STARTED", f"t_sigkill_inner child did not start cleanly: out={k_out!r} rc={p_k.returncode}"
                assert p_k.returncode == -signal.SIGKILL, f"t_sigkill_inner child did not die by SIGKILL: rc={p_k.returncode}"
                _check_inner_rc(p_k.returncode, "t_sigkill_inner")
                assert p_k.returncode == 0
            finally:
                p_k.stdout.close()
                p_k.stderr.close()
        _run_forked_probe("t_sigkill_inner", _sigkill_inner, limit=2.0, log_path=sub_log)
        def _oserror_eagain():
            raise OSError(_errno.EAGAIN, "Resource temporarily unavailable")
        _run_forked_probe("t_oserror_eagain", _oserror_eagain, limit=2.0, log_path=sub_log)
        def _inner_exit1_no_marker():
            r_p, r_t = _make_inner_res(td, "exit1")
            p_e1 = subprocess.Popen(
                [sys.executable, "-I", "-c", "import sys; sys.exit(1)"],
                stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            )
            try:
                e1_out, e1_err = p_e1.communicate(timeout=2.0)
                _verify_assert_res(p_e1.returncode, "t_inner_exit1_no_marker", r_p, r_t, e1_err, out_bytes=e1_out)
            finally:
                _unlink_quiet(r_p)
                p_e1.stdout.close()
                p_e1.stderr.close()
        _run_forked_probe("t_inner_exit1_no_marker", _inner_exit1_no_marker, limit=2.0, log_path=sub_log)
        def _runner_exit1_no_marker():
            r_p, r_t = _make_inner_res(td, "run1")
            p_r1 = subprocess.Popen(
                [sys.executable, "-I", "-c", "import sys; sys.exit(1)"],
                stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            )
            try:
                _, r1_err = p_r1.communicate(timeout=2.0)
                _verify_runner_res(p_r1.returncode, "t_runner_exit1_no_marker", r_p, r_t, expected_sig=signal.SIGTERM, require_armed=True, err_bytes=r1_err)
            finally:
                _unlink_quiet(r_p)
                p_r1.stdout.close()
                p_r1.stderr.close()
        _run_forked_probe("t_runner_exit1_no_marker", _runner_exit1_no_marker, limit=2.0, log_path=sub_log)
        def _early_sigkill_ready():
            never_pid = os.path.join(td, "never-created.pid")
            p_es = subprocess.Popen(
                [sys.executable, "-I", "-c", "import os, signal, sys; sys.stdout.buffer.write(b'STARTED'); sys.stdout.buffer.flush(); os.kill(os.getpid(), signal.SIGKILL)"],
                stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            )
            try:
                ready_es = False
                for _ in range(50):
                    rc_es = p_es.poll()
                    if rc_es is not None:
                        es_out = p_es.stdout.read(64)
                        assert es_out == b"STARTED" and rc_es == -signal.SIGKILL, f"t_early_sigkill_ready unexpected exit: out={es_out!r} rc={rc_es}"
                        raise _ProbeFault(f"inner process exited before ready rc={rc_es}")
                    if os.path.exists(never_pid):
                        ready_es = True
                        break
                    time.sleep(0.02)
                if not ready_es:
                    raise _ProbeFault("inner process never became ready")
            finally:
                if p_es.poll() is None:
                    p_es.kill()
                    p_es.wait()
                p_es.stdout.close()
                p_es.stderr.close()
        _run_forked_probe("t_early_sigkill_ready", _early_sigkill_ready, limit=2.0, log_path=sub_log)
        def _outer_cleanup_checks():
            # Verify outer selftest._terminate_owned_group waits >1s for graceful cleanup AND subreaper fallback kills cross-pgrp/cross-session descendants if SIGKILL hits middle supervisor.
            gc_grace_pid = os.path.join(td, "outer-grace-gc.pid")
            gc_grace_done = os.path.join(td, "outer-grace.done")
            gc_kill_pid = os.path.join(td, "outer-kill-gc.pid")
            gc_crash_pid = os.path.join(td, "outer-crash-gc.pid")
            gc_leak_pid = os.path.join(td, "outer-leak-gc.pid")
            gc_script = os.path.join(td, "gc_sleep.py")
            mid_grace_py = os.path.join(td, "mid_grace.py")
            mid_wedged_py = os.path.join(td, "mid_wedged.py")
            mid_crash_py = os.path.join(td, "mid_crash.py")
            mid_leak_py = os.path.join(td, "mid_leak.py")
            open(gc_script, "w", encoding="ascii").write(
                "import os, sys, time\\n"
                "f = open(sys.argv[1], 'w', encoding='ascii')\\n"
                "f.write(str(os.getpid())); f.flush(); f.close()\\n"
                "time.sleep(30)\\n"
            )
            open(mid_grace_py, "w", encoding="ascii").write(
                "import os, signal, subprocess, sys, time\\n"
                "p_holder = [None]\\n"
                "def _on_term(s, f):\\n"
                "    time.sleep(1.15)\\n"
                "    if p_holder[0] is not None:\\n"
                "        p_holder[0].kill(); p_holder[0].wait()\\n"
                "    open(sys.argv[3], 'w', encoding='ascii').write('CLEANUP_DONE')\\n"
                "    os._exit(0)\\n"
                "signal.signal(signal.SIGTERM, _on_term)\\n"
                "p_holder[0] = subprocess.Popen([sys.executable, '-I', sys.argv[1], sys.argv[2]], start_new_session=True)\\n"
                "time.sleep(30)\\n"
            )
            open(mid_wedged_py, "w", encoding="ascii").write(
                "import signal, subprocess, sys, time\\n"
                "signal.signal(signal.SIGTERM, signal.SIG_IGN)\\n"
                "subprocess.Popen([sys.executable, '-I', sys.argv[1], sys.argv[2]], start_new_session=True)\\n"
                "time.sleep(30)\\n"
            )
            open(mid_crash_py, "w", encoding="ascii").write(
                "import os, subprocess, sys, time\\n"
                "subprocess.Popen([sys.executable, '-I', sys.argv[1], sys.argv[2]], start_new_session=True)\\n"
                "for _ in range(100):\\n"
                "    if os.path.exists(sys.argv[2]) and open(sys.argv[2]).read().strip().isdigit(): break\\n"
                "    time.sleep(0.01)\\n"
                "raise RuntimeError('crashed before pipe timeout')\\n"
            )
            open(mid_leak_py, "w", encoding="ascii").write(
                "import os, subprocess, sys, time\\n"
                "subprocess.Popen([sys.executable, '-I', sys.argv[1], sys.argv[2]], stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, start_new_session=True)\\n"
                "for _ in range(100):\\n"
                "    if os.path.exists(sys.argv[2]) and open(sys.argv[2]).read().strip().isdigit(): break\\n"
                "    time.sleep(0.01)\\n"
                "sys.stdout.buffer.write(b'PRECHECK GREEN OK ' + (b'a' * 40) + b' role=proof' + bytes([10]))\\n"
                "sys.stdout.buffer.flush()\\n"
            )
            outer_script = (
                "import importlib.util, os, subprocess, sys, time\\n"
                "sys.dont_write_bytecode = True\\n"
                "spec = importlib.util.spec_from_file_location('st_mod', sys.argv[1])\\n"
                "st = importlib.util.module_from_spec(spec)\\n"
                "spec.loader.exec_module(st)\\n"
                "assert st._drain_outer_descendants() is False, 'unarmed subreaper falsely reported drained'\\n"
                "assert st._arm_subreaper(), 'outer _arm_subreaper failed'\\n"
                "gc_py, mg_py, mw_py, gc_g, done_g, gc_k, mc_py, gc_c, ml_py, gc_l = sys.argv[2:12]\\n"
                "p1 = subprocess.Popen([sys.executable, '-I', mg_py, gc_py, gc_g, done_g], start_new_session=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)\\n"
                "for _ in range(100):\\n"
                "    if os.path.exists(gc_g) and open(gc_g).read().strip().isdigit(): break\\n"
                "    time.sleep(0.02)\\n"
                "assert os.path.exists(gc_g), 'grace grandchild pid missing'\\n"
                "st._terminate_owned_group(p1, grace_sec=3.0)\\n"
                "assert os.path.exists(done_g) and open(done_g).read() == 'CLEANUP_DONE', 'outer killed supervisor before >1s graceful cleanup completed'\\n"
                "gpid1 = int(open(gc_g).read().strip())\\n"
                "try:\\n"
                "    os.kill(gpid1, 0); raise AssertionError('grace grandchild survived')\\n"
                "except ProcessLookupError: pass\\n"
                "p2 = subprocess.Popen([sys.executable, '-I', mw_py, gc_py, gc_k], start_new_session=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)\\n"
                "for _ in range(100):\\n"
                "    if os.path.exists(gc_k) and open(gc_k).read().strip().isdigit(): break\\n"
                "    time.sleep(0.02)\\n"
                "assert os.path.exists(gc_k), 'wedged grandchild pid missing'\\n"
                "st._terminate_owned_group(p2, grace_sec=0.25)\\n"
                "gpid2 = int(open(gc_k).read().strip())\\n"
                "try:\\n"
                "    os.kill(gpid2, 0); raise AssertionError('cross-session grandchild survived outer SIGKILL fallback')\\n"
                "except ProcessLookupError: pass\\n"
                "got_cr = st.run(mc_py, [gc_py, gc_c], timeout=0.4, grace_sec=1.0)\\n"
                "assert got_cr[0] == 125 and not getattr(got_cr, 'timed_out', False), f'crashed main process misclassified as TIMEOUT: {got_cr!r}'\\n"
                "assert b'main process exited before pipe timeout (rc=1)' in got_cr[2] and b'crashed before pipe timeout' in got_cr[2], f'lost crash diagnostics: {got_cr[2]!r}'\\n"
                "rec_cr = []\\n"
                "st._record_cli_result(rec_cr, 'c1', False, got_cr)\\n"
                "assert st.evaluate_mutant_result(('c1',), ('c1',), *st._classify_results(rec_cr))[0] == 'FAULT', f'crashed pipe-timeout counted as KILLED: {rec_cr!r}'\\n"
                "gpid3 = int(open(gc_c).read().strip())\\n"
                "try:\\n"
                "    os.kill(gpid3, 0); raise AssertionError('crash pipe-holder grandchild survived')\\n"
                "except ProcessLookupError: pass\\n"
                "got_lk = st.run(ml_py, [gc_py, gc_l], timeout=3.0)\\n"
                "assert got_lk[0] == 125 and getattr(got_lk, 'capture_fault', None), f'normal exit with detached descendant was not flagged as FAULT (R94): {got_lk!r}'\\n"
                "assert b'SELFTEST_FAULT: surviving descendant(s) detected after process exit' in got_lk[2], f'missing surviving descendant diagnostic: {got_lk[2]!r}'\\n"
                "rec_lk = []\\n"
                "st._record_cli_result(rec_lk, 'c_lk', True, got_lk)\\n"
                "assert st.evaluate_mutant_result(('c_lk',), (), *st._classify_results(rec_lk))[0] == 'FAULT', f'leaked descendant on normal exit not classified as FAULT: {rec_lk!r}'\\n"
                "gpid4 = int(open(gc_l).read().strip())\\n"
                "try:\\n"
                "    os.kill(gpid4, 0); raise AssertionError('detached descendant survived run() fallback cleanup')\\n"
                "except ProcessLookupError: pass\\n"
            )
            res_oc, tok_oc = _make_inner_res(td, "outer_cleanup")
            p_oc = subprocess.Popen(
                [sys.executable, "-I", "-c", _wrap_assert_script(outer_script, res_oc, tok_oc),
                 sys.argv[7], gc_script, mid_grace_py, mid_wedged_py, gc_grace_pid, gc_grace_done, gc_kill_pid, mid_crash_py, gc_crash_pid, mid_leak_py, gc_leak_pid],
                stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            )
            try:
                oc_out, oc_err = p_oc.communicate(timeout=8.0)
                _verify_assert_res(p_oc.returncode, "t_outer_cleanup", res_oc, tok_oc, oc_err, out_bytes=oc_out)
            finally:
                if p_oc.poll() is None:
                    p_oc.kill()
                    p_oc.wait()
                _unlink_quiet(res_oc)
                p_oc.stdout.close()
                p_oc.stderr.close()
        _run_forked_probe("t_outer_cleanup", _outer_cleanup_checks, limit=9.0, log_path=sub_log)
        def _cleanup_failed_check():
            fail_log = os.path.join(td, "fail-cleanup.jsonl")
            orig_drain = globals()["_drain_descendants"]
            globals()["_drain_descendants"] = lambda timeout_sec=3.0: False
            try:
                ok_cl = _finish_probe_cleanup(None, log_path=fail_log)
            finally:
                globals()["_drain_descendants"] = orig_drain
            assert ok_cl is False, "incomplete _drain_descendants unexpectedly returned True"
            _fail_raw = _read_inner_res(fail_log)
            recs = [_pjson.loads(ln) for ln in (_fail_raw[:-1].split("\\n") if _fail_raw else [])]
            assert any(r[0] == "CLEANUP_FAILED" for r in recs), f"missing CLEANUP_FAILED record: {recs!r}"
            assert not any(r[0] == "CLEANUP_DONE" for r in recs), f"emitted CLEANUP_DONE despite drain failure: {recs!r}"
        _run_forked_probe("t_cleanup_failed", _cleanup_failed_check, limit=2.0, log_path=sub_log)
        def _timeout_cleanup_fault():
            def _boom_cleanup():
                raise RuntimeError("cleanup boom after timeout")
            m["cleanup_active_procs"] = _boom_cleanup
            raise _ProbeTimeout("simulated timeout before cleanup failure")
        _run_forked_probe("t_timeout_cleanup_fault", _timeout_cleanup_fault, limit=2.0, log_path=sub_log)
        def _flood_result_pipe():
            # Continuously flood the supervisor result pipe without ever letting os.read hit EAGAIN; supervisor must still enforce limit promptly.
            w_sup = sys._getframe(1).f_locals["w_fd"]
            chunk = b"F" * 65536
            while True:
                os.write(w_sup, chunk)
        t_fl0 = time.monotonic()
        _run_forked_probe("t_pipe_flood", _flood_result_pipe, limit=0.4, log_path=sub_log)
        if time.monotonic() - t_fl0 >= 2.5:
            inline_fails.append("supervisor hung draining continuous result-pipe writer")
        def _inner_pipe_timeout_fault():
            # Inner process spawns a descendant holding stderr open and then crashes: _communicate_inner must classify as _ProbeFault (FAULT), never _ProbeTimeout.
            crash_inner = (
                "import subprocess, sys\\n"
                "subprocess.Popen([sys.executable, '-I', '-c', 'import time; time.sleep(30)'], start_new_session=True)\\n"
                "raise RuntimeError('inner crash before pipe timeout')\\n"
            )
            p_ip = subprocess.Popen([sys.executable, "-I", "-c", crash_inner], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            try:
                _communicate_inner(p_ip, 0.3, "t_inner_pipe_timeout_fault", "unexpected inner timeout")
            finally:
                if p_ip.poll() is None:
                    p_ip.kill()
                    p_ip.wait()
                p_ip.stdout.close()
                p_ip.stderr.close()
                _drain_descendants()
        _run_forked_probe("t_inner_pipe_timeout_fault", _inner_pipe_timeout_fault, limit=3.0, log_path=sub_log)
        def _inner_kill_race_crash():
            # Inner process dies by non-core SIGUSR1 between waitid() returning None and proc.kill(): _communicate_inner must classify as _ProbeFault (FAULT), never _ProbeTimeout.
            race_inner = "import signal, time\\nsignal.signal(signal.SIGUSR1, signal.SIG_DFL)\\ntime.sleep(10)\\n"
            p_rk = subprocess.Popen([sys.executable, "-I", "-c", race_inner], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            orig_rk_kill = p_rk.kill
            def _sigusr1_before_sigkill():
                os.kill(p_rk.pid, signal.SIGUSR1)
                if hasattr(os, "waitid") and hasattr(os, "P_PID") and hasattr(os, "WEXITED") and hasattr(os, "WNOWAIT"):
                    while True:
                        try:
                            os.waitid(os.P_PID, p_rk.pid, os.WEXITED | os.WNOWAIT)
                            break
                        except InterruptedError:
                            continue
                return orig_rk_kill()
            p_rk.kill = _sigusr1_before_sigkill
            try:
                _communicate_inner(p_rk, 0.1, "t_inner_kill_race_crash", "unexpected inner timeout on kill race")
            finally:
                p_rk.kill = orig_rk_kill
                if p_rk.poll() is None:
                    p_rk.kill()
                    p_rk.wait()
                p_rk.stdout.close()
                p_rk.stderr.close()
        _run_forked_probe("t_inner_kill_race_crash", _inner_kill_race_crash, limit=3.0, log_path=sub_log)
        def _crash_before_kill():
            # Exit by non-core signal SIGUSR1 when deadline expires: even if supervisor reaches timeout kill race, non-SIGKILL termination must be FAULT, never TIMEOUT, and must never write core dumps.
            signal.signal(signal.SIGUSR1, signal.SIG_DFL)
            os.kill(os.getpid(), signal.SIGUSR1)
        in_kill_reap = [False]
        orig_kr = globals()["_kill_and_reap_child"]
        orig_wp = os.waitpid
        def _race_kill_reap(cpid, wait_sec=2.0):
            in_kill_reap[0] = True
            if hasattr(os, "waitid") and hasattr(os, "P_PID") and hasattr(os, "WEXITED") and hasattr(os, "WNOWAIT"):
                w_end = time.monotonic() + 2.0
                while time.monotonic() < w_end:
                    try:
                        if os.waitid(os.P_PID, cpid, os.WEXITED | os.WNOWAIT | os.WNOHANG) is not None:
                            break
                    except InterruptedError:
                        continue
                    except OSError:
                        break
                    time.sleep(0.005)
            return orig_kr(cpid, wait_sec=wait_sec)
        def _delay_once_waitpid(cpid, flags):
            if flags == os.WNOHANG and not in_kill_reap[0]:
                return 0, 0
            return orig_wp(cpid, flags)
        globals()["_kill_and_reap_child"] = _race_kill_reap
        os.waitpid = _delay_once_waitpid
        try:
            _run_forked_probe("t_crash_at_deadline", _crash_before_kill, limit=0.05, log_path=sub_log)
        finally:
            globals()["_kill_and_reap_child"] = orig_kr
            os.waitpid = orig_wp
        def _run_grace_crash_check():
            # Child hangs past run() timeout, then dies by non-core SIGUSR1 during SIGTERM grace period: run() must classify as FAULT (rc=125, timed_out=False) with abnormal-exit diagnostic, never outer-cleanup failure or TIMEOUT (124).
            st_mod = runpy.run_path(sys.argv[7])
            assert st_mod["_arm_subreaper"](), "subreaper arm failed in t_run_grace_crash"
            got_to = st_mod["run"]("-", [], py=("-c", "import time\\ntime.sleep(10)\\n"), timeout=0.1, grace_sec=0.3)
            assert got_to[0] == 124 and getattr(got_to, "timed_out", False) is True, f"positive timeout control in t_run_grace_crash failed: rc={got_to[0]} to={getattr(got_to, 'timed_out', None)} err={got_to[2]!r}"
            gc_rdy = os.path.join(td, f"gc-rdy-{os.getpid()}.ok")
            _unlink_quiet(gc_rdy)
            grace_crash_code = (
                "import os, signal, time\\n"
                "def on_term(_s, _f):\\n"
                "    signal.signal(signal.SIGUSR1, signal.SIG_DFL)\\n"
                "    os.kill(os.getpid(), signal.SIGUSR1)\\n"
                "signal.signal(signal.SIGTERM, on_term)\\n"
                f"with open({gc_rdy!r}, 'w', encoding='ascii') as _f: _f.write('R')\\n"
                "time.sleep(10)\\n"
            )
            orig_gc_popen = st_mod["subprocess"].Popen
            def _gc_ready_popen(*a, **kw):
                p_tmp = orig_gc_popen(*a, **kw)
                w_end = time.monotonic() + 3.0
                while time.monotonic() < w_end:
                    if os.path.exists(gc_rdy) or p_tmp.poll() is not None:
                        break
                    time.sleep(0.005)
                assert os.path.exists(gc_rdy), "t_run_grace_crash child failed to arm SIGTERM handler before timeout"
                return p_tmp
            st_mod["subprocess"].Popen = _gc_ready_popen
            try:
                got_gc = st_mod["run"]("-", [], py=("-c", grace_crash_code), timeout=0.15, grace_sec=2.0)
            finally:
                st_mod["subprocess"].Popen = orig_gc_popen
                _unlink_quiet(gc_rdy)
            assert got_gc[0] == 125 and not getattr(got_gc, "timed_out", False), f"run() misclassified grace-period SIGUSR1 crash as TIMEOUT: rc={got_gc[0]} to={getattr(got_gc, 'timed_out', None)} err={got_gc[2]!r}"
            assert b"outer cleanup failed" not in got_gc[2], f"t_run_grace_crash tripped outer cleanup failure instead of abnormal exit: {got_gc[2]!r}"
            assert b"process exited abnormally during timeout cleanup" in got_gc[2], f"missing abnormal-exit diagnostic in t_run_grace_crash: {got_gc[2]!r}"
            assert f"rc={-signal.SIGUSR1}".encode() in got_gc[2], f"missing SIGUSR1 rc in t_run_grace_crash diagnostic: {got_gc[2]!r}"
        _run_forked_probe("t_run_grace_crash", _run_grace_crash_check, limit=4.0, log_path=sub_log)
        def _run_send_fail_fault_check():
            # When both killpg and fallback terminate()/kill() fail with EPERM, sent_sigs_out must NOT record the signal:
            # an external same-signal termination must be classified as FAULT (rc=125, timed_out=False), never TIMEOUT (124).
            st_mod = runpy.run_path(sys.argv[7])
            assert st_mod["_arm_subreaper"](), "subreaper arm failed in t_run_send_fail_fault"
            orig_kpg_sf = st_mod["os"].killpg
            orig_term_sf = st_mod["subprocess"].Popen.terminate
            orig_kill_sf = st_mod["subprocess"].Popen.kill
            try:
                # (1) SIGTERM delivery fails on both killpg and terminate(), while external SIGTERM terminates child.
                def deny_term_kpg(pgid, sig):
                    if sig == signal.SIGTERM:
                        raise PermissionError(_errno.EPERM, "Operation not permitted")
                    return orig_kpg_sf(pgid, sig)
                def deny_term_ext(self):
                    os.kill(self.pid, signal.SIGTERM)
                    raise PermissionError(_errno.EPERM, "Operation not permitted")
                st_mod["os"].killpg = deny_term_kpg
                st_mod["subprocess"].Popen.terminate = deny_term_ext
                got_sf1 = st_mod["run"]("-", [], py=("-c", "import time\\ntime.sleep(10)\\n"), timeout=0.1, grace_sec=1.0)
                assert got_sf1[0] == 125 and not getattr(got_sf1, "timed_out", False), f"failed SIGTERM send misclassified external SIGTERM as TIMEOUT: rc={got_sf1[0]} to={getattr(got_sf1, 'timed_out', None)} err={got_sf1[2]!r}"
                assert b"outer cleanup failed" not in got_sf1[2], f"t_run_send_fail_fault(SIGTERM) hit outer cleanup failed: {got_sf1[2]!r}"
                assert b"process exited abnormally during timeout cleanup" in got_sf1[2], f"missing abnormal-exit diagnostic for failed SIGTERM send: {got_sf1[2]!r}"
                assert f"rc={-signal.SIGTERM}".encode() in got_sf1[2], f"missing SIGTERM rc in diagnostic: {got_sf1[2]!r}"
                # (2) Child ignores SIGTERM, then both killpg(SIGKILL) and kill() fail while external SIGKILL terminates child.
                def deny_kill_kpg(pgid, sig):
                    if sig == signal.SIGKILL:
                        raise PermissionError(_errno.EPERM, "Operation not permitted")
                    return orig_kpg_sf(pgid, sig)
                def deny_kill_ext(self):
                    os.kill(self.pid, signal.SIGKILL)
                    raise PermissionError(_errno.EPERM, "Operation not permitted")
                st_mod["os"].killpg = deny_kill_kpg
                st_mod["subprocess"].Popen.terminate = orig_term_sf
                st_mod["subprocess"].Popen.kill = deny_kill_ext
                ign_rdy = os.path.join(td, f"ign-rdy-{os.getpid()}.ok")
                _unlink_quiet(ign_rdy)
                ign_term_code = (
                    "import signal, time\\n"
                    "signal.signal(signal.SIGTERM, signal.SIG_IGN)\\n"
                    f"with open({ign_rdy!r}, 'w', encoding='ascii') as _f: _f.write('R')\\n"
                    "time.sleep(10)\\n"
                )
                orig_sf_popen = st_mod["subprocess"].Popen
                def _ign_ready_popen(*a, **kw):
                    p_tmp = orig_sf_popen(*a, **kw)
                    w_end = time.monotonic() + 3.0
                    while time.monotonic() < w_end:
                        if os.path.exists(ign_rdy) or p_tmp.poll() is not None:
                            break
                        time.sleep(0.005)
                    assert os.path.exists(ign_rdy), "t_run_send_fail_fault child failed to ignore SIGTERM before timeout"
                    return p_tmp
                st_mod["subprocess"].Popen = _ign_ready_popen
                try:
                    got_sf2 = st_mod["run"]("-", [], py=("-c", ign_term_code), timeout=0.1, grace_sec=0.1)
                finally:
                    st_mod["subprocess"].Popen = orig_sf_popen
                    _unlink_quiet(ign_rdy)
                assert got_sf2[0] == 125 and not getattr(got_sf2, "timed_out", False), f"failed SIGKILL send misclassified external SIGKILL as TIMEOUT: rc={got_sf2[0]} to={getattr(got_sf2, 'timed_out', None)} err={got_sf2[2]!r}"
                assert b"outer cleanup failed" not in got_sf2[2], f"t_run_send_fail_fault(SIGKILL) hit outer cleanup failed: {got_sf2[2]!r}"
                assert b"process exited abnormally during timeout cleanup" in got_sf2[2], f"missing abnormal-exit diagnostic for failed SIGKILL send: {got_sf2[2]!r}"
                assert f"rc={-signal.SIGKILL}".encode() in got_sf2[2], f"missing SIGKILL rc in diagnostic: {got_sf2[2]!r}"
            finally:
                st_mod["os"].killpg = orig_kpg_sf
                st_mod["subprocess"].Popen.terminate = orig_term_sf
                st_mod["subprocess"].Popen.kill = orig_kill_sf
        _run_forked_probe("t_run_send_fail_fault", _run_send_fail_fault_check, limit=4.0, log_path=sub_log)
        def _empty_assert_fail():
            # Message-less AssertionError in _wrap_assert_script must classify as FAIL, never FAULT.
            rp_ea, tk_ea = _make_inner_res(td, "ea")
            p_ea = subprocess.Popen([sys.executable, "-I", "-c", _wrap_assert_script("assert False", rp_ea, tk_ea)], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            try:
                ea_out, ea_err = _communicate_inner(p_ea, 2.0, "t_empty_assert_fail", "t_empty_assert_fail hung")
                _verify_assert_res(p_ea.returncode, "t_empty_assert_fail", rp_ea, tk_ea, ea_err, out_bytes=ea_out)
            finally:
                _unlink_quiet(rp_ea)
                p_ea.stdout.close()
                p_ea.stderr.close()
        _run_forked_probe("t_empty_assert_fail", _empty_assert_fail, limit=3.0, log_path=sub_log)
        def _inner_kill_send_fail():
            # When proc.kill() fails with EPERM while an external SIGKILL kills inner process, _communicate_inner must classify as FAULT, never TIMEOUT.
            p_ksf = subprocess.Popen([sys.executable, "-I", "-c", "import time\\ntime.sleep(10)\\n"], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            orig_ksf_kill = p_ksf.kill
            def _deny_kill_ext_sigkill():
                os.kill(p_ksf.pid, signal.SIGKILL)
                raise PermissionError(_errno.EPERM, "Operation not permitted")
            p_ksf.kill = _deny_kill_ext_sigkill
            try:
                _communicate_inner(p_ksf, 0.1, "t_inner_kill_send_fail", "unexpected inner timeout when kill failed")
            finally:
                p_ksf.kill = orig_ksf_kill
                if p_ksf.poll() is None:
                    p_ksf.kill()
                    p_ksf.wait()
                p_ksf.stdout.close()
                p_ksf.stderr.close()
        _run_forked_probe("t_inner_kill_send_fail", _inner_kill_send_fail, limit=3.0, log_path=sub_log)
        def _inner_ext_sigkill_before_poll():
            # Child dies by external SIGKILL right after waitid() returns None and before proc.poll() runs: works identically on Python 3.8 and 3.9+ without calling proc.kill() on a zombie.
            p_bp = subprocess.Popen([sys.executable, "-I", "-c", "import time\\ntime.sleep(10)\\n"], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            orig_bp_poll = p_bp.poll
            fired_bp = [False]
            def _ext_kill_then_poll():
                if not fired_bp[0]:
                    fired_bp[0] = True
                    os.kill(p_bp.pid, signal.SIGKILL)
                    if hasattr(os, "waitid") and hasattr(os, "P_PID") and hasattr(os, "WEXITED") and hasattr(os, "WNOWAIT"):
                        while True:
                            try:
                                os.waitid(os.P_PID, p_bp.pid, os.WEXITED | os.WNOWAIT)
                                break
                            except InterruptedError:
                                continue
                return orig_bp_poll()
            p_bp.poll = _ext_kill_then_poll
            try:
                _communicate_inner(p_bp, 0.1, "t_inner_ext_sigkill_before_poll", "unexpected inner timeout on pre-poll external SIGKILL")
            finally:
                p_bp.poll = orig_bp_poll
                if p_bp.poll() is None:
                    p_bp.kill()
                    p_bp.wait()
                p_bp.stdout.close()
                p_bp.stderr.close()
        _run_forked_probe("t_inner_ext_sigkill_before_poll", _inner_ext_sigkill_before_poll, limit=3.0, log_path=sub_log)
        def _inner_kill_noop_preexited():
            # Child dies by external SIGKILL right before proc.kill(): on Python 3.9+ real Popen.send_signal() internally polls and silently no-ops (on Python 3.8 simulate that poll-then-noop) -> must classify as FAULT, never TIMEOUT.
            p_np = subprocess.Popen([sys.executable, "-I", "-c", "import time\\ntime.sleep(10)\\n"], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            orig_np_kill = p_np.kill
            def _ext_kill_then_real_noop():
                os.kill(p_np.pid, signal.SIGKILL)
                if hasattr(os, "waitid") and hasattr(os, "P_PID") and hasattr(os, "WEXITED") and hasattr(os, "WNOWAIT"):
                    while True:
                        try:
                            os.waitid(os.P_PID, p_np.pid, os.WEXITED | os.WNOWAIT)
                            break
                        except InterruptedError:
                            continue
                if sys.version_info < (3, 9):
                    p_np.poll()
                return orig_np_kill()
            p_np.kill = _ext_kill_then_real_noop
            try:
                _communicate_inner(p_np, 0.1, "t_inner_kill_noop_preexited", "unexpected inner timeout on silent Popen.kill no-op")
            finally:
                p_np.kill = orig_np_kill
                if p_np.poll() is None:
                    p_np.kill()
                    p_np.wait()
                p_np.stdout.close()
                p_np.stderr.close()
        _run_forked_probe("t_inner_kill_noop_preexited", _inner_kill_noop_preexited, limit=3.0, log_path=sub_log)
        def _forked_sleep_ext():
            time.sleep(10)
        orig_os_kpg_fk = os.killpg
        orig_os_kill_fk = os.kill
        def _deny_kpg_fk(pgid, sig):
            raise PermissionError(_errno.EPERM, "Operation not permitted")
        def _deny_kill_fk(pid_t, sig):
            orig_os_kill_fk(pid_t, signal.SIGKILL)
            raise PermissionError(_errno.EPERM, "Operation not permitted")
        os.killpg = _deny_kpg_fk
        os.kill = _deny_kill_fk
        try:
            _run_forked_probe("t_forked_kill_send_fail", _forked_sleep_ext, limit=0.1, log_path=sub_log)
        finally:
            os.killpg = orig_os_kpg_fk
            os.kill = orig_os_kill_fk
        # Child killed by external SIGKILL right before _kill_and_reap_child runs: _probe_owned_child sees "exited" (zombie), skips sending signal, and classifies as FAULT, never TIMEOUT.
        orig_kr_ext = globals()["_kill_and_reap_child"]
        def _ext_sigkill_before_kr(cpid, wait_sec=2.0):
            os.kill(cpid, signal.SIGKILL)
            if hasattr(os, "waitid") and hasattr(os, "P_PID") and hasattr(os, "WEXITED") and hasattr(os, "WNOWAIT"):
                while True:
                    try:
                        os.waitid(os.P_PID, cpid, os.WEXITED | os.WNOWAIT)
                        break
                    except InterruptedError:
                        continue
            return orig_kr_ext(cpid, wait_sec=wait_sec)
        globals()["_kill_and_reap_child"] = _ext_sigkill_before_kr
        try:
            _run_forked_probe("t_forked_ext_sigkill_before_kill", _forked_sleep_ext, limit=0.1, log_path=sub_log)
        finally:
            globals()["_kill_and_reap_child"] = orig_kr_ext
        st_mod_tb = runpy.run_path(sys.argv[7])
        try:
            assert "TMPDIR" in os.environ and os.path.realpath(tempfile.gettempdir()) == os.path.realpath(os.environ["TMPDIR"]), f"probe did not inherit TMPDIR: env={os.environ.get('TMPDIR')!r} tempdir={tempfile.gettempdir()!r}"
            # rc=0 + PASS marker with stderr Traceback or SELFTEST_FAULT: (e.g., atexit crash) must classify as FAULT, never PASS.
            tb_res = []
            st_mod_tb["_record_assert_script_result"](tb_res, "t_pass_with_tb", (0, b"SELFTEST_PASS\\n", b"Error in atexit:\\nTraceback (most recent call last):\\nRuntimeError: boom\\n"))
            st_mod_tb["_record_assert_script_result"](tb_res, "t_pass_with_sf", (0, b"SELFTEST_PASS\\n", b"SELFTEST_FAULT: late error\\n"))
            assert len(tb_res) == 2 and all(r[3] == "FAULT" and r[1] is False for r in tb_res), f"_record_assert_script_result accepted PASS despite stderr fault: {tb_res!r}"
            rp_tb, tk_tb = _make_inner_res(td, "tb")
            try:
                with open(rp_tb, "w", encoding="utf-8") as _f_tb:
                    _f_tb.write(f"{tk_tb}:PASS\\n")
                try:
                    _verify_assert_res(0, "t_verify_pass_with_tb", rp_tb, tk_tb, b"Traceback (most recent call last):\\nRuntimeError: boom\\n")
                    raise AssertionError("_verify_assert_res accepted PASS despite stderr Traceback")
                except _ProbeFault:
                    pass
                try:
                    _verify_assert_res(0, "t_verify_pass_with_pfault", rp_tb, tk_tb, b"PRECHECK FAULT GIT x unexpected\\n")
                    raise AssertionError("_verify_assert_res accepted PASS despite stderr PRECHECK FAULT")
                except _ProbeFault:
                    pass
                try:
                    _verify_assert_res(0, "t_verify_pass_with_out", rp_tb, tk_tb, b"", out_bytes=b"unexpected stdout\\n")
                    raise AssertionError("_verify_assert_res accepted PASS despite unexpected stdout")
                except _ProbeFault:
                    pass
                with open(rp_tb, "w", encoding="utf-8") as _f_tb:
                    _f_tb.write(f"{tk_tb}:FAIL:some assert\\n")
                try:
                    _verify_assert_res(10, "t_verify_fail_with_pfault", rp_tb, tk_tb, b"PRECHECK FAULT GIT x unexpected\\n")
                    raise AssertionError("_verify_assert_res accepted FAIL despite stderr PRECHECK FAULT")
                except _ProbeFault:
                    pass
                try:
                    _verify_assert_res(10, "t_verify_fail_with_out", rp_tb, tk_tb, b"", out_bytes=b"unexpected stdout\\n")
                    raise AssertionError("_verify_assert_res accepted FAIL despite unexpected stdout")
                except _ProbeFault:
                    pass
                with open(rp_tb, "wb") as _f_tb:
                    _f_tb.write(tk_tb.encode("ascii") + b":PASS:" + bytes([0xFF, 0xFE]) + b"\\n")
                try:
                    _read_inner_res(rp_tb)
                    raise AssertionError("_read_inner_res silently replaced invalid UTF-8 instead of raising _ProbeFault")
                except _ProbeFault:
                    pass
                with open(rp_tb, "w", encoding="utf-8") as _f_tb:
                    _f_tb.write(f"{tk_tb}:MAIN_RC:2\\n")
                try:
                    _verify_runner_res(2, "t_verify_runner_rc2_with_tb", rp_tb, tk_tb, expected_rc=2, err_bytes=b"PRECHECK FAULT GIT x msg\\nTraceback (most recent call last):\\nRuntimeError: atexit\\n")
                    raise AssertionError("_verify_runner_res accepted MAIN_RC:2 despite stderr Traceback")
                except _ProbeFault:
                    pass
                try:
                    _verify_runner_res(2, "t_verify_runner_rc2_with_sf", rp_tb, tk_tb, expected_rc=2, err_bytes=b"SELFTEST_FAULT: late error\\n")
                    raise AssertionError("_verify_runner_res accepted MAIN_RC:2 despite stderr SELFTEST_FAULT")
                except _ProbeFault:
                    pass
                # require_armed=True must raise _ProbeFault (never AssertionError/KILLED) when main() returns MAIN_RC:2 BEFORE writing ARMED; with ARMED written, MAIN_RC:0 raises AssertionError.
                with open(rp_tb, "w", encoding="utf-8") as _f_tb:
                    _f_tb.write(f"{tk_tb}:ENTER\\n{tk_tb}:MAIN_RC:2\\n")
                try:
                    _verify_runner_res(2, "t_verify_runner_unarmed_rc2", rp_tb, tk_tb, expected_sig=signal.SIGTERM, require_armed=True, err_bytes=b"PRECHECK FAULT GIT x startup\\n")
                    raise AssertionError("_verify_runner_res accepted unarmed MAIN_RC:2 instead of raising _ProbeFault")
                except _ProbeFault:
                    pass
                with open(rp_tb, "w", encoding="utf-8") as _f_tb:
                    _f_tb.write(f"{tk_tb}:ENTER\\n{tk_tb}:ARMED\\n{tk_tb}:MAIN_RC:0\\n")
                _green_ok_tb = b"PRECHECK GREEN OK " + want + b" role=proof\\n"
                try:
                    _verify_runner_res(0, "t_verify_runner_armed_rc0", rp_tb, tk_tb, expected_sig=signal.SIGTERM, require_armed=True, out_bytes=_green_ok_tb)
                    raise AssertionError("_verify_runner_res accepted armed MAIN_RC:0 when SIGTERM expected")
                except AssertionError as _ae_ar:
                    assert "main() returned 0" in str(_ae_ar), f"unexpected AssertionError on armed MAIN_RC:0: {_ae_ar}"
                # Captured empty stdout on rc=0 or rc=1 violates README protocol and must raise _ProbeFault (never AssertionError/KILLED);
                # misplaced or truncated stdout on signal termination must also raise _ProbeFault.
                try:
                    _verify_runner_res(0, "t_verify_runner_rc0_empty_out", rp_tb, tk_tb, expected_sig=signal.SIGTERM, require_armed=True, out_bytes=b"")
                    raise AssertionError("_verify_runner_res accepted rc=0 with captured empty stdout instead of raising _ProbeFault")
                except _ProbeFault:
                    pass
                try:
                    _verify_runner_res(-signal.SIGTERM, "t_verify_runner_sig_misplaced_out", rp_tb, tk_tb, expected_sig=signal.SIGTERM, require_enter=True, out_bytes=b"PRECHECK FAULT GIT x wrong\\n")
                    raise AssertionError("_verify_runner_res accepted misplaced PRECHECK FAULT on stdout for -SIGTERM")
                except _ProbeFault:
                    pass
                try:
                    _verify_runner_res(-signal.SIGTERM, "t_verify_runner_sig_trunc_out", rp_tb, tk_tb, expected_sig=signal.SIGTERM, require_enter=True, out_bytes=b"PRECHECK GREEN OK partial")
                    raise AssertionError("_verify_runner_res accepted truncated stdout for -SIGTERM")
                except _ProbeFault:
                    pass
                with open(rp_tb, "w", encoding="utf-8") as _f_tb:
                    _f_tb.write(f"{tk_tb}:ENTER\\n{tk_tb}:MAIN_RC:1\\n")
                try:
                    _verify_runner_res(1, "t_verify_runner_rc1_empty_out", rp_tb, tk_tb, expected_sig=signal.SIGTERM, require_enter=True, out_bytes=b"")
                    raise AssertionError("_verify_runner_res accepted rc=1 with captured empty stdout instead of raising _ProbeFault")
                except _ProbeFault:
                    pass
                # Protocol validity for actual rc must be checked BEFORE expected_rc/expected_sig comparison:
                # - actual rc=1 + PRECHECK FAULT on stderr (even when expected_rc=2) -> _ProbeFault (never AssertionError/KILLED);
                # - actual rc=2 + MAIN_RC:2 + missing PRECHECK FAULT (writable stderr, allow_empty_fault=False) -> _ProbeFault (never AssertionError/KILLED);
                # - actual rc=2 + misplaced PRECHECK FAULT on stdout -> _ProbeFault;
                # - actual rc=2 + valid PRECHECK FAULT with wrong code -> AssertionError.
                with open(rp_tb, "w", encoding="utf-8") as _f_tb:
                    _f_tb.write(f"{tk_tb}:ENTER\\n{tk_tb}:MAIN_RC:1\\n")
                try:
                    _verify_runner_res(1, "t_verify_runner_rc1_with_fault", rp_tb, tk_tb, expected_rc=2, err_bytes=b"PRECHECK FAULT GIT x wrong\\n")
                    raise AssertionError("_verify_runner_res accepted rc=1 with stderr PRECHECK FAULT instead of raising _ProbeFault")
                except _ProbeFault:
                    pass
                with open(rp_tb, "w", encoding="utf-8") as _f_tb:
                    _f_tb.write(f"{tk_tb}:ENTER\\n{tk_tb}:MAIN_RC:2\\n")
                try:
                    _verify_runner_res(2, "t_verify_runner_rc2_missing_fault", rp_tb, tk_tb, expected_rc=2, err_bytes=b"")
                    raise AssertionError("_verify_runner_res accepted rc=2 with empty writable stderr instead of raising _ProbeFault")
                except _ProbeFault:
                    pass
                try:
                    _verify_runner_res(2, "t_verify_runner_sig_rc2_missing_fault", rp_tb, tk_tb, expected_sig=signal.SIGTERM, err_bytes=b"")
                    raise AssertionError("_verify_runner_res accepted rc=2 missing PRECHECK FAULT under expected_sig instead of raising _ProbeFault")
                except _ProbeFault:
                    pass
                try:
                    _verify_runner_res(2, "t_verify_runner_rc2_misplaced_out", rp_tb, tk_tb, expected_rc=2, err_bytes=b"PRECHECK FAULT GIT x ok\\n", out_bytes=b"PRECHECK FAULT GIT x wrong\\n")
                    raise AssertionError("_verify_runner_res accepted misplaced PRECHECK FAULT on stdout instead of raising _ProbeFault")
                except _ProbeFault:
                    pass
                try:
                    _verify_runner_res(2, "t_verify_runner_rc2_wrong_code", rp_tb, tk_tb, expected_rc=2, expected_fault_code="GIT", err_bytes=b"PRECHECK FAULT OUTPUT x wrong_code\\n", out_bytes=b"")
                    raise AssertionError("_verify_runner_res accepted wrong fault code OUTPUT when GIT expected")
                except AssertionError as _ae_wc:
                    assert "expected PRECHECK FAULT GIT" in str(_ae_wc), f"unexpected AssertionError on wrong fault code: {_ae_wc}"
                # require_direct_exit_rcs=(2,) must check protocol & marker consistency BEFORE raising AssertionError:
                # - MAIN_RC:2 + valid protocol -> AssertionError;
                # - MAIN_RC:2 + malformed stdout or MAIN_RC:0 with rc=2 -> _ProbeFault;
                # - atexit signal exit with empty or RED-only stdout -> _ProbeFault.
                with open(rp_tb, "w", encoding="utf-8") as _f_tb:
                    _f_tb.write(f"{tk_tb}:ENTER\\n{tk_tb}:ARMED\\n{tk_tb}:MAIN_RC:2\\n")
                try:
                    _verify_runner_res(2, "t_verify_direct_exit_rejects_main_rc", rp_tb, tk_tb, expected_rc=2, require_enter=True, require_armed=True, require_direct_exit_rcs=(2,), allow_empty_fault=True, err_bytes=b"", out_bytes=b"")
                    raise AssertionError("_verify_runner_res accepted MAIN_RC:2 when direct exit was required")
                except AssertionError as _ae_de:
                    assert "instead of direct exit" in str(_ae_de), f"unexpected AssertionError on direct exit check: {_ae_de}"
                try:
                    _verify_runner_res(2, "t_verify_direct_exit_bad_stdout_fault", rp_tb, tk_tb, expected_rc=2, require_enter=True, require_armed=True, require_direct_exit_rcs=(2,), allow_empty_fault=True, err_bytes=b"", out_bytes=b"GARBAGE\\n")
                    raise AssertionError("_verify_runner_res failed to raise _ProbeFault on MAIN_RC:2 with malformed stdout")
                except _ProbeFault:
                    pass
                with open(rp_tb, "w", encoding="utf-8") as _f_tb:
                    _f_tb.write(f"{tk_tb}:ENTER\\n{tk_tb}:ARMED\\n{tk_tb}:MAIN_RC:0\\n")
                try:
                    _verify_runner_res(2, "t_verify_direct_exit_mismatched_main_rc", rp_tb, tk_tb, expected_rc=2, require_enter=True, require_armed=True, require_direct_exit_rcs=(2,), allow_empty_fault=True, err_bytes=b"", out_bytes=b"")
                    raise AssertionError("_verify_runner_res failed to raise _ProbeFault on rc=2 with MAIN_RC:0")
                except _ProbeFault:
                    pass
                with open(rp_tb, "w", encoding="utf-8") as _f_tb:
                    _f_tb.write(f"{tk_tb}:ENTER\\n{tk_tb}:MAIN_RC:0\\n")
                for _atexit_bad_out in (b"", b"PRECHECK RED PATH_SCOPE x bad\\n"):
                    try:
                        _verify_runner_res(-signal.SIGTERM, "t_verify_atexit_missing_green", rp_tb, tk_tb, expected_sig=signal.SIGTERM, require_enter=True, err_bytes=b"", out_bytes=_atexit_bad_out, allow_atexit_cancel_tb=True)
                        raise AssertionError(f"_verify_runner_res accepted atexit signal exit with non-GREEN stdout: {_atexit_bad_out!r}")
                    except _ProbeFault:
                        pass
                with open(rp_tb, "w", encoding="utf-8") as _f_tb:
                    _f_tb.write(f"{tk_tb}:ENTER\\n{tk_tb}:MAIN_RC:0\\n{tk_tb}:MAIN_RC:2\\n")
                try:
                    _verify_runner_res(2, "t_verify_dup_main_rc", rp_tb, tk_tb, expected_rc=2, err_bytes=b"PRECHECK FAULT GIT x ok\\n", out_bytes=b"")
                    raise AssertionError("_verify_runner_res accepted duplicate MAIN_RC records on normal exit")
                except _ProbeFault:
                    pass
                with open(rp_tb, "w", encoding="utf-8") as _f_tb:
                    _f_tb.write(f"{tk_tb}:ENTER\\n{tk_tb}:MAIN_RC:0\\n")
                try:
                    _verify_runner_res(-signal.SIGTERM, "t_verify_sig_with_main_rc", rp_tb, tk_tb, expected_sig=signal.SIGTERM, err_bytes=b"", out_bytes=b"")
                    raise AssertionError("_verify_runner_res accepted MAIN_RC on signal exit")
                except _ProbeFault:
                    pass
                with open(rp_tb, "w", encoding="utf-8") as _f_tb:
                    _f_tb.write(f"{tk_tb}:FAIL:bad\\n{tk_tb}:PASS\\n")
                try:
                    _verify_assert_res(10, "t_verify_assert_contradictory", rp_tb, tk_tb, b"", out_bytes=b"")
                    raise AssertionError("_verify_assert_res accepted contradictory FAIL+PASS result file")
                except _ProbeFault:
                    pass
                for _dup_fail_raw in (f"{tk_tb}:FAIL:a\\n{tk_tb}:FAIL:b\\n", f"{tk_tb}:FAIL:a\\nEXTRA\\n", f"{tk_tb}:FAIL:a{tk_tb}:FAIL:b\\n"):
                    with open(rp_tb, "w", encoding="utf-8") as _f_tb:
                        _f_tb.write(_dup_fail_raw)
                    try:
                        _verify_assert_res(10, "t_verify_assert_dup_fail", rp_tb, tk_tb, b"", out_bytes=b"")
                        raise AssertionError(f"_verify_assert_res accepted duplicate/trailing FAIL result file: {_dup_fail_raw!r}")
                    except _ProbeFault:
                        pass
                # Self-test harness must refuse Linux PID 1 in main(), _arm_subreaper(), and _drain_outer_descendants().
                st_g_tb = st_mod_tb["main"].__globals__
                orig_st_getpid = st_g_tb["os"].getpid
                orig_st_armed = st_g_tb["_SUBREAPER_ARMED"]
                orig_st_out = st_g_tb["out"]
                _pid1_msgs = []
                st_g_tb["os"].getpid = lambda: 1
                st_g_tb["_SUBREAPER_ARMED"] = False
                st_g_tb["out"] = _pid1_msgs.append
                try:
                    assert st_mod_tb["_arm_subreaper"]() is False, "_arm_subreaper accepted Linux PID 1"
                    assert st_mod_tb["_drain_outer_descendants"]() is False, "_drain_outer_descendants ran under Linux PID 1"
                    assert st_mod_tb["main"](["selftest.py"]) == 2 and any("PID 1" in _m for _m in _pid1_msgs), f"selftest.main did not reject Linux PID 1 cleanly: {_pid1_msgs!r}"
                finally:
                    st_g_tb["os"].getpid = orig_st_getpid
                    st_g_tb["_SUBREAPER_ARMED"] = orig_st_armed
                    st_g_tb["out"] = orig_st_out
                # Self-test harness must verify TMPDIR is executable (not noexec) before building git wrapper fixtures.
                _noexec_td = os.path.join(td, "noexec-probe-dir")
                os.makedirs(_noexec_td, exist_ok=True)
                assert st_mod_tb["_check_tmp_exec"](_noexec_td) is True and not os.listdir(_noexec_td), "_check_tmp_exec failed on executable tmpdir or left probe file"
                orig_st_subrun = st_g_tb["subprocess"].run
                orig_st_mkdtemp = st_g_tb["tempfile"].mkdtemp
                _noexec_msgs = []
                _noexec_created = []
                def _deny_exec_run(*a, **kw):
                    import errno as _errno_ne
                    raise PermissionError(_errno_ne.EACCES, "Permission denied")
                def _track_mkdtemp(*a, **kw):
                    d_ne = orig_st_mkdtemp(dir=_noexec_td)
                    _noexec_created.append(d_ne)
                    return d_ne
                st_g_tb["subprocess"].run = _deny_exec_run
                st_g_tb["tempfile"].mkdtemp = _track_mkdtemp
                st_g_tb["out"] = _noexec_msgs.append
                try:
                    assert st_mod_tb["_check_tmp_exec"](_noexec_td) is False and not os.listdir(_noexec_td), "_check_tmp_exec did not reject EACCES or left probe file"
                    assert st_mod_tb["main"](["selftest.py"]) == 2 and any("noexec" in _m for _m in _noexec_msgs), f"selftest.main did not fail cleanly on noexec TMPDIR: {_noexec_msgs!r}"
                    assert _noexec_created and not os.path.exists(_noexec_created[0]), f"selftest.main leaked tmpdir on noexec rejection: {_noexec_created!r}"
                    try:
                        st_mod_tb["build"](os.path.join(_noexec_td, "b-noexec"))
                        raise AssertionError("selftest.build did not reject noexec tmpdir")
                    except RuntimeError as _re_ne:
                        assert "noexec" in str(_re_ne), f"unexpected RuntimeError from build() on noexec: {_re_ne}"
                finally:
                    st_g_tb["subprocess"].run = orig_st_subrun
                    st_g_tb["tempfile"].mkdtemp = orig_st_mkdtemp
                    st_g_tb["out"] = orig_st_out
                    import shutil as _sh_ne
                    _sh_ne.rmtree(_noexec_td, ignore_errors=True)
                # R94/R95: _read_private_marker, _read_inner_res, _read_combined_probe_log, and _combine_r47_results must reject FIFOs, symlinks, oversized files/lines, and malformed R47 markers as FAULT (never hang or count as KILLED).
                _mk_td = os.path.join(td, "marker-probe-dir")
                os.makedirs(_mk_td, exist_ok=True)
                try:
                    _mk_reg = os.path.join(_mk_td, "reg.mark")
                    open(_mk_reg, "wb").write(b"CLEAN\\n")
                    assert st_mod_tb["_read_private_marker"](_mk_reg) == b"CLEAN\\n", "_read_private_marker failed on regular file"
                    assert st_mod_tb["_read_private_marker"](os.path.join(_mk_td, "missing.mark")) == b"", "_read_private_marker failed on missing file"
                    _mk_fifo = os.path.join(_mk_td, "fifo.mark")
                    os.mkfifo(_mk_fifo)
                    _fifo_res = st_mod_tb["_read_private_marker"](_mk_fifo)
                    assert _fifo_res.startswith(b"SELFTEST_FAULT: marker non-regular"), f"_read_private_marker did not reject FIFO without blocking: {_fifo_res!r}"
                    _mk_sym = os.path.join(_mk_td, "sym.mark")
                    os.symlink(_mk_reg, _mk_sym)
                    _sym_res = st_mod_tb["_read_private_marker"](_mk_sym)
                    assert _sym_res.startswith(b"SELFTEST_FAULT: marker open failed"), f"_read_private_marker followed symlink: {_sym_res!r}"
                    _mk_big = os.path.join(_mk_td, "big.mark")
                    open(_mk_big, "wb").write(b"X" * 9000)
                    _big_res = st_mod_tb["_read_private_marker"](_mk_big, max_bytes=8192)
                    assert _big_res.startswith(b"SELFTEST_FAULT: marker exceeded"), f"_read_private_marker did not cap oversized file: {_big_res!r}"
                    _r47_ok_g = b"PRECHECK GREEN OK " + (b"a" * 40) + b" role=proof\\n"
                    for _bad_r47_m in (_fifo_res, b"CLEAN", b"CLEAN\\nextra", b"CLEAN_CORRUPT", b"LEAKED:", b""):
                        _r47_bad_eval = st_mod_tb["_combine_r47_results"]("r47_bad_test", (0, _r47_ok_g, b""), (0, _r47_ok_g, b""), _bad_r47_m, _r47_ok_g)
                        assert _r47_bad_eval[3] == "FAULT" and _r47_bad_eval[1] is False, f"_combine_r47_results did not classify malformed marker {_bad_r47_m!r} as FAULT: {_r47_bad_eval!r}"
                    _r47_leak_eval = st_mod_tb["_combine_r47_results"]("r47_leak_test", (0, _r47_ok_g, b""), (0, _r47_ok_g, b""), b"LEAKED:warning\\n", _r47_ok_g)
                    assert _r47_leak_eval[3] == "FAIL" and _r47_leak_eval[1] is False, f"_combine_r47_results did not classify real non-empty LEAKED as FAIL: {_r47_leak_eval!r}"
                    for _miss_rc in (1, 2):
                        _r47_miss_eval = st_mod_tb["_combine_r47_results"](f"r47_rc{_miss_rc}_missing", (0, _r47_ok_g, b""), (_miss_rc, b"", b""), b"", _r47_ok_g)
                        assert _r47_miss_eval[3] == "FAULT" and _r47_miss_eval[1] is False, f"_combine_r47_results did not classify rc={_miss_rc} missing marker as FAULT: {_r47_miss_eval!r}"
                    # _read_inner_res must reject FIFO, symlink, and >cap files immediately as _ProbeFault.
                    _mk_big_res = os.path.join(_mk_td, "big-res.txt")
                    open(_mk_big_res, "wb").write(b"A" * 70000 + b"\\n")
                    for _bad_ir_p in (_mk_fifo, _mk_sym, _mk_big_res):
                        try:
                            _read_inner_res(_bad_ir_p)
                            raise AssertionError(f"_read_inner_res accepted invalid/oversized path: {_bad_ir_p}")
                        except _ProbeFault:
                            pass
                    # _read_combined_probe_log must reject FIFO, symlink, oversized total, oversized line, truncated no-LF, and bad UTF-8 as cleanup_failed_detail (FAULT).
                    _pl_nolf = os.path.join(_mk_td, "nolf.jsonl")
                    open(_pl_nolf, "wb").write(b'["START","p1",""]')
                    _pl_badutf8 = os.path.join(_mk_td, "badutf8.jsonl")
                    open(_pl_badutf8, "wb").write(bytes([0xFF, 0xFE]) + b"\\n")
                    _pl_longln = os.path.join(_mk_td, "longln.jsonl")
                    open(_pl_longln, "wb").write(b'["PASS","p1","' + b"A" * 20000 + b'"]\\n')
                    for _pl_p in (_mk_fifo, _mk_sym, _pl_nolf, _pl_badutf8, _pl_longln):
                        _pd_x, _cc_x, _cfd_x = st_mod_tb["_read_combined_probe_log"](_pl_p, ("p1",))
                        assert _cc_x is False and _cfd_x is not None, f"_read_combined_probe_log failed to flag {_pl_p}: {(_pd_x, _cc_x, _cfd_x)!r}"
                    _pd_big, _cc_big, _cfd_big = st_mod_tb["_read_combined_probe_log"](_mk_big_res, ("p1",), max_total_bytes=4096)
                    assert _cc_big is False and _cfd_big is not None, f"_read_combined_probe_log failed to enforce max_total_bytes: {(_pd_big, _cc_big, _cfd_big)!r}"
                    _pl_part = os.path.join(_mk_td, "partial.jsonl")
                    open(_pl_part, "wb").write(b'["START","p1",""]\\n["PASS","p1",""]\\n["START","p2",""]\\n["PARTIAL')
                    _ps_part = set()
                    _pd_part, _cc_part, _cfd_part = st_mod_tb["_read_combined_probe_log"](_pl_part, ("p1", "p2", "p3"), started_out=_ps_part)
                    assert _cc_part is False and _cfd_part is not None and _pd_part == {"p1": ("PASS", "")} and _ps_part == {"p1", "p2"}, f"partial probe log lost completed/started distinction: {(_pd_part, _ps_part, _cc_part, _cfd_part)!r}"
                finally:
                    import shutil as _sh_mk
                    _sh_mk.rmtree(_mk_td, ignore_errors=True)
                # Missing trailing newline, extra whitespace, or unwritable result file must raise _ProbeFault, never PASS; unexpected INTERNAL fault in runner must raise _ProbeFault, never AssertionError.
                for _bad_pass_raw in (f"{tk_tb}:PASS", f" {tk_tb}:PASS\\n", f"{tk_tb}:PASS\\n\\n"):
                    with open(rp_tb, "w", encoding="utf-8") as _f_tb:
                        _f_tb.write(_bad_pass_raw)
                    try:
                        _verify_assert_res(0, "t_verify_assert_trunc_pass", rp_tb, tk_tb, b"", out_bytes=b"")
                        raise AssertionError(f"_verify_assert_res accepted malformed PASS result file: {_bad_pass_raw!r}")
                    except _ProbeFault:
                        pass
                p_unw = subprocess.Popen([sys.executable, "-I", "-c", _wrap_assert_script("pass", td, "UNW_TOK")], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
                try:
                    unw_out, unw_err = _communicate_inner(p_unw, 2.0, "t_assert_res_write_fail", "unwritable res hung")
                    assert p_unw.returncode == 125, f"_write_res swallowed write error instead of exiting 125: rc={p_unw.returncode}"
                    try:
                        _verify_assert_res(p_unw.returncode, "t_assert_res_write_fail", td, "UNW_TOK", unw_err, out_bytes=unw_out)
                        raise AssertionError("_verify_assert_res accepted unwritable result file")
                    except _ProbeFault:
                        pass
                finally:
                    if p_unw.poll() is None:
                        p_unw.kill()
                        p_unw.wait()
                    p_unw.stdout.close()
                    p_unw.stderr.close()
                with open(rp_tb, "w", encoding="utf-8") as _f_tb:
                    _f_tb.write(f"{tk_tb}:ENTER\\n{tk_tb}:MAIN_RC:2\\n")
                try:
                    _verify_runner_res(2, "t_verify_runner_rc2_internal", rp_tb, tk_tb, expected_rc=2, expected_fault_code="GIT", err_bytes=b"PRECHECK FAULT INTERNAL - RuntimeError\\n", out_bytes=b"")
                    raise AssertionError("_verify_runner_res accepted unexpected INTERNAL fault instead of raising _ProbeFault")
                except _ProbeFault:
                    pass
                with open(rp_tb, "w", encoding="utf-8") as _f_tb:
                    _f_tb.write(f"{tk_tb}:ENTER\\n{tk_tb}:ARMED\\n")
                _verify_runner_res(2, "t_verify_direct_exit_ok", rp_tb, tk_tb, expected_rc=2, require_enter=True, require_armed=True, require_direct_exit_rcs=(2,), allow_empty_fault=True, err_bytes=b"", out_bytes=b"")
                # R92: _verify_runner_res must validate raw lines, tags, and ordering strictly without strip() or skipping blank lines.
                for _bad_rr_name, _bad_rr_txt, _bad_rr_kw in (
                    ("leading_space_main_rc", f"{tk_tb}:ENTER\\n {tk_tb}:MAIN_RC:2\\n", {}),
                    ("trailing_space_main_rc", f"{tk_tb}:ENTER\\n{tk_tb}:MAIN_RC:2 \\n", {}),
                    ("blank_line", f"{tk_tb}:ENTER\\n\\n{tk_tb}:MAIN_RC:2\\n", {}),
                    ("cr_in_line", f"{tk_tb}:ENTER\\r\\n{tk_tb}:MAIN_RC:2\\n", {}),
                    ("unknown_tag", f"{tk_tb}:ENTER\\n{tk_tb}:BOGUS\\n{tk_tb}:MAIN_RC:2\\n", {}),
                    ("unrequired_armed", f"{tk_tb}:ENTER\\n{tk_tb}:ARMED\\n{tk_tb}:MAIN_RC:2\\n", {}),
                    ("undeclared_wd_tag", f"{tk_tb}:ENTER\\n{tk_tb}:ARMED\\n{tk_tb}:WD_PK_FAIL\\n{tk_tb}:MAIN_RC:2\\n", {"require_armed": True}),
                    ("record_after_main_rc", f"{tk_tb}:ENTER\\n{tk_tb}:MAIN_RC:2\\n{tk_tb}:ARMED\\n", {"require_armed": True}),
                    ("enter_after_armed", f"{tk_tb}:ARMED\\n{tk_tb}:ENTER\\n{tk_tb}:MAIN_RC:2\\n", {"require_armed": True}),
                    ("tag_before_armed", f"{tk_tb}:ENTER\\n{tk_tb}:WD_PK_FAIL\\n{tk_tb}:ARMED\\n{tk_tb}:MAIN_RC:2\\n", {"require_armed": True, "allowed_tags": ("WD_PK_FAIL",)}),
                ):
                    with open(rp_tb, "w", encoding="utf-8") as _f_tb:
                        _f_tb.write(_bad_rr_txt)
                    try:
                        _verify_runner_res(2, f"t_verify_runner_{_bad_rr_name}", rp_tb, tk_tb, expected_rc=2, err_bytes=b"PRECHECK FAULT GIT x ok\\n", out_bytes=b"", **_bad_rr_kw)
                        raise AssertionError(f"_verify_runner_res accepted malformed runner record ({_bad_rr_name}): {_bad_rr_txt!r}")
                    except _ProbeFault:
                        pass
                with open(rp_tb, "w", encoding="utf-8") as _f_tb:
                    _f_tb.write(f"{tk_tb}:ENTER\\n{tk_tb}:ARMED\\n{tk_tb}:WD_PK_FAIL\\n{tk_tb}:MAIN_RC:2\\n")
                _verify_runner_res(2, "t_verify_runner_allowed_tag_ok", rp_tb, tk_tb, expected_rc=2, require_enter=True, require_armed=True, allowed_tags=("WD_PK_FAIL",), err_bytes=b"PRECHECK FAULT GIT x ok\\n", out_bytes=b"")
            finally:
                _unlink_quiet(rp_tb)
            cpr_tb = st_mod_tb["_eval_combined_probe_runner"]((0, b"", b"Error in atexit:\\nTraceback (most recent call last):\\nRuntimeError: boom\\n"), True, None)
            cpr_sf = st_mod_tb["_eval_combined_probe_runner"]((0, b"", b"SELFTEST_FAULT: late error\\n"), True, None)
            assert cpr_tb[3] == "FAULT" and cpr_tb[1] is False and cpr_sf[3] == "FAULT" and cpr_sf[1] is False, f"_eval_combined_probe_runner accepted PASS despite stderr fault: tb={cpr_tb!r} sf={cpr_sf!r}"
            # _verify_runner_res and _verify_assert_res must reject unapproved exit codes (e.g. rc=124) and unexpected signals as _ProbeFault (never AssertionError).
            rp_rc, tk_rc = _make_inner_res(td, "rc124")
            try:
                with open(rp_rc, "w", encoding="utf-8") as _f_rc:
                    _f_rc.write(f"{tk_rc}:MAIN_RC:124\\n")
                try:
                    _verify_runner_res(124, "t_runner_rc124", rp_rc, tk_rc, expected_sig=signal.SIGTERM)
                    raise AssertionError("_verify_runner_res accepted unapproved rc=124 instead of raising _ProbeFault")
                except _ProbeFault:
                    pass
                try:
                    _verify_runner_res(-signal.SIGSEGV, "t_runner_sigsegv", rp_rc, tk_rc, expected_sig=signal.SIGTERM)
                    raise AssertionError("_verify_runner_res accepted unexpected -SIGSEGV instead of raising _ProbeFault")
                except _ProbeFault:
                    pass
                try:
                    _verify_assert_res(124, "t_assert_rc124", rp_rc, tk_rc)
                    raise AssertionError("_verify_assert_res accepted unapproved rc=124 instead of raising _ProbeFault")
                except _ProbeFault:
                    pass
            finally:
                _unlink_quiet(rp_rc)
        except AssertionError as _ie_u:
            inline_fails.append(str(_ie_u))
        # Outer run() must drain cleanup-phase stderr (even past the 64 KiB cap and across chunk boundaries) and classify Traceback/SELFTEST_FAULT written during SIGTERM grace before SIGKILL as FAULT (rc=125, timed_out=False), never TIMEOUT;
        # when a child writes Traceback (>64 KiB) then closes fd 1 & 2 before hanging past timeout, both outer run() and inner _communicate_inner() must preserve the buffered stderr fault diagnostic and classify as FAULT (never TIMEOUT);
        # and when a child closes stderr cleanly without fault before hanging, both must kill, reap, and return TIMEOUT without raising ValueError.
        def _run_cleanup_fault_check():
            st_mod_cf = runpy.run_path(sys.argv[7])
            assert st_mod_cf["_arm_subreaper"](), "subreaper arm failed in t_run_cleanup_fault_not_timeout"
            cf_rdy = os.path.join(td, f"cf-rdy-{os.getpid()}.ok")
            _unlink_quiet(cf_rdy)
            cf_code = (
                "import signal, sys, time\\n"
                "def _on_term(s, f):\\n"
                "    sys.stderr.buffer.write(b'x' * 70000 + b'Traceback (most recent call last):' + bytes([10]) + b'RuntimeError: late cleanup crash' + bytes([10]))\\n"
                "    sys.stderr.buffer.flush()\\n"
                "signal.signal(signal.SIGTERM, _on_term)\\n"
                f"with open({cf_rdy!r}, 'w', encoding='ascii') as _f: _f.write('R')\\n"
                "time.sleep(10)\\n"
            )
            orig_cf_popen = st_mod_cf["subprocess"].Popen
            def _make_ready_popen(rdy_path):
                def _wrapped_popen(*a, **kw):
                    p_tmp = orig_cf_popen(*a, **kw)
                    w_end = time.monotonic() + 2.0
                    while time.monotonic() < w_end:
                        if os.path.exists(rdy_path) or p_tmp.poll() is not None:
                            break
                        time.sleep(0.005)
                    return p_tmp
                return _wrapped_popen
            st_mod_cf["subprocess"].Popen = _make_ready_popen(cf_rdy)
            try:
                got_cf = st_mod_cf["run"]("-", [], py=("-c", cf_code), timeout=0.1, grace_sec=0.25)
            finally:
                st_mod_cf["subprocess"].Popen = orig_cf_popen
                _unlink_quiet(cf_rdy)
            assert got_cf[0] == 125 and not getattr(got_cf, "timed_out", False), f"cleanup-phase Traceback past 64 KiB misclassified as TIMEOUT: rc={got_cf[0]} to={getattr(got_cf, 'timed_out', None)} err={got_cf[2][:256]!r}"
            assert b"Traceback (most recent call last):" in got_cf[2] or b"SELFTEST_FAULT:" in got_cf[2], f"cleanup-phase fault marker missing from run() stderr: {got_cf[2][:256]!r}"
            wch_rdy = os.path.join(td, f"wch-rdy-{os.getpid()}.ok")
            _unlink_quiet(wch_rdy)
            wch_code = (
                "import os, sys, time\\n"
                f"with open({wch_rdy!r}, 'w', encoding='ascii') as _f: _f.write('R')\\n"
                "sys.stderr.buffer.write(b'y' * 70000 + b'Traceback (most recent call last):' + bytes([10]) + b'RuntimeError: pre-close crash' + bytes([10]))\\n"
                "sys.stderr.buffer.flush()\\n"
                "os.close(1)\\n"
                "os.close(2)\\n"
                "time.sleep(10)\\n"
            )
            st_mod_cf["subprocess"].Popen = _make_ready_popen(wch_rdy)
            try:
                got_wch = st_mod_cf["run"]("-", [], py=("-c", wch_code), timeout=0.25, grace_sec=0.1)
            finally:
                st_mod_cf["subprocess"].Popen = orig_cf_popen
                _unlink_quiet(wch_rdy)
            assert got_wch[0] == 125 and not getattr(got_wch, "timed_out", False), f"write+close+hang Traceback misclassified as TIMEOUT in run(): rc={got_wch[0]} to={getattr(got_wch, 'timed_out', None)} err={got_wch[2][:256]!r}"
            assert b"Traceback (most recent call last):" in got_wch[2] or b"SELFTEST_FAULT:" in got_wch[2], f"write+close+hang fault marker missing from run() stderr: {got_wch[2][:256]!r}"
            _unlink_quiet(wch_rdy)
            p_wch = subprocess.Popen([sys.executable, "-I", "-c", wch_code], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            try:
                w_end_in = time.monotonic() + 2.0
                while time.monotonic() < w_end_in:
                    if os.path.exists(wch_rdy) or p_wch.poll() is not None:
                        break
                    time.sleep(0.005)
                try:
                    _communicate_inner(p_wch, 0.25, "t_inner_write_close_hang", "unexpected inner timeout on write+close+hang")
                    raise AssertionError("_communicate_inner returned instead of raising _ProbeFault on write+close+hang")
                except _ProbeFault:
                    pass
            finally:
                if p_wch.poll() is None:
                    p_wch.kill()
                    p_wch.wait()
                p_wch.stdout.close()
                p_wch.stderr.close()
                _unlink_quiet(wch_rdy)
            closed_err_code = "import os, time\\nos.close(2)\\ntime.sleep(10)\\n"
            got_ce = st_mod_cf["run"]("-", [], py=("-c", closed_err_code), timeout=0.1, grace_sec=0.1)
            assert got_ce[0] == 124 and getattr(got_ce, "timed_out", False), f"closed-stderr timeout did not cleanly return TIMEOUT: rc={got_ce[0]} to={getattr(got_ce, 'timed_out', None)} err={got_ce[2]!r}"
            p_ce = subprocess.Popen([sys.executable, "-I", "-c", closed_err_code], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            try:
                try:
                    _communicate_inner(p_ce, 0.1, "t_inner_closed_stderr", "closed stderr inner timeout")
                    raise AssertionError("_communicate_inner did not raise _ProbeTimeout on closed-stderr hang")
                except _ProbeTimeout:
                    pass
            finally:
                if p_ce.poll() is None:
                    p_ce.kill()
                    p_ce.wait()
                p_ce.stdout.close()
                p_ce.stderr.close()
            # R98: Timeout cleanup must share the pre-timeout stderr retention cap and judge fault markers strictly via the continuous raw-stream scanner:
            # (a) Outer run(): 1016*'x' + 'SELFTEST' + 64*'y' (exceeding max_err=1024) before timeout + '_FAULT: spliced_fake' + LF during SIGTERM grace must NOT splice across dropped bytes -> stays TIMEOUT (rc=124, len(stderr)==1024);
            # (b) Outer run() positive control: 1016*'x' + 'SELFTEST' (no gap) before timeout + '_FAULT: real_split' + LF during SIGTERM grace MUST be caught by err_scan -> FAULT (rc=125);
            # (c) Inner _communicate_inner(): same shared-cap false-splice negative (_ProbeTimeout) and contiguous cross-phase split positive control (_ProbeFault).
            st_g_cf = st_mod_cf["run"].__globals__
            orig_cb_cf = st_g_cf["_communicate_bounded"]
            sp_rdy = os.path.join(td, f"sp-err-rdy-{os.getpid()}.ok")
            st_g_cf["_communicate_bounded"] = lambda proc, to, **kw: orig_cb_cf(proc, to, max_err=1024, **kw)
            st_mod_cf["subprocess"].Popen = _make_ready_popen(sp_rdy)
            try:
                for _sp_tag, _gap_bytes, _want_fault_sp in (("false_splice", b"y" * 64, False), ("real_split", b"", True)):
                    _unlink_quiet(sp_rdy)
                    _pre_err = b"x" * (1024 - 8) + b"SELFTEST" + _gap_bytes
                    _sp_code = (
                        "import signal, sys, time\\n"
                        "def _on_term(_s, _f):\\n"
                        f"    sys.stderr.buffer.write(b'_FAULT: {_sp_tag}' + bytes([10]))\\n"
                        "    sys.stderr.buffer.flush()\\n"
                        "signal.signal(signal.SIGTERM, _on_term)\\n"
                        f"sys.stderr.buffer.write({_pre_err!r})\\n"
                        "sys.stderr.buffer.flush()\\n"
                        f"with open({sp_rdy!r}, 'w', encoding='ascii') as _f: _f.write('R')\\n"
                        "time.sleep(10)\\n"
                    )
                    got_sp = st_mod_cf["run"]("-", [], py=("-c", _sp_code), timeout=0.15, grace_sec=0.25)
                    if _want_fault_sp:
                        assert got_sp[0] == 125 and not getattr(got_sp, "timed_out", False) and b"SELFTEST_FAULT:" in got_sp[2], f"outer contiguous cross-phase split masked as TIMEOUT: rc={got_sp[0]} to={getattr(got_sp, 'timed_out', None)} err={got_sp[2][:256]!r}"
                    else:
                        assert got_sp[0] == 124 and getattr(got_sp, "timed_out", False) is True, f"outer dropped-byte stderr splice misclassified TIMEOUT as FAULT: rc={got_sp[0]} to={getattr(got_sp, 'timed_out', None)} err={got_sp[2][-128:]!r}"
                        assert len(got_sp[2]) == 1024 and b"SELFTEST_FAULT:" not in got_sp[2], f"outer cleanup exceeded shared stderr retention cap or spliced marker: len={len(got_sp[2])} tail={got_sp[2][-64:]!r}"
            finally:
                st_g_cf["_communicate_bounded"] = orig_cb_cf
                st_mod_cf["subprocess"].Popen = orig_cf_popen
                _unlink_quiet(sp_rdy)
            orig_cbi_cf = globals()["_communicate_bounded_inner"]
            for _in_tag, _scan_tail, _want_fault_in in (
                ("false_splice", b"y" * _INNER_FAULT_OVERLAP, False),
                ("real_split", b"x" * (_INNER_FAULT_OVERLAP - 8) + b"SELFTEST", True),
            ):
                _in_pre_err = b"x" * (1024 - 8) + b"SELFTEST"
                def _sim_inner_err_cap(proc, to, _tail=_scan_tail, _pre=_in_pre_err, **kw):
                    raise _BoundedInnerTimeout(b"", _pre, [_tail, False], out_truncated=False, io_fault=False, err_proto=_InnerStderrProtocolScanner(), out_kept=0, max_out=4 * 1024 * 1024, err_kept=1024, max_err=1024)
                _in_late_code = f"import sys, time\\nsys.stderr.buffer.write(b'_FAULT: {_in_tag}' + bytes([10]))\\nsys.stderr.buffer.flush()\\ntime.sleep(10)\\n"
                p_in_sp = subprocess.Popen([sys.executable, "-I", "-c", _in_late_code], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
                globals()["_communicate_bounded_inner"] = _sim_inner_err_cap
                try:
                    rd_in_sp, _, _ = _pselect.select([p_in_sp.stderr.fileno()], [], [], 3.0)
                    assert rd_in_sp, f"inner {_in_tag} child failed to emit late stderr before timeout"
                    try:
                        _communicate_inner(p_in_sp, 0.1, f"t_inner_err_cap_{_in_tag}", f"inner {_in_tag} timeout")
                        raise AssertionError(f"_communicate_inner unexpectedly returned on {_in_tag}")
                    except _ProbeFault:
                        if not _want_fault_in:
                            raise AssertionError("inner dropped-byte stderr splice misclassified TIMEOUT as _ProbeFault")
                    except _ProbeTimeout:
                        if _want_fault_in:
                            raise AssertionError("inner contiguous cross-phase stderr split masked as _ProbeTimeout")
                finally:
                    globals()["_communicate_bounded_inner"] = orig_cbi_cf
                    if p_in_sp.poll() is None:
                        p_in_sp.kill()
                        p_in_sp.wait()
                    p_in_sp.stdout.close()
                    p_in_sp.stderr.close()
        _run_forked_probe("t_run_cleanup_fault_not_timeout", _run_cleanup_fault_check, limit=8.0, log_path=sub_log)
        # Bounded stdout capture must pass exact cap without truncation and immediately flag a final chunk crossing cap by 1 byte in both outer and inner communicators.
        def _stdout_cap_boundary_check():
            st_mod_sc = runpy.run_path(sys.argv[7])
            for n_bytes, want_trunc in ((1024, False), (1025, True)):
                code_sc = f"import sys\\nsys.stdout.buffer.write(b'A' * {n_bytes})\\nsys.stdout.buffer.flush()\\n"
                p_o = subprocess.Popen([sys.executable, "-I", "-c", code_sc], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
                try:
                    ob, eb, _ = st_mod_sc["_communicate_bounded"](p_o, 2.0, max_out=1024)
                    assert len(ob) == 1024, f"outer max_out len mismatch for {n_bytes}: {len(ob)}"
                    has_sf = b"SELFTEST_FAULT: stdout exceeded bounded capture cap" in eb
                    assert has_sf is want_trunc, f"outer truncation flag wrong for {n_bytes} (want={want_trunc}): err={eb!r}"
                finally:
                    if p_o.poll() is None:
                        p_o.kill()
                        p_o.wait()
                    p_o.stdout.close()
                    p_o.stderr.close()
                p_i = subprocess.Popen([sys.executable, "-I", "-c", code_sc], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
                try:
                    ob_i, eb_i = _communicate_bounded_inner(p_i, 2.0, max_out=1024)
                    assert len(ob_i) == 1024, f"inner max_out len mismatch for {n_bytes}: {len(ob_i)}"
                    has_sfi = b"SELFTEST_FAULT: stdout exceeded bounded capture cap" in eb_i
                    assert has_sfi is want_trunc, f"inner truncation flag wrong for {n_bytes} (want={want_trunc}): err={eb_i!r}"
                finally:
                    if p_i.poll() is None:
                        p_i.kill()
                        p_i.wait()
                    p_i.stdout.close()
                    p_i.stderr.close()
            # Cleanup-phase stdout truncation (outer run() during SIGTERM grace, and inner _communicate_inner() after kill): must classify as FAULT, never TIMEOUT.
            assert st_mod_sc["_arm_subreaper"](), "subreaper arm failed in t_stdout_cap_exact_and_plus1"
            st_g_sc = st_mod_sc["run"].__globals__
            orig_cb_sc = st_g_sc["_communicate_bounded"]
            sc_rdy = os.path.join(td, f"sc-rdy-{os.getpid()}.ok")
            _unlink_quiet(sc_rdy)
            grace_out_code = (
                "import signal, sys, time\\n"
                "def _on_term(_s, _f):\\n"
                "    sys.stdout.buffer.write(b'Z' * 1500)\\n"
                "    sys.stdout.buffer.flush()\\n"
                "signal.signal(signal.SIGTERM, _on_term)\\n"
                f"with open({sc_rdy!r}, 'w', encoding='ascii') as _f: _f.write('R')\\n"
                "time.sleep(10)\\n"
            )
            orig_popen_sc = st_mod_sc["subprocess"].Popen
            def _sc_ready_popen(*a, **kw):
                p_tmp = orig_popen_sc(*a, **kw)
                w_end = time.monotonic() + 3.0
                while time.monotonic() < w_end:
                    if os.path.exists(sc_rdy) or p_tmp.poll() is not None:
                        break
                    time.sleep(0.005)
                assert os.path.exists(sc_rdy), "cleanup stdout truncation child did not arm SIGTERM"
                return p_tmp
            st_g_sc["_communicate_bounded"] = lambda proc, to, **kw: orig_cb_sc(proc, to, max_out=1024, **kw)
            st_mod_sc["subprocess"].Popen = _sc_ready_popen
            try:
                got_sc_to = st_mod_sc["run"]("-", [], py=("-c", grace_out_code), timeout=0.1, grace_sec=0.25)
            finally:
                st_g_sc["_communicate_bounded"] = orig_cb_sc
                st_mod_sc["subprocess"].Popen = orig_popen_sc
                _unlink_quiet(sc_rdy)
            assert got_sc_to[0] == 125 and not getattr(got_sc_to, "timed_out", False) and b"SELFTEST_FAULT: stdout exceeded bounded capture cap" in got_sc_to[2], f"cleanup-phase outer stdout truncation masked as TIMEOUT: rc={got_sc_to[0]} to={getattr(got_sc_to, 'timed_out', None)} err={got_sc_to[2][:256]!r}"
            # Inner _communicate_inner() with valid protocol stdout reaching exact cap then crossing max_out on cleanup drain must raise _ProbeFault specifically via out_trunc=True (with out_bad=False), never _ProbeTimeout.
            _valid_red_64 = b"PRECHECK RED PATH_SCOPE x " + (b"a" * 37) + bytes([10])
            assert len(_valid_red_64) == 64
            _valid_red_1024 = _valid_red_64 * 16
            orig_cbi_sc = globals()["_communicate_bounded_inner"]
            def _sim_inner_cleanup_out_trunc(proc, to, **kw):
                raise _BoundedInnerTimeout(_valid_red_1024, b"", [b"", False], out_truncated=False, io_fault=False, err_proto=_InnerStderrProtocolScanner(), out_kept=1024, max_out=1024)
            p_io_tr = subprocess.Popen([sys.executable, "-I", "-c", f"import sys, time\\nsys.stdout.buffer.write({_valid_red_64!r}); sys.stdout.buffer.flush(); time.sleep(10)\\n"], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            globals()["_communicate_bounded_inner"] = _sim_inner_cleanup_out_trunc
            try:
                rd_tr, _, _ = _pselect.select([p_io_tr.stdout.fileno()], [], [], 3.0)
                assert rd_tr, "inner cleanup stdout truncation child failed to produce stdout before timeout"
                try:
                    _communicate_inner(p_io_tr, 0.1, "t_inner_cleanup_out_trunc", "unexpected inner timeout on cleanup stdout cap")
                    raise AssertionError("_communicate_inner returned instead of raising _ProbeFault on cleanup stdout truncation")
                except _ProbeFault as _pf_tr:
                    assert "out_trunc=True" in str(_pf_tr) and "out_bad=False" in str(_pf_tr), f"cleanup stdout truncation did not trigger out_trunc=True cleanly: {_pf_tr}"
            finally:
                globals()["_communicate_bounded_inner"] = orig_cbi_sc
                if p_io_tr.poll() is None:
                    p_io_tr.kill()
                    p_io_tr.wait()
                p_io_tr.stdout.close()
                p_io_tr.stderr.close()
        _run_forked_probe("t_stdout_cap_exact_and_plus1", _stdout_cap_boundary_check, limit=5.0, log_path=sub_log)
        # Full-stream stderr PRECHECK protocol validation must catch protocol violations past the 64 KiB retained display cap (and accept valid rc=2 FAULT past 64 KiB).
        def _stderr_precheck_past_64k_check():
            st_mod_sp = runpy.run_path(sys.argv[7])
            assert st_mod_sp["_arm_subreaper"](), "subreaper arm failed in t_stderr_precheck_past_64k"
            green_ln = b"PRECHECK GREEN OK " + want + b" role=proof\\n"
            # (a) rc=0 + valid GREEN + 70 KiB warnings + late PRECHECK FAULT past 64 KiB -> MUST be rejected (codes() -> None).
            c_a = (
                f"import sys\\nsys.stdout.buffer.write({green_ln!r})\\nsys.stdout.buffer.flush()\\n"
                "sys.stderr.buffer.write((b'warn' + bytes([10])) * 14000 + b'PRECHECK FAULT GIT obj late' + bytes([10]))\\nsys.stderr.buffer.flush()\\n"
            )
            got_a = st_mod_sp["run"]("-", [], py=("-c", c_a), timeout=3.0)
            assert got_a[0] == 0 and st_mod_sp["codes"](got_a[0], got_a[1], got_a[2], err_proto=got_a.err_proto) is None and not st_mod_sp["_is_valid_cli_protocol"](got_a), f"late PRECHECK FAULT on rc=0 escaped validation: proto={got_a.err_proto!r}"
            # (b) rc=0 + valid GREEN + 70 KiB warnings + malformed PRECHECK line past 64 KiB -> MUST be rejected.
            c_b = (
                f"import sys\\nsys.stdout.buffer.write({green_ln!r})\\nsys.stdout.buffer.flush()\\n"
                "sys.stderr.buffer.write((b'warn' + bytes([10])) * 14000 + b'PRECHECK BROKEN')\\nsys.stderr.buffer.flush()\\n"
            )
            got_b = st_mod_sp["run"]("-", [], py=("-c", c_b), timeout=3.0)
            assert got_b[0] == 0 and st_mod_sp["codes"](got_b[0], got_b[1], got_b[2], err_proto=got_b.err_proto) is None, f"late malformed PRECHECK on rc=0 escaped validation: proto={got_b.err_proto!r}"
            # (c) rc=2 + empty stdout + 70 KiB warnings + valid PRECHECK FAULT GIT past 64 KiB -> MUST succeed with (set(), 'GIT').
            c_c = (
                "import sys\\nsys.stderr.buffer.write((b'warn' + bytes([10])) * 14000 + b'PRECHECK FAULT GIT obj late' + bytes([10]))\\n"
                "sys.stderr.buffer.flush()\\nraise SystemExit(2)\\n"
            )
            got_c = st_mod_sp["run"]("-", [], py=("-c", c_c), timeout=3.0)
            assert got_c[0] == 2 and st_mod_sp["codes"](got_c[0], got_c[1], got_c[2], err_proto=got_c.err_proto) == (set(), "GIT") and st_mod_sp["_is_valid_cli_protocol"](got_c), f"valid late PRECHECK FAULT on rc=2 rejected: proto={got_c.err_proto!r}"
            # (d) rc=2 + 70 KiB warnings + TWO PRECHECK FAULT lines past 64 KiB -> MUST be rejected.
            c_d = (
                "import sys\\nsys.stderr.buffer.write((b'warn' + bytes([10])) * 14000 + b'PRECHECK FAULT GIT a m' + bytes([10]) + b'PRECHECK FAULT GIT b m' + bytes([10]))\\n"
                "sys.stderr.buffer.flush()\\nraise SystemExit(2)\\n"
            )
            got_d = st_mod_sp["run"]("-", [], py=("-c", c_d), timeout=3.0)
            assert got_d[0] == 2 and st_mod_sp["codes"](got_d[0], got_d[1], got_d[2], err_proto=got_d.err_proto) is None, f"duplicate late PRECHECK FAULT on rc=2 escaped validation: proto={got_d.err_proto!r}"
            # (e) 1-byte chunk parity check between _StderrProtocolScanner and codes() across LF, CRLF, lone CR, EOF without LF, bare backslash, non-canonical escape, and invalid UTF-8 detail.
            for sample in (
                b"ok\\r\\nPRECHECK FAULT GIT a m\\r\\n",
                b"ok\\rPRECHECK FAULT GIT a m\\rnext\\n",
                b"PRECHECK FAULT GIT a m",
                b"xPRECHECK FAULT GIT a m\\nPRECHECK FAULT BASE_FORM b n\\n",
                b"PRECHECK FAULT GIT foo\\\\bar m\\n",
                b"PRECHECK FAULT GIT \\\\x41 m\\n",
                b"PRECHECK FAULT GIT x \\xff\\n",
            ):
                sc = st_mod_sp["_StderrProtocolScanner"]()
                for idx in range(len(sample)):
                    sc.feed(sample[idx:idx + 1])
                sc.finish()
                for rcv in (0, 2):
                    out_s = green_ln if rcv == 0 else b""
                    assert st_mod_sp["codes"](rcv, out_s, sample, err_proto=sc.summary()) == st_mod_sp["codes"](rcv, out_s, sample), f"scanner parity mismatch for rc={rcv} sample={sample!r} proto={sc.summary()!r}"
            # (f) PRECHECK protocol record length cap (MAX_RECORD_BYTES = 4096 bytes including LF): exact 4096 accepted, 4097 rejected on both stderr (streaming past 64 KiB and direct) and stdout.
            pf_prefix = b"PRECHECK FAULT GIT a "
            pf_4096 = pf_prefix + b"m" * (4096 - len(pf_prefix) - 1) + b"\\n"
            pf_4097 = pf_prefix + b"m" * (4097 - len(pf_prefix) - 1) + b"\\n"
            assert len(pf_4096) == 4096 and len(pf_4097) == 4097
            c_4096 = f"import sys\\nsys.stderr.buffer.write((b'warn' + bytes([10])) * 14000 + {pf_4096!r})\\nsys.stderr.buffer.flush()\\nraise SystemExit(2)\\n"
            got_4096 = st_mod_sp["run"]("-", [], py=("-c", c_4096), timeout=3.0)
            assert got_4096[0] == 2 and st_mod_sp["codes"](got_4096[0], got_4096[1], got_4096[2], err_proto=got_4096.err_proto) == (set(), "GIT"), f"exact 4096-byte PRECHECK FAULT rejected: proto={got_4096.err_proto!r}"
            c_4097 = f"import sys\\nsys.stderr.buffer.write((b'warn' + bytes([10])) * 14000 + {pf_4097!r})\\nsys.stderr.buffer.flush()\\nraise SystemExit(2)\\n"
            got_4097 = st_mod_sp["run"]("-", [], py=("-c", c_4097), timeout=3.0)
            assert got_4097[0] == 2 and st_mod_sp["codes"](got_4097[0], got_4097[1], got_4097[2], err_proto=got_4097.err_proto) is None, f"4097-byte PRECHECK FAULT past 64 KiB escaped cap: proto={got_4097.err_proto!r}"
            assert st_mod_sp["codes"](2, b"", pf_4096) == (set(), "GIT") and st_mod_sp["codes"](2, b"", pf_4097) is None, "direct codes() failed 4096/4097 stderr record length check"
            pr_prefix = b"PRECHECK RED PATH_SCOPE x "
            pr_4096 = pr_prefix + b"m" * (4096 - len(pr_prefix) - 1) + b"\\n"
            pr_4097 = pr_prefix + b"m" * (4097 - len(pr_prefix) - 1) + b"\\n"
            assert st_mod_sp["codes"](1, pr_4096, b"") == ({"PATH_SCOPE"}, None) and st_mod_sp["codes"](1, pr_4097, b"") is None, "direct codes() failed 4096/4097 stdout record length check"
            # (g)-(i) Malformed or single valid PRECHECK FAULT past 64 KiB followed by hang must classify as FAULT (never TIMEOUT) in both outer run() and inner _communicate_inner(), preserving err_proto.
            sp_rdy = os.path.join(td, f"sp-rdy-{os.getpid()}.ok")
            orig_sp_popen = st_mod_sp["subprocess"].Popen
            def _sp_ready_popen(*a, **kw):
                p_tmp = orig_sp_popen(*a, **kw)
                w_end = time.monotonic() + 3.0
                while time.monotonic() < w_end:
                    if os.path.exists(sp_rdy) or p_tmp.poll() is not None:
                        break
                    time.sleep(0.005)
                assert os.path.exists(sp_rdy), "t_stderr_precheck_past_64k child did not reach ready marker"
                return p_tmp
            c_mft = (
                "import sys, time\\n"
                f"with open({sp_rdy!r}, 'w', encoding='ascii') as _f: _f.write('R')\\n"
                "sys.stderr.buffer.write((b'warn' + bytes([10])) * 14000 + b'PRECHECK BROKEN' + bytes([10]))\\n"
                "sys.stderr.buffer.flush()\\n"
                "time.sleep(10)\\n"
            )
            c_vft = (
                "import sys, time\\n"
                f"with open({sp_rdy!r}, 'w', encoding='ascii') as _f: _f.write('R')\\n"
                "sys.stderr.buffer.write((b'warn' + bytes([10])) * 14000 + b'PRECHECK FAULT GIT obj late' + bytes([10]))\\n"
                "sys.stderr.buffer.flush()\\n"
                "time.sleep(10)\\n"
            )
            st_mod_sp["subprocess"].Popen = _sp_ready_popen
            try:
                _unlink_quiet(sp_rdy)
                got_mft = st_mod_sp["run"]("-", [], py=("-c", c_mft), timeout=0.25, grace_sec=0.1)
                _unlink_quiet(sp_rdy)
                got_vft = st_mod_sp["run"]("-", [], py=("-c", c_vft), timeout=0.25, grace_sec=0.1)
            finally:
                st_mod_sp["subprocess"].Popen = orig_sp_popen
                _unlink_quiet(sp_rdy)
            assert got_mft[0] == 125 and not getattr(got_mft, "timed_out", False) and b"SELFTEST_FAULT: malformed PRECHECK record" in got_mft[2], f"malformed PRECHECK before timeout masked as TIMEOUT: rc={got_mft[0]} to={getattr(got_mft, 'timed_out', None)} err={got_mft[2][:256]!r}"
            ep_mft = getattr(got_mft, "err_proto", None)
            assert ep_mft is not None and ep_mft[0] > 65536 and ep_mft[1:] == (0, None, True), f"malformed PRECHECK timeout dropped err_proto: {ep_mft!r}"
            assert got_vft[0] == 125 and not getattr(got_vft, "timed_out", False) and b"SELFTEST_FAULT: PRECHECK FAULT emitted on stderr before timeout" in got_vft[2], f"valid PRECHECK FAULT before timeout masked as TIMEOUT: rc={got_vft[0]} to={getattr(got_vft, 'timed_out', None)} err={got_vft[2][:256]!r}"
            ep_vft = getattr(got_vft, "err_proto", None)
            assert ep_vft is not None and ep_vft[0] > 65536 and ep_vft[1:] == (1, "GIT", False), f"valid PRECHECK FAULT timeout dropped err_proto: {ep_vft!r}"
            vft_rec = []
            st_mod_sp["_record_cli_result"](vft_rec, "c1", False, got_vft)
            assert st_mod_sp["evaluate_mutant_result"](("c1",), ("c1",), *st_mod_sp["_classify_results"](vft_rec))[0] == "FAULT", f"valid PRECHECK FAULT before timeout counted as KILLED under allowed_timeouts: {vft_rec!r}"
            got_cto = st_mod_sp["run"]("-", [], py=("-c", "import time\\ntime.sleep(10)\\n"), timeout=0.1, grace_sec=0.1)
            assert got_cto[0] == 124 and getattr(got_cto, "timed_out", False) is True and getattr(got_cto, "err_proto", None) == (0, 0, None, False), f"clean timeout did not preserve clean err_proto: rc={got_cto[0]} to={getattr(got_cto, 'timed_out', None)} proto={getattr(got_cto, 'err_proto', None)!r}"
            # (i) Inner _communicate_inner() must reuse the same stderr PRECHECK protocol scanner and raise _ProbeFault (never _ProbeTimeout) on valid or malformed PRECHECK FAULT past 64 KiB before hang.
            for tag_in, code_in in (("valid_fault", c_vft), ("malformed_fault", c_mft)):
                _unlink_quiet(sp_rdy)
                p_in_p = subprocess.Popen([sys.executable, "-I", "-c", code_in], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
                try:
                    w_end_sp = time.monotonic() + 3.0
                    while time.monotonic() < w_end_sp:
                        if os.path.exists(sp_rdy) or p_in_p.poll() is not None:
                            break
                        time.sleep(0.005)
                    assert os.path.exists(sp_rdy), f"inner {tag_in} child did not reach ready marker"
                    try:
                        _communicate_inner(p_in_p, 0.25, f"t_inner_precheck_{tag_in}", f"inner {tag_in} masked as timeout")
                        raise AssertionError(f"_communicate_inner returned instead of raising _ProbeFault on {tag_in}")
                    except _ProbeFault:
                        pass
                finally:
                    _unlink_quiet(sp_rdy)
                    if p_in_p.poll() is None:
                        p_in_p.kill()
                        p_in_p.wait()
                    p_in_p.stdout.close()
                    p_in_p.stderr.close()
            # (j) Non-timeout inner _communicate_inner() must preserve full-stream err_proto past 64 KiB for _verify_runner_res:
            # - expected_sig=SIGTERM + >64 KiB + late PRECHECK FAULT -> _ProbeFault (contradictory protocol violation, never PASS or AssertionError);
            # - expected_rc=2 + >64 KiB + duplicate PRECHECK FAULT or malformed PRECHECK -> _ProbeFault (never PASS);
            # - expected_rc=2 + >64 KiB + single valid PRECHECK FAULT GIT -> PASS.
            rp_nt, tk_nt = _make_inner_res(td, "nt_proto")
            try:
                with open(rp_nt, "w", encoding="utf-8") as _f_nt:
                    _f_nt.write(f"{tk_nt}:ENTER\\n")
                c_sig_fault = (
                    "import os, signal, sys\\n"
                    "signal.signal(signal.SIGTERM, signal.SIG_DFL)\\n"
                    "sys.stderr.buffer.write((b'warn' + bytes([10])) * 14000 + b'PRECHECK FAULT GIT obj late' + bytes([10]))\\n"
                    "sys.stderr.buffer.flush()\\n"
                    "os.kill(os.getpid(), signal.SIGTERM)\\n"
                )
                p_sf = subprocess.Popen([sys.executable, "-I", "-c", c_sig_fault], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
                try:
                    out_sf, err_sf = _communicate_inner(p_sf, 3.0, "t_inner_nontimeout_sig_fault", "nontimeout sig fault hung")
                    ep_sf = getattr(err_sf, "err_proto", None)
                    assert ep_sf is not None and ep_sf[0] > 65536 and ep_sf[1:] == (1, "GIT", False), f"non-timeout inner capture dropped err_proto: {ep_sf!r}"
                    try:
                        _verify_runner_res(p_sf.returncode, "t_inner_nontimeout_sig_fault", rp_nt, tk_nt, expected_sig=signal.SIGTERM, require_enter=True, err_bytes=err_sf, out_bytes=out_sf)
                        raise AssertionError("_verify_runner_res accepted contradictory late PRECHECK FAULT on SIGTERM")
                    except _ProbeFault as _pf_sf:
                        assert "contradictory PRECHECK FAULT" in str(_pf_sf), f"unexpected _ProbeFault: {_pf_sf}"
                finally:
                    if p_sf.poll() is None:
                        p_sf.kill()
                        p_sf.wait()
                    p_sf.stdout.close()
                    p_sf.stderr.close()
                with open(rp_nt, "w", encoding="utf-8") as _f_nt:
                    _f_nt.write(f"{tk_nt}:ENTER\\n{tk_nt}:MAIN_RC:2\\n")
                for tag_rc2, tail_b, want_exc in (
                    ("dup_fault", b"PRECHECK FAULT GIT a m\\nPRECHECK FAULT GIT b m\\n", _ProbeFault),
                    ("bad_precheck", b"PRECHECK BROKEN\\n", _ProbeFault),
                    ("single_git", b"PRECHECK FAULT GIT obj late\\n", None),
                ):
                    c_rc2 = f"import sys\\nsys.stderr.buffer.write((b'warn' + bytes([10])) * 14000 + {tail_b!r})\\nsys.stderr.buffer.flush()\\nraise SystemExit(2)\\n"
                    p_r2 = subprocess.Popen([sys.executable, "-I", "-c", c_rc2], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
                    try:
                        out_r2, err_r2 = _communicate_inner(p_r2, 3.0, f"t_inner_nontimeout_{tag_rc2}", f"nontimeout {tag_rc2} hung")
                        if want_exc is not None:
                            try:
                                _verify_runner_res(p_r2.returncode, f"t_inner_nontimeout_{tag_rc2}", rp_nt, tk_nt, expected_rc=2, expected_fault_code="GIT", err_bytes=err_r2, out_bytes=out_r2)
                                raise AssertionError(f"_verify_runner_res accepted {tag_rc2} past 64 KiB on rc=2")
                            except want_exc:
                                pass
                        else:
                            _verify_runner_res(p_r2.returncode, f"t_inner_nontimeout_{tag_rc2}", rp_nt, tk_nt, expected_rc=2, expected_fault_code="GIT", err_bytes=err_r2, out_bytes=out_r2)
                    finally:
                        if p_r2.poll() is None:
                            p_r2.kill()
                            p_r2.wait()
                        p_r2.stdout.close()
                        p_r2.stderr.close()
            finally:
                _unlink_quiet(rp_nt)
            # (k) Misplaced PRECHECK FAULT or terminal PRECHECK GREEN on stdout before timeout must classify as FAULT (never TIMEOUT) in both outer run() and inner _communicate_inner(); valid RED before hang remains TIMEOUT.
            for tag_so, out_payload, expect_fault in (
                ("fault_on_stdout", b"PRECHECK FAULT GIT obj wrong_stream\\n", True),
                ("green_on_stdout", green_ln, True),
                ("valid_red_on_stdout", b"PRECHECK RED PATH_SCOPE x bad\\n", False),
            ):
                so_rdy = os.path.join(td, f"so-rdy-{tag_so}-{os.getpid()}.ok")
                _unlink_quiet(so_rdy)
                c_so = (
                    "import sys, time\\n"
                    f"sys.stdout.buffer.write({out_payload!r})\\n"
                    "sys.stdout.buffer.flush()\\n"
                    f"with open({so_rdy!r}, 'w', encoding='ascii') as _f: _f.write('R')\\n"
                    "time.sleep(10)\\n"
                )
                orig_po_so = st_mod_sp["subprocess"].Popen
                def _so_ready_popen(*a, _orig=orig_po_so, _rdy=so_rdy, **kw):
                    pt = _orig(*a, **kw)
                    we = time.monotonic() + 3.0
                    while time.monotonic() < we:
                        if os.path.exists(_rdy) or pt.poll() is not None:
                            break
                        time.sleep(0.005)
                    assert os.path.exists(_rdy), f"stdout timeout child {tag_so} not ready"
                    return pt
                st_mod_sp["subprocess"].Popen = _so_ready_popen
                try:
                    got_so = st_mod_sp["run"]("-", [], py=("-c", c_so), timeout=0.1, grace_sec=0.25)
                finally:
                    st_mod_sp["subprocess"].Popen = orig_po_so
                    _unlink_quiet(so_rdy)
                if expect_fault:
                    assert got_so[0] == 125 and not getattr(got_so, "timed_out", False) and b"SELFTEST_FAULT: malformed or misplaced PRECHECK record on stdout before timeout" in got_so[2], f"{tag_so} masked as TIMEOUT in run(): rc={got_so[0]} to={getattr(got_so, 'timed_out', None)} err={got_so[2][:256]!r}"
                else:
                    assert got_so[0] == 124 and getattr(got_so, "timed_out", False) is True, f"{tag_so} should remain TIMEOUT in run(): rc={got_so[0]} to={getattr(got_so, 'timed_out', None)} err={got_so[2][:256]!r}"
            so_in_rdy = os.path.join(td, f"so-in-rdy-{os.getpid()}.ok")
            _unlink_quiet(so_in_rdy)
            c_so_in = (
                "import sys, time\\n"
                "sys.stdout.buffer.write(b'PRECHECK FAULT GIT obj wrong_stream' + bytes([10]))\\n"
                "sys.stdout.buffer.flush()\\n"
                f"with open({so_in_rdy!r}, 'w', encoding='ascii') as _f: _f.write('R')\\n"
                "time.sleep(10)\\n"
            )
            p_soi = subprocess.Popen([sys.executable, "-I", "-c", c_so_in], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            try:
                we_soi = time.monotonic() + 3.0
                while time.monotonic() < we_soi:
                    if os.path.exists(so_in_rdy) or p_soi.poll() is not None:
                        break
                    time.sleep(0.005)
                assert os.path.exists(so_in_rdy), "inner stdout-fault child not ready"
                try:
                    _communicate_inner(p_soi, 0.15, "t_inner_fault_on_stdout_timeout", "unexpected inner timeout on stdout fault")
                    raise AssertionError("_communicate_inner returned instead of raising _ProbeFault on stdout PRECHECK FAULT")
                except _ProbeFault:
                    pass
            finally:
                _unlink_quiet(so_in_rdy)
                if p_soi.poll() is None:
                    p_soi.kill()
                    p_soi.wait()
                p_soi.stdout.close()
                p_soi.stderr.close()
            # (l) Descendant holding stderr write end open past timeout cleanup must prevent EOF and raise _ProbeFault (never _ProbeTimeout); outer _drain_stream_bounded(until_eof=True) must likewise record non-EOF error.
            gc_rdy_file = os.path.join(td, f"noeof-gc-{os.getpid()}.rdy")
            _unlink_quiet(gc_rdy_file)
            c_noeof = (
                "import os, subprocess, sys, time\\n"
                "subprocess.Popen([sys.executable, '-I', '-c', 'import time; time.sleep(30)'], stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=None, start_new_session=True)\\n"
                f"with open({gc_rdy_file!r}, 'w', encoding='ascii') as _f: _f.write('R')\\n"
                "time.sleep(30)\\n"
            )
            p_ne = subprocess.Popen([sys.executable, "-I", "-c", c_noeof], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            try:
                we_ne = time.monotonic() + 3.0
                while time.monotonic() < we_ne:
                    if os.path.exists(gc_rdy_file):
                        break
                    if p_ne.poll() is not None:
                        break
                    time.sleep(0.005)
                assert os.path.exists(gc_rdy_file), "no-EOF grandchild did not start"
                try:
                    _communicate_inner(p_ne, 0.1, "t_inner_cleanup_no_eof", "unexpected inner timeout when descendant holds stderr open")
                    raise AssertionError("_communicate_inner returned instead of raising _ProbeFault when stderr never reached EOF")
                except _ProbeFault as _pf_ne:
                    assert "did not reach EOF" in str(_pf_ne), f"expected non-EOF _ProbeFault, got: {_pf_ne}"
            finally:
                if p_ne.poll() is None:
                    p_ne.kill()
                    p_ne.wait()
                p_ne.stdout.close()
                p_ne.stderr.close()
                _unlink_quiet(gc_rdy_file)
                # Kill and reap reparented grandchild exclusively via kernel-verified subreaper ownership (never raw os.kill from PID file).
                if not st_mod_sp["_drain_outer_descendants"](timeout_sec=3.0):
                    raise _ProbeFault("no-EOF grandchild survived subreaper cleanup")
            r_oe, w_oe = os.pipe()
            f_oe = os.fdopen(r_oe, "rb", buffering=0)
            try:
                oe_errs = []
                st_mod_sp["_drain_stream_bounded"](f_oe, [], 0, until_eof=True, io_errors_out=oe_errs, stream_tag="stderr")
                assert any("did not reach EOF" in e for e in oe_errs), f"outer _drain_stream_bounded(until_eof=True) failed to report missing EOF: {oe_errs!r}"
            finally:
                f_oe.close()
                os.close(w_oe)
            # (m) _communicate_inner_custom_out must drain and validate custom stdout pipe BEFORE re-raising _ProbeTimeout:
            # partial/misplaced record on custom stdout followed by hang -> _ProbeFault (never _ProbeTimeout); untouched prefill + hang -> _ProbeTimeout.
            for tag_co, write_code, expect_fault_co in (
                ("partial_out", "sys.stdout.buffer.write(b'PRECHECK GREEN partial'); sys.stdout.buffer.flush()", True),
                ("fault_out", "sys.stdout.buffer.write(b'PRECHECK FAULT GIT x bad' + bytes([10])); sys.stdout.buffer.flush()", True),
                ("clean_hang", "pass", False),
            ):
                r_co, w_co = os.pipe()
                co_rdy = os.path.join(td, f"co-rdy-{tag_co}-{os.getpid()}.ok")
                _unlink_quiet(co_rdy)
                try:
                    os.write(w_co, b"Z" * 16)
                    c_co = (
                        "import sys, time\\n"
                        f"{write_code}\\n"
                        f"with open({co_rdy!r}, 'w', encoding='ascii') as _f: _f.write('R')\\n"
                        "time.sleep(10)\\n"
                    )
                    p_co = subprocess.Popen([sys.executable, "-I", "-c", c_co], stdout=w_co, stderr=subprocess.PIPE)
                    os.close(w_co); w_co = None
                    try:
                        we_co = time.monotonic() + 3.0
                        while time.monotonic() < we_co:
                            if os.path.exists(co_rdy) or p_co.poll() is not None:
                                break
                            time.sleep(0.005)
                        assert os.path.exists(co_rdy), f"custom-out timeout child {tag_co} not ready"
                        try:
                            _communicate_inner_custom_out(p_co, 0.1, f"t_custom_out_{tag_co}", "custom out hung", r_co, b"Z" * 16)
                            raise AssertionError(f"_communicate_inner_custom_out unexpectedly returned for {tag_co}")
                        except _ProbeFault:
                            if not expect_fault_co:
                                raise
                        except _ProbeTimeout:
                            if expect_fault_co:
                                raise AssertionError(f"_communicate_inner_custom_out masked custom stdout protocol fault ({tag_co}) as _ProbeTimeout")
                    finally:
                        if p_co.poll() is None:
                            p_co.kill()
                            p_co.wait()
                        p_co.stderr.close()
                finally:
                    _unlink_quiet(co_rdy)
                    os.close(r_co)
                    if w_co is not None:
                        os.close(w_co)
        _run_forked_probe("t_stderr_precheck_past_64k", _stderr_precheck_past_64k_check, limit=12.0, log_path=sub_log)
        # _communicate_inner must concurrently drain captured stderr=PIPE (>64 KiB without deadlock) while leaving intentional non-PIPE backpressure fds untouched,
        # detect late Traceback past 64 KiB, AND raise _ProbeFault (never returning early success) if a silent descendant holds stderr open past deadline.
        def _comm_inner_stderr_flood_check():
            r_bp_w, w_bp_w = os.pipe()
            try:
                fl_w = fcntl.fcntl(w_bp_w, fcntl.F_GETFL)
                fcntl.fcntl(w_bp_w, fcntl.F_SETFL, fl_w | os.O_NONBLOCK)
                filled_w = 0
                try:
                    while True:
                        filled_w += os.write(w_bp_w, b"B" * 4096)
                except BlockingIOError:
                    pass
                fcntl.fcntl(w_bp_w, fcntl.F_SETFL, fl_w)
                flood_ok = "import sys\\nsys.stderr.buffer.write(b'D' * 131072)\\nsys.stderr.buffer.flush()\\n"
                p_wf1 = subprocess.Popen([sys.executable, "-I", "-c", flood_ok], stdout=w_bp_w, stderr=subprocess.PIPE)
                os.close(w_bp_w); w_bp_w = None
                try:
                    _, err_f1 = _communicate_inner(p_wf1, 2.0, "t_comm_inner_flood_ok", "stderr flood deadlocked _communicate_inner")
                    assert p_wf1.returncode == 0 and b"SELFTEST_FAULT:" not in err_f1, f"unexpected _communicate_inner flood result: rc={p_wf1.returncode} err={err_f1[:128]!r}"
                finally:
                    if p_wf1.poll() is None:
                        p_wf1.kill()
                        p_wf1.wait()
                    p_wf1.stderr.close()
                extra_w = _drain_custom_pipe_eof(r_bp_w, b"B" * filled_w, "t_comm_inner_flood_ok")
                assert extra_w == b"", f"intentional backpressure pipe mutated: extra={extra_w[:64]!r}"
                flood_tb = "import sys\\nsys.stderr.buffer.write(b'D' * 131072 + b'Traceback (most recent call last):' + bytes([10]) + b'RuntimeError: late' + bytes([10]))\\nsys.stderr.buffer.flush()\\n"
                p_wf2 = subprocess.Popen([sys.executable, "-I", "-c", flood_tb], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
                try:
                    _, err_f2 = _communicate_inner(p_wf2, 2.0, "t_comm_inner_flood_tb", "stderr flood tb deadlocked _communicate_inner")
                    assert p_wf2.returncode == 0 and (b"Traceback (most recent call last):" in err_f2 or b"SELFTEST_FAULT:" in err_f2), f"_communicate_inner missed late Traceback past 64 KiB: rc={p_wf2.returncode} err={err_f2[:128]!r}"
                finally:
                    if p_wf2.poll() is None:
                        p_wf2.kill()
                        p_wf2.wait()
                    p_wf2.stdout.close()
                    p_wf2.stderr.close()
                # Silent descendant holding stderr open after direct child exits 0: must wait until deadline and raise _ProbeFault (never return success before EOF).
                silent_desc = (
                    "import subprocess, sys\\n"
                    "subprocess.Popen([sys.executable, '-I', '-c', 'import time; time.sleep(30)'], start_new_session=True)\\n"
                )
                p_wf3 = subprocess.Popen([sys.executable, "-I", "-c", silent_desc], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
                try:
                    try:
                        _communicate_inner(p_wf3, 0.2, "t_comm_inner_silent_desc", "unexpected timeout on silent descendant")
                        raise AssertionError("_communicate_inner returned success while silent descendant held stderr open")
                    except _ProbeFault:
                        pass
                finally:
                    if p_wf3.poll() is None:
                        p_wf3.kill()
                        p_wf3.wait()
                    p_wf3.stdout.close()
                    p_wf3.stderr.close()
                    if not _drain_descendants():
                        raise _ProbeFault("silent descendant survived cleanup")
            finally:
                os.close(r_bp_w)
                if w_bp_w is not None:
                    os.close(w_bp_w)
        _run_forked_probe("t_comm_inner_stderr_flood", _comm_inner_stderr_flood_check, limit=5.0, log_path=sub_log)
        # Pipe registration failure (pre-closed stream) or os.read OSError on captured pipe must emit SELFTEST_FAULT (never conflated with clean EOF on rc=0).
        def _capture_io_error_check():
            st_mod_io = runpy.run_path(sys.argv[7])
            green_io = b"PRECHECK GREEN OK " + want + b" role=proof\\n"
            c_ok = f"import sys\\nsys.stdout.buffer.write({green_io!r})\\nsys.stdout.buffer.flush()\\nsys.stderr.buffer.write(b'diag')\\nsys.stderr.buffer.flush()\\n"
            # (a) Outer _communicate_bounded: pre-closed stderr stream -> register failure -> SELFTEST_FAULT, codes() -> None.
            p_io1 = subprocess.Popen([sys.executable, "-I", "-c", c_ok], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            try:
                p_io1.stderr.close()
                ob1, eb1, ep1 = st_mod_io["_communicate_bounded"](p_io1, 2.0)
                assert b"SELFTEST_FAULT: capture I/O error:" in eb1, f"outer pre-closed stderr did not emit SELFTEST_FAULT: {eb1!r}"
                assert st_mod_io["codes"](0, ob1, eb1, err_proto=ep1) is None, "codes() accepted rc=0 despite capture I/O error"
            finally:
                if p_io1.poll() is None:
                    p_io1.kill()
                    p_io1.wait()
                p_io1.stdout.close()
            # (b) Outer _communicate_bounded: os.read OSError(EIO) on stderr fd -> SELFTEST_FAULT.
            p_io2 = subprocess.Popen([sys.executable, "-I", "-c", c_ok], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            orig_os_read_io = st_mod_io["os"].read
            err_fd2 = p_io2.stderr.fileno()
            def _fail_err_read(fd, n):
                if fd == err_fd2:
                    raise OSError(_errno.EIO, "injected stderr read error")
                return orig_os_read_io(fd, n)
            st_mod_io["os"].read = _fail_err_read
            try:
                ob2, eb2, ep2 = st_mod_io["_communicate_bounded"](p_io2, 2.0)
                assert b"SELFTEST_FAULT: capture I/O error:" in eb2, f"outer stderr EIO did not emit SELFTEST_FAULT: {eb2!r}"
                assert st_mod_io["codes"](0, ob2, eb2, err_proto=ep2) is None, "codes() accepted rc=0 despite stderr read EIO"
            finally:
                st_mod_io["os"].read = orig_os_read_io
                if p_io2.poll() is None:
                    p_io2.kill()
                    p_io2.wait()
                p_io2.stdout.close()
                p_io2.stderr.close()
            # (c) Inner _communicate_bounded_inner: os.read OSError(EIO) on stderr fd -> SELFTEST_FAULT.
            p_io3 = subprocess.Popen([sys.executable, "-I", "-c", c_ok], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            orig_in_read = os.read
            err_fd3 = p_io3.stderr.fileno()
            def _fail_in_read(fd, n):
                if fd == err_fd3:
                    raise OSError(_errno.EIO, "injected inner stderr read error")
                return orig_in_read(fd, n)
            os.read = _fail_in_read
            try:
                _, eb3 = _communicate_bounded_inner(p_io3, 2.0)
                assert b"SELFTEST_FAULT: capture I/O error:" in eb3, f"inner stderr EIO did not emit SELFTEST_FAULT: {eb3!r}"
            finally:
                os.read = orig_in_read
                if p_io3.poll() is None:
                    p_io3.kill()
                    p_io3.wait()
                p_io3.stdout.close()
                p_io3.stderr.close()
            # (d) Outer timeout cleanup: OSError(EIO) during _drain_stream_bounded must still reap child and classify as FAULT (rc=125, timed_out=False), never TIMEOUT.
            assert st_mod_io["_arm_subreaper"](), "subreaper arm failed in t_capture_io_error_fault"
            st_g_io = st_mod_io["run"].__globals__
            orig_drain_io = st_g_io["_drain_stream_bounded"]
            def _inject_cleanup_eio(stream, chunks, kept_bytes, **kw):
                orig_r = st_g_io["os"].read
                def _bad_r(fd, n):
                    raise OSError(_errno.EIO, "injected outer cleanup stderr EIO")
                st_g_io["os"].read = _bad_r
                try:
                    return orig_drain_io(stream, chunks, kept_bytes, **kw)
                finally:
                    st_g_io["os"].read = orig_r
            st_g_io["_drain_stream_bounded"] = _inject_cleanup_eio
            try:
                got_cio = st_mod_io["run"]("-", [], py=("-c", "import time\\ntime.sleep(10)\\n"), timeout=0.08, grace_sec=0.08)
                assert got_cio[0] == 125 and not getattr(got_cio, "timed_out", False) and b"SELFTEST_FAULT: cleanup stderr I/O error:" in got_cio[2], f"outer cleanup stderr EIO masked as TIMEOUT: rc={got_cio[0]} to={getattr(got_cio, 'timed_out', None)} err={got_cio[2][:256]!r}"
            finally:
                st_g_io["_drain_stream_bounded"] = orig_drain_io
            # (e) Inner timeout cleanup: OSError(EIO) during _read_nonblock_stream after kill/reap must classify as _ProbeFault (FAULT), never _ProbeTimeout.
            p_io4 = subprocess.Popen([sys.executable, "-I", "-c", "import time\\ntime.sleep(10)\\n"], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            orig_rnb_io = globals()["_read_nonblock_stream"]
            def _inject_inner_cleanup_eio(stream, *a, **kw):
                orig_r2 = os.read
                def _bad_r2(fd, n):
                    raise OSError(_errno.EIO, "injected inner cleanup stderr EIO")
                os.read = _bad_r2
                try:
                    return orig_rnb_io(stream, *a, **kw)
                finally:
                    os.read = orig_r2
            globals()["_read_nonblock_stream"] = _inject_inner_cleanup_eio
            try:
                try:
                    _communicate_inner(p_io4, 0.08, "t_inner_cleanup_eio", "inner cleanup EIO masked as timeout")
                    raise AssertionError("_communicate_inner returned instead of raising _ProbeFault on cleanup stderr EIO")
                except _ProbeFault:
                    pass
            finally:
                globals()["_read_nonblock_stream"] = orig_rnb_io
                if p_io4.poll() is None:
                    p_io4.kill()
                    p_io4.wait()
                p_io4.stdout.close()
                p_io4.stderr.close()
            # (f) _repack_run(..., stderr=b"") must preserve capture_fault / SELFTEST_FAULT from original run so replacing stderr never hides a stdout capture error on rc=2 empty-stream tests.
            fake_cap_run = st_mod_io["_RunResult"](2, b"", b"SELFTEST_FAULT: capture I/O error: out read failed\\n", capture_fault="capture fault in stderr")
            repacked_cap = st_mod_io["_repack_run"](fake_cap_run, stderr=b"")
            assert getattr(repacked_cap, "capture_fault", None) and b"SELFTEST_FAULT:" in repacked_cap[2], f"_repack_run dropped capture_fault: {repacked_cap!r}"
            cap_recs = []
            st_mod_io["_record_cli_result"](cap_recs, "t_repack_cap", True, repacked_cap, allow_empty_fault=True)
            assert len(cap_recs) == 1 and cap_recs[0][3] == "FAULT" and cap_recs[0][1] is False, f"_record_cli_result accepted repacked capture_fault as PASS: {cap_recs!r}"
            # (g) Inner assert script with non-PIPE stderr (stderr=DEVNULL, like 13d full-stderr pipe) and stdout read EIO: _communicate_inner reports SELFTEST_FAULT in err_b and _verify_assert_res MUST raise _ProbeFault (never PASS).
            rp_g, tk_g = _make_inner_res(td, "io_g")
            p_iog = subprocess.Popen(
                [sys.executable, "-I", "-c", _wrap_assert_script("import sys; sys.stdout.buffer.write(b'ok'); sys.stdout.buffer.flush()", rp_g, tk_g)],
                stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
            )
            orig_in_read_g = os.read
            out_fd_g = p_iog.stdout.fileno()
            def _fail_out_read_g(fd, n):
                if fd == out_fd_g:
                    raise OSError(_errno.EIO, "injected inner stdout read error")
                return orig_in_read_g(fd, n)
            os.read = _fail_out_read_g
            try:
                out_g, err_g = _communicate_inner(p_iog, 2.0, "t_inner_devnull_stderr_out_eio", "hung")
                assert b"SELFTEST_FAULT: capture I/O error:" in err_g, f"missing stdout capture fault diagnostic with non-PIPE stderr: {err_g!r}"
                try:
                    _verify_assert_res(p_iog.returncode, "t_inner_devnull_stderr_out_eio", rp_g, tk_g, err_g, out_bytes=out_g)
                    raise AssertionError("_verify_assert_res accepted PASS despite stdout capture I/O error")
                except _ProbeFault:
                    pass
            finally:
                os.read = orig_in_read_g
                _unlink_quiet(rp_g)
                if p_iog.poll() is None:
                    p_iog.kill()
                    p_iog.wait()
                p_iog.stdout.close()
        _run_forked_probe("t_capture_io_error_fault", _capture_io_error_check, limit=5.0, log_path=sub_log)
        # Sub-probe result pipe non-retryable OSError must report FAULT (never PASS even if PASS JSON was read first, and never TIMEOUT on hang).
        orig_dnp_io = globals()["_drain_nonblock_pipe"]
        def _eio_after_pass(fd, chunks, kept_bytes, **kw):
            k2, eof2 = orig_dnp_io(fd, chunks, kept_bytes, **kw)
            if chunks and kw.get("io_errors") is not None:
                kw["io_errors"].append("injected result pipe EIO after PASS")
                return k2, True
            return k2, eof2
        globals()["_drain_nonblock_pipe"] = _eio_after_pass
        try:
            _run_forked_probe("t_forked_pipe_io_error", lambda: None, limit=2.0, log_path=sub_log)
        finally:
            globals()["_drain_nonblock_pipe"] = orig_dnp_io
        def _eio_on_hang(fd, chunks, kept_bytes, **kw):
            if kw.get("io_errors") is not None:
                kw["io_errors"].append("injected result pipe EIO during hang")
            return kept_bytes, True
        globals()["_drain_nonblock_pipe"] = _eio_on_hang
        try:
            _run_forked_probe("t_forked_pipe_io_error_timeout", lambda: time.sleep(10), limit=0.1, log_path=sub_log)
        finally:
            globals()["_drain_nonblock_pipe"] = orig_dnp_io
        # Sub-probe result pipe exceeding 64 KiB cap (whether exiting normally or hanging past timeout) must emit FAULT, never PASS or TIMEOUT.
        orig_waf_tr = globals()["_write_all_fd"]
        def _write_pass_plus_garbage(fd, data):
            orig_waf_tr(fd, data + b" " * 65536 + b"TRAILING_GARBAGE\\n")
        globals()["_write_all_fd"] = _write_pass_plus_garbage
        try:
            _run_forked_probe("t_forked_pipe_truncated_fault", lambda: None, limit=2.0, log_path=sub_log)
        finally:
            globals()["_write_all_fd"] = orig_waf_tr
        def _run_sync_timeout_probe(name, write_fn, limit=0.15):
            rdy_f = os.path.join(td, f"sync-{name}-{os.getpid()}.ok")
            _unlink_quiet(rdy_f)
            orig_kr_s = globals()["_kill_and_reap_child"]
            def _wait_rdy_then_kr(cpid, wait_sec=2.0):
                w_end = time.monotonic() + 2.0
                while time.monotonic() < w_end and not os.path.exists(rdy_f):
                    time.sleep(0.005)
                return orig_kr_s(cpid, wait_sec=wait_sec)
            def _wrapped_probe():
                w_sup = sys._getframe(1).f_locals["w_fd"]
                write_fn(w_sup, rdy_f)
                time.sleep(10)
            globals()["_kill_and_reap_child"] = _wait_rdy_then_kr
            try:
                _run_forked_probe(name, _wrapped_probe, limit=limit, log_path=sub_log)
            finally:
                globals()["_kill_and_reap_child"] = orig_kr_s
                _unlink_quiet(rdy_f)
        # Wait until parent has actually drained >64 KiB (pipe_truncated[0] == True) BEFORE advancing the clock to trigger a controlled timeout,
        # avoiding any deadlock when default pipe capacity is 64 KiB (or smaller) and F_SETPIPE_SZ is unavailable.
        orig_dnp_tr = globals()["_drain_nonblock_pipe"]
        orig_mono_tr = time.monotonic
        seen_trunc_tr = [False]
        def _drain_watch_trunc(fd, chunks, kept_bytes, **kw):
            res_tr = orig_dnp_tr(fd, chunks, kept_bytes, **kw)
            if kw.get("truncated_out") and kw["truncated_out"][0]:
                seen_trunc_tr[0] = True
            return res_tr
        def _mono_after_trunc():
            return orig_mono_tr() + (10.0 if seen_trunc_tr[0] else 0.0)
        def _write_over_cap_then_hang():
            w_sup = sys._getframe(1).f_locals["w_fd"]
            orig_waf_tr(w_sup, b"X" * 70000)
            time.sleep(10)
        globals()["_drain_nonblock_pipe"] = _drain_watch_trunc
        time.monotonic = _mono_after_trunc
        try:
            _run_forked_probe("t_forked_pipe_truncated_timeout", _write_over_cap_then_hang, limit=5.0, log_path=sub_log)
        finally:
            time.monotonic = orig_mono_tr
            globals()["_drain_nonblock_pipe"] = orig_dnp_tr
        if not seen_trunc_tr[0]:
            inline_fails.append("t_forked_pipe_truncated_timeout never observed >64 KiB pipe truncation before timeout")
        # Child probe writing a complete invalid/corrupt status record to result pipe before stalling past limit must emit FAULT, never TIMEOUT.
        def _w_invalid_status(w_sup, rdy_f):
            orig_waf_tr(w_sup, b'["WEIRD", "corrupt"]\\n')
            open(rdy_f, "w", encoding="ascii").write("R")
        _run_sync_timeout_probe("t_probe_invalid_record_before_timeout", _w_invalid_status)
        def _w_corrupt_json(w_sup, rdy_f):
            orig_waf_tr(w_sup, b"NOT_JSON\\n")
            open(rdy_f, "w", encoding="ascii").write("R")
        _run_sync_timeout_probe("t_probe_corrupt_json_before_timeout", _w_corrupt_json)
        # Child probe writing invalid UTF-8 to result pipe (exiting cleanly or stalling past limit) must emit FAULT, never PASS/TIMEOUT with silent U+FFFD replacement.
        def _write_bad_utf8_then_exit():
            w_sup = sys._getframe(1).f_locals["w_fd"]
            orig_waf_tr(w_sup, b'["PASS", "' + bytes([0xFF, 0xFE]) + b'"]\\n')
            os._exit(0)
        _run_forked_probe("t_forked_pipe_bad_utf8_fault", _write_bad_utf8_then_exit, limit=2.0, log_path=sub_log)
        def _w_bad_utf8(w_sup, rdy_f):
            orig_waf_tr(w_sup, bytes([0xFF, 0xFE]) + b"\\n")
            open(rdy_f, "w", encoding="ascii").write("R")
        _run_sync_timeout_probe("t_probe_bad_utf8_before_timeout", _w_bad_utf8)
        # Missing trailing LF on result pipe (exiting 0 or stalling past limit) must emit FAULT, never PASS or TIMEOUT.
        def _write_no_lf_then_exit():
            w_sup = sys._getframe(1).f_locals["w_fd"]
            orig_waf_tr(w_sup, b'["PASS", ""]')
            os._exit(0)
        _run_forked_probe("t_forked_pipe_no_lf_fault", _write_no_lf_then_exit, limit=2.0, log_path=sub_log)
        def _w_no_lf(w_sup, rdy_f):
            orig_waf_tr(w_sup, b'["PASS", ""]')
            open(rdy_f, "w", encoding="ascii").write("R")
        _run_sync_timeout_probe("t_probe_no_lf_before_timeout", _w_no_lf)
        # Child probe that already wrote a complete PASS or FAIL record before stalling past timeout must emit FAULT (never TIMEOUT).
        def _w_pass_hang(w_sup, rdy_f):
            orig_waf_tr(w_sup, b'["PASS", ""]\\n')
            open(rdy_f, "w", encoding="ascii").write("R")
        _run_sync_timeout_probe("t_probe_pass_before_timeout", _w_pass_hang)
        def _w_fail_hang(w_sup, rdy_f):
            orig_waf_tr(w_sup, b'["FAIL", "AssertionError: late hang"]\\n')
            open(rdy_f, "w", encoding="ascii").write("R")
        _run_sync_timeout_probe("t_probe_fail_before_timeout", _w_fail_hang)
        # Child probe that already wrote a complete JSON ["FAULT", ...] record to its result pipe before stalling past limit must emit FAULT, never TIMEOUT.
        orig_waf_ft = globals()["_write_all_fd"]
        rdy_ft = os.path.join(td, f"sync-ft-{os.getpid()}.ok")
        _unlink_quiet(rdy_ft)
        orig_kr_ft = globals()["_kill_and_reap_child"]
        def _wait_ft_then_kr(cpid, wait_sec=2.0):
            w_end = time.monotonic() + 2.0
            while time.monotonic() < w_end and not os.path.exists(rdy_ft):
                time.sleep(0.005)
            return orig_kr_ft(cpid, wait_sec=wait_sec)
        def _stall_after_fault_write(fd, data):
            orig_waf_ft(fd, data)
            open(rdy_ft, "w", encoding="ascii").write("R")
            time.sleep(10)
        def _fault_then_stall_probe():
            raise RuntimeError("injected pre-timeout probe fault")
        globals()["_write_all_fd"] = _stall_after_fault_write
        globals()["_kill_and_reap_child"] = _wait_ft_then_kr
        try:
            _run_forked_probe("t_probe_fault_before_timeout", _fault_then_stall_probe, limit=0.15, log_path=sub_log)
        finally:
            globals()["_write_all_fd"] = orig_waf_ft
            globals()["_kill_and_reap_child"] = orig_kr_ft
            _unlink_quiet(rdy_ft)
        def _raw_timeout_expired_probe():
            raise subprocess.TimeoutExpired(["git"], 1.0)
        _run_forked_probe("t_raw_timeout_expired_fault", _raw_timeout_expired_probe, limit=3.0, log_path=sub_log)
        # R99: Once _run_forked_probe enters timed_out kill path, a racing clean exit(0) with PASS payload must emit FAULT (never PASS or FAIL).
        orig_kr_r99 = globals()["_kill_and_reap_child"]
        orig_mono_r99 = time.monotonic
        rdy_r99 = os.path.join(td, f"r99-race-{os.getpid()}.ok")
        _unlink_quiet(rdy_r99)
        mono_calls_r99 = [0]
        def _mono_jump_after_ready():
            mono_calls_r99[0] += 1
            base_t = orig_mono_r99()
            return base_t + (10.0 if mono_calls_r99[0] > 1 and os.path.exists(rdy_r99) else 0.0)
        def _race_exit0_kill(cpid, wait_sec=2.0):
            end_r99 = orig_mono_r99() + 3.0
            while orig_mono_r99() < end_r99:
                try:
                    wp, wst = os.waitpid(cpid, os.WNOHANG)
                except InterruptedError:
                    continue
                if wp == cpid:
                    return wst, True, True
                time.sleep(0.005)
            return orig_kr_r99(cpid, wait_sec=wait_sec)
        def _exit0_after_ready_probe():
            with open(rdy_r99, "w", encoding="ascii") as _f_r99:
                _f_r99.write("R")
            time.sleep(0.25)
        globals()["_kill_and_reap_child"] = _race_exit0_kill
        time.monotonic = _mono_jump_after_ready
        try:
            _run_forked_probe("t_forked_exit0_timeout_race", _exit0_after_ready_probe, limit=5.0, log_path=sub_log)
        finally:
            globals()["_kill_and_reap_child"] = orig_kr_r99
            time.monotonic = orig_mono_r99
            _unlink_quiet(rdy_r99)
        # R99: A sub-probe that exits normally (PASS) while leaving a surviving background descendant must be cleaned AND emit FAULT, never PASS.
        def _leak_descendant_and_pass():
            subprocess.Popen(
                [sys.executable, "-I", "-c", "import time; time.sleep(30)"],
                stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                start_new_session=True,
            )
        _run_forked_probe("t_normal_exit_leaked_descendant", _leak_descendant_and_pass, limit=3.0, log_path=sub_log)
        sub_started = set()
        sub_done = {}
        _sub_raw = _read_inner_res(sub_log, max_bytes=1024 * 1024)
        for ln in (_sub_raw[:-1].split("\\n") if _sub_raw else []):
            try:
                _srec = _pjson.loads(ln)
            except Exception as _sje:
                raise _ProbeFault(f"invalid JSON in sub_log: {_sje} line={ln[:120]!r}")
            if not (isinstance(_srec, list) and len(_srec) == 3 and all(isinstance(_x, str) for _x in _srec)):
                raise _ProbeFault(f"non-string or malformed record in sub_log: {_srec!r}")
            kind, spid, dt = _srec
            if kind == "START":
                if spid in sub_started or spid in sub_done or dt != "":
                    raise _ProbeFault(f"invalid/duplicate START in sub_log for {spid}: {dt!r}")
                sub_started.add(spid)
            elif kind not in ("CLEANUP_DONE", "CLEANUP_FAILED"):
                if spid not in sub_started:
                    raise _ProbeFault(f"terminal record without prior START in sub_log for {spid}: {(kind, dt)!r}")
                if spid in sub_done:
                    raise _ProbeFault(f"duplicate terminal record in sub_log for {spid}: {sub_done[spid]!r} vs {(kind, dt)!r}")
                sub_done[spid] = (kind, dt)
        def _evaluate_sub_expectations(specs, table, *, started=None, extra_fails=()):
            faults = []
            fails = list(extra_fails)
            expected_ids = set()
            for spid, want_kind, detail_substr in specs:
                expected_ids.add(spid)
                rec = table.get(spid)
                if rec is None:
                    faults.append(f"sub-probe {spid} did not produce a terminal record")
                    continue
                got_kind, got_dt = rec
                if want_kind == "PASS":
                    if got_kind == "FAIL":
                        fails.append(f"sub-probe {spid} failed: {got_dt}")
                    elif got_kind != "PASS":
                        faults.append(f"sub-probe {spid} ended with {got_kind}: {got_dt}")
                    continue
                if got_kind != want_kind:
                    if got_kind in ("FAULT", "TIMEOUT") or got_kind not in ("PASS", "FAIL"):
                        faults.append(f"sub-probe {spid} expected {want_kind}, got {got_kind}: {got_dt}")
                    else:
                        fails.append(f"sub-probe {spid} expected {want_kind}, got {got_kind}: {got_dt}")
                elif detail_substr is not None and detail_substr not in got_dt:
                    msg = f"sub-probe {spid} missing expected diagnostic {detail_substr!r}: {got_dt!r}"
                    if got_kind in ("FAULT", "TIMEOUT"):
                        faults.append(msg)
                    else:
                        fails.append(msg)
            if started is not None:
                for spid in sorted(started - set(table)):
                    if spid not in expected_ids:
                        faults.append(f"unexpected started sub-probe {spid} without terminal record")
            for spid in sorted(set(table) - expected_ids):
                faults.append(f"unexpected extra sub-probe record {spid}: {table[spid]!r}")
            if faults:
                raise _ProbeFault("; ".join(faults))
            if fails:
                raise AssertionError("; ".join(fails))
        # Verify _evaluate_sub_expectations classifies ALL sub-probes before aggregating with FAULT > FAIL priority:
        # single unexpected FAULT/TIMEOUT/missing, FAULT/TIMEOUT with unexpected diagnostic reason, AND mixed-order earlier FAIL + later unexpected TIMEOUT/FAULT (or extra_fails + unexpected TIMEOUT)
        # must all raise _ProbeFault (never short-circuit on AssertionError), while pure FAIL without any FAULT/TIMEOUT still raises AssertionError, and evaluate_mutant_result returns FAULT rather than KILLED even if another target failed.
        # Also verify importing selftest.py performs ZERO subprocess spawns and host_git_version() passes a finite timeout.
        try:
            _imp_calls = []
            _orig_co = subprocess.check_output
            _orig_run = subprocess.run
            _orig_po = subprocess.Popen
            def _ban_imp(name):
                def _fn(*a, **kw):
                    _imp_calls.append((name, a, kw))
                    raise RuntimeError(f"unexpected import-time subprocess.{name}: {a!r}")
                return _fn
            subprocess.check_output = _ban_imp("check_output")
            subprocess.run = _ban_imp("run")
            subprocess.Popen = _ban_imp("Popen")
            try:
                _imp_mod = runpy.run_path(sys.argv[7])
            finally:
                subprocess.check_output = _orig_co
                subprocess.run = _orig_run
                subprocess.Popen = _orig_po
            assert not _imp_calls and "HOST_GIT_VER" not in _imp_mod, f"selftest import ran subprocess or defined eager HOST_GIT_VER: {_imp_calls!r}"
            _hv_to = []
            _imp_g = _imp_mod["host_git_version"].__globals__
            _orig_hv_co = _imp_g["subprocess"].check_output
            def _rec_hv_co(*a, **kw):
                _hv_to.append(kw.get("timeout"))
                return b"git version 2.43.0\\n"
            _imp_g["subprocess"].check_output = _rec_hv_co
            try:
                assert _imp_mod["host_git_version"]() == (2, 43, 0), "host_git_version parsed version incorrectly"
            finally:
                _imp_g["subprocess"].check_output = _orig_hv_co
            assert _hv_to and isinstance(_hv_to[0], (int, float)) and _hv_to[0] > 0, f"host_git_version lacked finite timeout: {_hv_to!r}"
            for _sim_want, _sim_diag, _sim_tbl in (
                ("PASS", None, {}),
                ("PASS", None, {"x": ("FAULT", "boom")}),
                ("PASS", None, {"x": ("TIMEOUT", "hung")}),
                ("FAULT", None, {"x": ("TIMEOUT", "hung")}),
                ("TIMEOUT", None, {"x": ("FAULT", "boom")}),
                ("FAULT", "expected signal", {"x": ("FAULT", "unrelated infra boom")}),
                ("TIMEOUT", "sub-probe exceeded", {"x": ("TIMEOUT", "unrelated hang")}),
            ):
                try:
                    _evaluate_sub_expectations((("x", _sim_want, _sim_diag),), _sim_tbl)
                    raise AssertionError(f"_evaluate_sub_expectations accepted {_sim_tbl!r} for want={(_sim_want, _sim_diag)!r}")
                except _ProbeFault:
                    pass
            _mix_specs = (("t_outer_cleanup", "PASS", None), ("t_run_grace_crash", "PASS", None))
            for _mix_label, _mix_tbl, _mix_extra in (
                ("earlier_fail_then_later_timeout", {"t_outer_cleanup": ("FAIL", "AssertionError: boom"), "t_run_grace_crash": ("TIMEOUT", "sub-probe exceeded 4.0s")}, ()),
                ("earlier_fail_then_later_fault", {"t_outer_cleanup": ("FAIL", "AssertionError: boom"), "t_run_grace_crash": ("FAULT", "crash")}, ()),
                ("earlier_fail_then_later_missing", {"t_outer_cleanup": ("FAIL", "AssertionError: boom")}, ()),
                ("inline_fail_with_later_timeout", {"t_outer_cleanup": ("PASS", ""), "t_run_grace_crash": ("TIMEOUT", "sub-probe exceeded 4.0s")}, ("inline check failed",)),
            ):
                try:
                    _evaluate_sub_expectations(_mix_specs, _mix_tbl, extra_fails=_mix_extra)
                    raise AssertionError(f"_evaluate_sub_expectations accepted mixed scenario {_mix_label}")
                except _ProbeFault as _pf_mix:
                    assert "t_run_grace_crash" in str(_pf_mix), f"mixed scenario {_mix_label} raised _ProbeFault without later sub-probe detail: {_pf_mix}"
                except AssertionError as _ae_mix:
                    raise AssertionError(f"mixed scenario {_mix_label} short-circuited on earlier FAIL instead of raising _ProbeFault: {_ae_mix}")
            for _rm_kind, _rm_want_sub, _rm_got_dt in (
                ("FAULT", "killed by unexpected signal", "unrelated infra boom"),
                ("TIMEOUT", "sub-probe exceeded", "unrelated hang"),
            ):
                try:
                    _evaluate_sub_expectations(
                        (("t_outer_cleanup", "PASS", None), ("t_reason_mismatch", _rm_kind, _rm_want_sub)),
                        {"t_outer_cleanup": ("FAIL", "AssertionError: boom"), "t_reason_mismatch": (_rm_kind, _rm_got_dt)},
                    )
                    raise AssertionError(f"_evaluate_sub_expectations accepted FAIL + mismatched {_rm_kind} reason")
                except _ProbeFault as _pf_rm:
                    assert "t_reason_mismatch" in str(_pf_rm), f"mismatched {_rm_kind} reason missing sub-probe detail: {_pf_rm}"
            try:
                _evaluate_sub_expectations(
                    (("t_big_diag", "FAIL", "AssertionError:"), ("t_run_grace_crash", "PASS", None)),
                    {"t_big_diag": ("FAIL", "wrong_diag"), "t_run_grace_crash": ("TIMEOUT", "sub-probe exceeded 4.0s")},
                )
                raise AssertionError("_evaluate_sub_expectations accepted diag-mismatch FAIL + later TIMEOUT")
            except _ProbeFault as _pf_dm:
                assert "t_run_grace_crash" in str(_pf_dm), f"diag-mismatch + timeout missing later detail: {_pf_dm}"
            try:
                _evaluate_sub_expectations(_mix_specs, {"t_outer_cleanup": ("FAIL", "AssertionError: boom"), "t_run_grace_crash": ("PASS", "")})
                raise AssertionError("_evaluate_sub_expectations accepted pure FAIL")
            except AssertionError as _ae_pure:
                assert "t_outer_cleanup" in str(_ae_pure), f"pure FAIL missing failing sub-probe detail: {_ae_pure}"
            assert st_mod_tb["evaluate_mutant_result"](
                ("c_target",), (), ["c_target"], [], fault_names=["探针:00e_probe_supervisor"]
            )[0] == "FAULT", "evaluate_mutant_result returned non-FAULT despite sub-probe unexpected-timeout FAULT alongside target failure"
        except AssertionError as _ie_eval:
            inline_fails.append(str(_ie_eval))
        _sub_specs = (
            ("t_detached", "TIMEOUT", "sub-probe exceeded"),
            ("t_big_diag", "FAIL", "AssertionError:"),
            ("t_sigkill_inner", "FAULT", f"t_sigkill_inner killed by unexpected signal {-signal.SIGKILL}"),
            ("t_oserror_eagain", "FAULT", "Resource temporarily unavailable"),
            ("t_inner_exit1_no_marker", "FAULT", "t_inner_exit1_no_marker exited with unexpected rc=1"),
            ("t_runner_exit1_no_marker", "FAULT", "t_runner_exit1_no_marker exited (rc=1) before trigger armed"),
            ("t_early_sigkill_ready", "FAULT", f"inner process exited before ready rc={-signal.SIGKILL}"),
            ("t_outer_cleanup", "PASS", None),
            ("t_cleanup_failed", "PASS", None),
            ("t_timeout_cleanup_fault", "FAULT", "cleanup RuntimeError: cleanup boom after timeout"),
            ("t_pipe_flood", "FAULT", "exceeded 64 KiB cap"),
            ("t_inner_pipe_timeout_fault", "FAULT", "t_inner_pipe_timeout_fault inner process exited before pipe timeout rc=1"),
            ("t_inner_kill_race_crash", "FAULT", f"rc={-signal.SIGUSR1}"),
            ("t_crash_at_deadline", "FAULT", f"sub-probe timeout kill failed wait_status={int(signal.SIGUSR1)}"),
            ("t_run_grace_crash", "PASS", None),
            ("t_run_send_fail_fault", "PASS", None),
            ("t_empty_assert_fail", "FAIL", "AssertionError:"),
            ("t_inner_kill_send_fail", "FAULT", "t_inner_kill_send_fail inner timeout kill failed err=PermissionError"),
            ("t_inner_ext_sigkill_before_poll", "FAULT", f"t_inner_ext_sigkill_before_poll inner process exited before pipe timeout rc={-signal.SIGKILL}"),
            ("t_inner_kill_noop_preexited", "FAULT", f"t_inner_kill_noop_preexited inner process exited before pipe timeout rc={-signal.SIGKILL}"),
            ("t_forked_kill_send_fail", "FAULT", f"sub-probe timeout kill failed wait_status={int(signal.SIGKILL)}"),
            ("t_forked_ext_sigkill_before_kill", "FAULT", f"sub-probe timeout kill failed wait_status={int(signal.SIGKILL)}"),
            ("t_raw_timeout_expired_fault", "FAULT", "TimeoutExpired:"),
            ("t_probe_fault_before_timeout", "FAULT", "injected pre-timeout probe fault"),
            ("t_run_cleanup_fault_not_timeout", "PASS", None),
            ("t_stdout_cap_exact_and_plus1", "PASS", None),
            ("t_stderr_precheck_past_64k", "PASS", None),
            ("t_comm_inner_stderr_flood", "PASS", None),
            ("t_capture_io_error_fault", "PASS", None),
            ("t_forked_pipe_io_error", "FAULT", "sub-probe result pipe I/O error"),
            ("t_forked_pipe_io_error_timeout", "FAULT", "sub-probe result pipe I/O error"),
            ("t_forked_pipe_truncated_fault", "FAULT", "exceeded 64 KiB cap"),
            ("t_forked_pipe_truncated_timeout", "FAULT", "exceeded 64 KiB cap"),
            ("t_probe_invalid_record_before_timeout", "FAULT", "sub-probe status malformed"),
            ("t_probe_corrupt_json_before_timeout", "FAULT", "sub-probe status malformed"),
            ("t_forked_pipe_bad_utf8_fault", "FAULT", "sub-probe status malformed"),
            ("t_probe_bad_utf8_before_timeout", "FAULT", "sub-probe status malformed"),
            ("t_forked_pipe_no_lf_fault", "FAULT", "sub-probe status malformed"),
            ("t_probe_no_lf_before_timeout", "FAULT", "sub-probe status malformed"),
            ("t_probe_pass_before_timeout", "FAULT", "sub-probe emitted status 'PASS' before SIGKILL timeout"),
            ("t_probe_fail_before_timeout", "FAULT", "sub-probe emitted status 'FAIL' before SIGKILL timeout"),
            ("t_forked_exit0_timeout_race", "FAULT", "sub-probe exited cleanly after timeout kill race"),
            ("t_normal_exit_leaked_descendant", "FAULT", "sub-probe leaked surviving descendant(s) on exit"),
        )
        _evaluate_sub_expectations(_sub_specs, sub_done, started=sub_started, extra_fails=inline_fails)
_run_forked_probe('00e_probe_supervisor', _probe_fn_00e_probe_supervisor, limit=30.0)
orig_timeout, orig_argv = g["GIT_TIMEOUT_SEC"], g["git_argv"]
g["GIT_TIMEOUT_SEC"] = 0.4
with tempfile.TemporaryDirectory(prefix="precheck-pg-") as pg_dir:
    reaped_pids = set()
    def is_gone_or_zombie(gpid):
        while True:
            try:
                wpid, _ = os.waitpid(-1, os.WNOHANG)
                if wpid == 0:
                    break
                reaped_pids.add(wpid)
            except ChildProcessError:
                break
        if gpid in reaped_pids:
            return True
        try:
            wpid, _ = os.waitpid(gpid, os.WNOHANG)
            if wpid == gpid:
                reaped_pids.add(gpid)
                return True
        except ChildProcessError:
            pass
        try:
            os.kill(gpid, 0)
        except ProcessLookupError:
            return True
        try:
            status = open(f"/proc/{gpid}/status", "r", encoding="ascii", errors="ignore").read()
        except FileNotFoundError:
            return True
        for line in status.splitlines():
            if line.startswith("State:"):
                return line.split(":", 1)[1].lstrip().startswith(("Z", "X"))
        return False

    def _reap_owned_pid(gpid, timeout_sec=0.5):
        if gpid in reaped_pids:
            return
        end_rp = time.monotonic() + timeout_sec
        while time.monotonic() < end_rp:
            try:
                wpid, _ = os.waitpid(gpid, os.WNOHANG)
            except ChildProcessError:
                return
            except InterruptedError:
                continue
            if wpid == gpid:
                reaped_pids.add(gpid)
                return
            time.sleep(0.01)

    def wait_dead(pid_path, label):
        raw_b, rerr = _st_shared_mod._read_bounded_reg_file(pid_path, 64)
        if rerr is not None:
            raise _ProbeFault(f"child pid file read failed ({rerr}): {label}")
        if not raw_b:
            raise _ProbeFault(f"child pid file missing: {label}")
        raw_pid = raw_b.decode("ascii", "replace").strip()
        if not raw_pid.isdigit() or int(raw_pid) <= 0:
            raise _ProbeFault(f"invalid child pid {raw_pid!r}: {label}")
        gpid = int(raw_pid)
        for _ in range(50):
            if is_gone_or_zombie(gpid):
                _reap_owned_pid(gpid)
                return
            time.sleep(0.02)
        if gpid not in reaped_pids and _probe_owned_child(gpid) == "alive":
            try:
                os.kill(gpid, signal.SIGKILL)
            except OSError:
                pass
        _reap_owned_pid(gpid)
        _drain_descendants()
        raise AssertionError(f"grandchild process survived timeout: {label} pid={gpid}")

    def _stop_inner(p):
        old_m = None
        if g["CANCEL_SIGNALS"] and hasattr(signal, "pthread_sigmask"):
            try:
                old_m = signal.pthread_sigmask(signal.SIG_BLOCK, g["CANCEL_SIGNALS"])
            except (AttributeError, OSError):
                old_m = None
        try:
            if p.poll() is None:
                try:
                    p.terminate()
                    p.wait(timeout=1.5)
                except (OSError, subprocess.TimeoutExpired):
                    pass
            if p.poll() is None:
                try:
                    p.kill()
                    p.wait(timeout=1.0)
                except (OSError, subprocess.TimeoutExpired):
                    pass
        finally:
            if old_m is not None:
                signal.pthread_sigmask(signal.SIG_SETMASK, old_m)

    sh_cmd = b"\\x22$@\\x22; exit $?"
    def _reset_pg():
        g["GIT_TIMEOUT_SEC"] = 0.4
        g["git_argv"] = orig_argv
    try:
        def _probe_fn_01_git_timeout():
            # 1) git() wrapped in /bin/sh (ok=(0, 1)) must kill the whole process group on timeout.
            pid_git = os.path.join(pg_dir, "git.pid")
            child_sleep = (
                f"import os, time; f = open({pid_git!r}, 'w'); f.write(str(os.getpid())); "
                "f.flush(); f.close(); time.sleep(30)"
            )
            g["git_argv"] = lambda *a, **kw: (
                [b"/bin/sh", b"-c", b'"$@"; case $? in 1) exit 42;; 42) exit 125;; *) exit $?;; esac',
                 b"git-status", os.fsencode(sys.executable), b"-I", b"-c", os.fsencode(child_sleep)],
                True,
            )
            try:
                m["git"](None, b"--version", ok=(0, 1))
            except m["Fault"] as f:
                assert f.args[0] == "GIT", f"unexpected fault for git timeout: {f.args}"
            else:
                raise AssertionError("hanging git call did not time out")
            wait_dead(pid_git, "git-sh-wrapper")

        _run_forked_probe('01_git_timeout', _probe_fn_01_git_timeout)
        def _probe_fn_02_cf_query_timeout():
            # 2) CatFileStream.query() must time out when stdout stalls and kill its process group.
            pid_cf_q = os.path.join(pg_dir, "cf-query.pid")
            cf_hang = (
                f"import os, time; f = open({pid_cf_q!r}, 'w'); f.write(str(os.getpid())); "
                "f.flush(); f.close(); time.sleep(30)"
            )
            g["git_argv"] = lambda *a, **kw: (
                [b"/bin/sh", b"-c", b'"$@"; exit $?', b"cf-wrap",
                 os.fsencode(sys.executable), b"-I", b"-c", os.fsencode(cf_hang)],
                True,
            )
            stream = m["CatFileStream"](gitdir, m["OBJECT_METADATA"])
            try:
                stream.query([want])
            except m["Fault"] as f:
                assert f.args[0] == "GIT", f"unexpected fault for cat-file query timeout: {f.args}"
            else:
                raise AssertionError("hanging cat-file query did not time out")
            finally:
                stream.close(check_eof=False)
            wait_dead(pid_cf_q, "cat-file-query")

        _run_forked_probe('02_cf_query_timeout', _probe_fn_02_cf_query_timeout)
        def _probe_fn_03_cf_stderr_trickle():
            # 3) CatFileStream.query() must still time out under continuous stderr trickle.
            pid_cf_err = os.path.join(pg_dir, "cf-err.pid")
            cf_trickle = (
                f"import os, sys, time; f = open({pid_cf_err!r}, 'w'); f.write(str(os.getpid())); "
                "f.flush(); f.close()\\n"
                "for _ in range(1500):\\n"
                "    sys.stderr.buffer.write(b'w'); sys.stderr.buffer.flush(); time.sleep(0.02)"
            )
            g["git_argv"] = lambda *a, **kw: (
                [b"/bin/sh", b"-c", b'"$@"; exit $?', b"cf-wrap",
                 os.fsencode(sys.executable), b"-I", b"-c", os.fsencode(cf_trickle)],
                True,
            )
            stream = m["CatFileStream"](gitdir, m["OBJECT_METADATA"])
            try:
                stream.query([want])
            except m["Fault"] as f:
                assert f.args[0] == "GIT", f"unexpected fault for cat-file stderr trickle timeout: {f.args}"
            else:
                raise AssertionError("stderr-trickling cat-file query did not time out")
            finally:
                stream.close(check_eof=False)
            wait_dead(pid_cf_err, "cat-file-stderr-trickle")

        _run_forked_probe('03_cf_stderr_trickle', _probe_fn_03_cf_stderr_trickle)
        def _probe_fn_04_cf_close_wait():
            # 4) CatFileStream.close(check_eof=True) direct child closes pipes yet hangs before exit -> must hit proc.wait timeout.
            pid_cf_wait = os.path.join(pg_dir, "cf-wait.pid")
            cf_wait_hang = (
                f"import os, sys, time; f = open({pid_cf_wait!r}, 'w'); f.write(str(os.getpid())); "
                "f.flush(); f.close()\\n"
                "line = sys.stdin.buffer.readline().strip()\\n"
                "sys.stdout.buffer.write(line + b' commit 10' + bytes([10])); sys.stdout.buffer.flush()\\n"
                "os.close(1); os.close(2); time.sleep(30)"
            )
            g["git_argv"] = lambda *a, **kw: (
                [os.fsencode(sys.executable), b"-I", b"-c", os.fsencode(cf_wait_hang)],
                True,
            )
            stream = m["CatFileStream"](gitdir, m["OBJECT_METADATA"])
            try:
                got_meta = stream.query([want])
                assert got_meta == {want: (b"commit", 10)}, f"unexpected mock meta: {got_meta}"
                try:
                    stream.close(check_eof=True)
                except m["Fault"] as f:
                    assert f.args[0] == "GIT" and "\\u9000\\u51fa\\u7b49\\u5f85\\u8d85\\u65f6" in f.args[2], (
                        f"expected proc.wait timeout fault, got: {f.args}"
                    )
                else:
                    raise AssertionError("hanging cat-file close wait did not time out")
            finally:
                stream.close(check_eof=False)
            wait_dead(pid_cf_wait, "cat-file-close-wait")

        _run_forked_probe('04_cf_close_wait', _probe_fn_04_cf_close_wait)
        def _probe_fn_05a_r64_forward_stderr_blocking():
            # 5a) R64: Dedicated isolated probe proving single forward_stderr() call on a full blocking stderr pipe returns within deadline instead of blocking forever.
            r_f0, w_f0 = os.pipe()
            orig_err_fd0 = g["ERR_FD"]
            try:
                fl0 = fcntl.fcntl(w_f0, fcntl.F_GETFL)
                fcntl.fcntl(w_f0, fcntl.F_SETFL, fl0 | os.O_NONBLOCK)
                try:
                    while True:
                        os.write(w_f0, b"x" * 4096)
                except BlockingIOError:
                    pass
                fcntl.fcntl(w_f0, fcntl.F_SETFL, fl0)
                g["ERR_FD"] = w_f0
                g["STDERR_FORWARD_WAIT_SPENT"] = 0.0
                g["STDERR_FORWARD_MUTED"] = False
                t0 = time.monotonic()
                m["forward_stderr"](b"z" * 16384, deadline=t0 + 0.1)
                assert time.monotonic() - t0 < 0.5, "forward_stderr blocked on full stderr pipe"
            finally:
                g["ERR_FD"] = orig_err_fd0
                g["STDERR_FORWARD_WAIT_SPENT"] = 0.0
                g["STDERR_FORWARD_MUTED"] = False
                os.close(r_f0)
                os.close(w_f0)

        _run_forked_probe('05a_r64_forward_stderr_blocking', _probe_fn_05a_r64_forward_stderr_blocking, limit=3.0)
        def _probe_fn_05_full_stderr_pipe():
            # 5) Full blocking caller stderr pipe must not block CatFileStream timeout or exhaust Git's command timeout across many stderr chunks (R119/R120).
            r_full, w_full = os.pipe()
            orig_err_fd = g["ERR_FD"]
            orig_tot_budget = g["STDERR_FORWARD_TOTAL_BUDGET_SEC"]
            orig_git_to_05 = g["GIT_TIMEOUT_SEC"]
            try:
                fl = fcntl.fcntl(w_full, fcntl.F_GETFL)
                fcntl.fcntl(w_full, fcntl.F_SETFL, fl | os.O_NONBLOCK)
                try:
                    while True:
                        os.write(w_full, b"x" * 4096)
                except BlockingIOError:
                    pass
                fcntl.fcntl(w_full, fcntl.F_SETFL, fl)
                g["ERR_FD"] = w_full
                # R119: Deterministic multi-call forward_stderr on full pipe (20 explicit separate calls, no pipe coalescing) must exhaust cumulative budget and mute well under 0.45s.
                g["STDERR_FORWARD_WAIT_SPENT"] = 0.0
                g["STDERR_FORWARD_MUTED"] = False
                g["STDERR_FORWARD_TOTAL_BUDGET_SEC"] = 0.15
                t_dir = time.monotonic()
                for _ in range(20):
                    m["forward_stderr"](b"warning: full-pipe\\n")
                dt_dir = time.monotonic() - t_dir
                assert dt_dir < 0.45 and g["STDERR_FORWARD_MUTED"] is True, f"direct multi-call forward_stderr on full pipe exceeded budget (R119): dt={dt_dir:.3f}s muted={g['STDERR_FORWARD_MUTED']}"
                # R120(a): Deterministic controlled-clock verification of cumulative wait budget on slow SUCCEEDING writes (err=None), zero CI scheduling flake.
                orig_fwd_to_05 = g["STDERR_FORWARD_TIMEOUT_SEC"]
                orig_wb_05 = g["_write_bounded"]
                orig_mono_05 = g["time"].monotonic
                try:
                    clk_05 = [100.0]
                    ok_writes = [0]
                    def _fake_mono():
                        return clk_05[0]
                    def _slow_ok_wb(fd_w, data_w, **kw_w):
                        clk_05[0] += 0.03
                        ok_writes[0] += 1
                        return len(data_w), None
                    g["time"].monotonic = _fake_mono
                    g["_write_bounded"] = _slow_ok_wb
                    g["STDERR_FORWARD_TIMEOUT_SEC"] = 0.25
                    g["STDERR_FORWARD_TOTAL_BUDGET_SEC"] = 0.08
                    g["STDERR_FORWARD_WAIT_SPENT"] = 0.0
                    g["STDERR_FORWARD_MUTED"] = False
                    for _ in range(10):
                        m["forward_stderr"](b"warning: slow-ok\\n")
                    assert ok_writes[0] == 3 and g["STDERR_FORWARD_MUTED"] is True, f"slow succeeding writes escaped cumulative budget (R120): ok_writes={ok_writes[0]} spent={g['STDERR_FORWARD_WAIT_SPENT']:.3f}s muted={g['STDERR_FORWARD_MUTED']}"
                finally:
                    g["time"].monotonic = orig_mono_05
                    g["_write_bounded"] = orig_wb_05
                    g["STDERR_FORWARD_TIMEOUT_SEC"] = orig_fwd_to_05
                # R120(b): Real page-sized pipe backpressure + recovery with explicit child-ready handshake and byte-exact payload verification (proves the full W chunk actually reached the reader, not a silent 1s timeout).
                page_sz = os.sysconf("SC_PAGESIZE") if hasattr(os, "sysconf") else 4096
                chunk_sz = max(4096, page_sz)
                r_slow, w_slow = os.pipe()
                r_sync, w_sync = os.pipe()
                r_rdy, w_rdy = os.pipe()
                p_slow = None
                try:
                    fl_s = fcntl.fcntl(w_slow, fcntl.F_GETFL)
                    fcntl.fcntl(w_slow, fcntl.F_SETFL, fl_s | os.O_NONBLOCK)
                    filled_s = 0
                    try:
                        while True:
                            filled_s += os.write(w_slow, b"S" * chunk_sz)
                    except BlockingIOError:
                        pass
                    fcntl.fcntl(w_slow, fcntl.F_SETFL, fl_s)
                    slow_reader_code = (
                        "import os, sys, time\\n"
                        "sr, dr, rw, dsz, fsz = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])\\n"
                        "os.write(rw, b'R')\\n"
                        "got_b = bytearray()\\n"
                        "while True:\\n"
                        "    tok = os.read(sr, 1)\\n"
                        "    if not tok: break\\n"
                        "    time.sleep(0.015)\\n"
                        "    rem = dsz\\n"
                        "    while rem > 0:\\n"
                        "        blk = os.read(dr, rem)\\n"
                        "        if not blk: break\\n"
                        "        got_b.extend(blk)\\n"
                        "        rem -= len(blk)\\n"
                        "while True:\\n"
                        "    blk = os.read(dr, 65536)\\n"
                        "    if not blk: break\\n"
                        "    got_b.extend(blk)\\n"
                        "ok_w = (len(got_b) == fsz + dsz and bytes(got_b[:fsz]) == b'S' * fsz and bytes(got_b[fsz:]) == b'W' * dsz)\\n"
                        "os.write(rw, b'V' if ok_w else b'X')\\n"
                        "os.close(rw)\\n"
                    )
                    p_slow = subprocess.Popen(
                        [sys.executable, "-I", "-c", slow_reader_code, str(r_sync), str(r_slow), str(w_rdy), str(chunk_sz), str(filled_s)],
                        pass_fds=(r_sync, r_slow, w_rdy),
                    )
                    os.close(r_sync); r_sync = None
                    os.close(r_slow); r_slow = None
                    os.close(w_rdy); w_rdy = None
                    assert os.read(r_rdy, 1) == b"R", "slow pipe reader failed to start"
                    g["ERR_FD"] = w_slow
                    g["STDERR_FORWARD_TIMEOUT_SEC"] = 1.0
                    g["STDERR_FORWARD_TOTAL_BUDGET_SEC"] = 2.0
                    g["STDERR_FORWARD_WAIT_SPENT"] = 0.0
                    g["STDERR_FORWARD_MUTED"] = False
                    os.write(w_sync, b"G")
                    m["forward_stderr"](b"W" * chunk_sz)
                    assert g["STDERR_FORWARD_WAIT_SPENT"] > 0.0 and g["STDERR_FORWARD_MUTED"] is False, f"real slow-reader recovery did not accrue positive wait time cleanly: spent={g['STDERR_FORWARD_WAIT_SPENT']:.3f}s muted={g['STDERR_FORWARD_MUTED']}"
                    g["ERR_FD"] = w_full
                    os.close(w_slow); w_slow = None
                    os.close(w_sync); w_sync = None
                    ver_b = os.read(r_rdy, 1)
                    assert ver_b == b"V", f"slow pipe reader did not receive complete W payload (got={ver_b!r}, spent={g['STDERR_FORWARD_WAIT_SPENT']:.3f}s)"
                finally:
                    g["ERR_FD"] = w_full
                    g["STDERR_FORWARD_TIMEOUT_SEC"] = orig_fwd_to_05
                    if w_sync is not None:
                        os.close(w_sync)
                    if r_sync is not None:
                        os.close(r_sync)
                    if r_slow is not None:
                        os.close(r_slow)
                    if w_rdy is not None:
                        os.close(w_rdy)
                    os.close(r_rdy)
                    if w_slow is not None:
                        os.close(w_slow)
                    if p_slow is not None:
                        try:
                            p_slow.wait(timeout=1.0)
                        except subprocess.TimeoutExpired:
                            p_slow.kill()
                            p_slow.wait()
                # End-to-end git() smoke on full caller stderr pipe: drains all stderr chunks and exits rc=0 within GIT_TIMEOUT_SEC (no assertion on coalesced chunk count).
                g["STDERR_FORWARD_WAIT_SPENT"] = 0.0
                g["STDERR_FORWARD_MUTED"] = False
                g["STDERR_FORWARD_TOTAL_BUDGET_SEC"] = 0.15
                g["GIT_TIMEOUT_SEC"] = 0.65
                multi_chunk_git = (
                    "import os, sys, time\\n"
                    "for i in range(30):\\n"
                    "    os.write(2, b'warning: chunk' + bytes([10]))\\n"
                    "    time.sleep(0.002)\\n"
                    "os.write(1, b'ok' + bytes([10]))\\n"
                )
                g["git_argv"] = lambda *a, **kw: (
                    [os.fsencode(sys.executable), b"-I", b"-c", os.fsencode(multi_chunk_git)],
                    True,
                )
                t_mc = time.monotonic()
                rc_mc, out_mc = m["git"](gitdir, b"status")
                dt_mc = time.monotonic() - t_mc
                assert rc_mc == 0 and out_mc == b"ok\\n" and dt_mc < 0.65, f"multi-chunk stderr on full pipe did not succeed (R119): rc={rc_mc} out={out_mc!r} dt={dt_mc:.3f}s"
                g["GIT_TIMEOUT_SEC"] = orig_git_to_05
                g["STDERR_FORWARD_TOTAL_BUDGET_SEC"] = orig_tot_budget
                g["STDERR_FORWARD_WAIT_SPENT"] = 0.0
                g["STDERR_FORWARD_MUTED"] = False
                pid_cf_full = os.path.join(pg_dir, "cf-full-err.pid")
                cf_blast = (
                    f"import os, sys, time; f = open({pid_cf_full!r}, 'w'); f.write(str(os.getpid())); "
                    "f.flush(); f.close()\\n"
                    "for _ in range(200):\\n"
                    "    sys.stderr.buffer.write(b'E' * 4096); sys.stderr.buffer.flush(); time.sleep(0.01)"
                )
                g["git_argv"] = lambda *a, **kw: (
                    [b"/bin/sh", b"-c", b'"$@"; exit $?', b"cf-wrap",
                     os.fsencode(sys.executable), b"-I", b"-c", os.fsencode(cf_blast)],
                    True,
                )
                stream = m["CatFileStream"](gitdir, m["OBJECT_METADATA"])
                try:
                    t1 = time.monotonic()
                    stream.query([want])
                except m["Fault"] as f:
                    assert f.args[0] == "GIT", f"unexpected fault for full-stderr cat-file timeout: {f.args}"
                    assert time.monotonic() - t1 < 2.0, "cat-file exceeded timeout on full stderr pipe"
                else:
                    raise AssertionError("cat-file did not time out on full stderr pipe")
                finally:
                    stream.close(check_eof=False)
                wait_dead(pid_cf_full, "cat-file-full-stderr")
            finally:
                g["ERR_FD"] = orig_err_fd
                g["GIT_TIMEOUT_SEC"] = orig_git_to_05
                g["STDERR_FORWARD_TOTAL_BUDGET_SEC"] = orig_tot_budget
                g["STDERR_FORWARD_WAIT_SPENT"] = 0.0
                g["STDERR_FORWARD_MUTED"] = False
                os.close(r_full)
                os.close(w_full)

        _run_forked_probe('05_full_stderr_pipe', _probe_fn_05_full_stderr_pipe)
        def _probe_fn_06_sigterm_cleanup():
            # 6) External SIGTERM to precheck main() must kill and reap active child process groups.
            pid_term = os.path.join(pg_dir, "sigterm-git.pid")
            res_term, tok_term = _make_inner_res(pg_dir, "06_sigterm")
            term_child = (
                f"import os, time; f = open({pid_term!r}, 'w'); f.write(str(os.getpid())); "
                "f.flush(); f.close(); time.sleep(30)"
            )
            sh_cmd = b"\\x22$@\\x22; exit $?"
            term_runner = (
                f"_RP = {res_term!r}; _TK = {tok_term!r}\\n"
                "def _w(tag, msg=''):\\n"
                "    try:\\n"
                "        with open(_RP, 'a', encoding='utf-8') as _f:\\n"
                "            _f.write(_TK + ':' + tag + (':' + msg if msg else '') + chr(10)); _f.flush()\\n"
                "    except BaseException:\\n"
                "        import os as _os_res\\n"
                "        _os_res._exit(125)\\n"
                "try:\\n"
                "    import os, runpy, sys\\n"
                "    m = runpy.run_path(sys.argv[1])\\n"
                "    g = m['main'].__globals__\\n"
                f"    g['git_argv'] = lambda *a, **kw: ([b'/bin/sh', b'-c', {sh_cmd!r}, b'git-term', "
                f"os.fsencode(sys.executable), b'-I', b'-c', {os.fsencode(term_child)!r}], True)\\n"
                "    _w('ENTER')\\n"
                "    _rc = m['main'](sys.argv[1:])\\n"
                "    _w('MAIN_RC', str(_rc))\\n"
                "except BaseException as _exc:\\n"
                "    _w('FAULT', f'{type(_exc).__name__}: {_exc}')\\n"
                "    raise SystemExit(125)\\n"
                "raise SystemExit(_rc)\\n"
            )
            p_term = subprocess.Popen(
                [sys.executable, "-I", "-c", term_runner, sys.argv[1], sys.argv[2], sys.argv[4], sys.argv[4], "proof/x"],
                stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            )
            try:
                ready_term = False
                for _ in range(100):
                    rc_early = p_term.poll()
                    if rc_early is not None:
                        raise _ProbeFault(f"06_sigterm_cleanup inner process exited before ready rc={rc_early}")
                    if os.path.exists(pid_term) and open(pid_term, "r", encoding="ascii").read().strip().isdigit():
                        ready_term = True
                        break
                    time.sleep(0.02)
                if not ready_term:
                    rc_early = p_term.poll()
                    raise _ProbeFault(f"06_sigterm_cleanup inner process not ready before SIGTERM rc={rc_early}")
                p_term.terminate()
                term_out, term_err = _communicate_inner(p_term, 3.0, "06_sigterm_cleanup", "06_sigterm_cleanup inner process hung")
                _verify_runner_res(p_term.returncode, "06_sigterm_cleanup", res_term, tok_term, expected_sig=signal.SIGTERM, require_enter=True, err_bytes=term_err, out_bytes=term_out)
                wait_dead(pid_term, "sigterm-git-group")
            finally:
                _stop_inner(p_term)
                _unlink_quiet(res_term)
                p_term.stdout.close()
                p_term.stderr.close()
            # 6b) R90: SIGTERM arriving during main() handler install / argv init must still be caught by outer CancelledBySignal handler and re-kill by SIGTERM (never traceback exit 1).
            res_init, tok_init = _make_inner_res(pg_dir, "06_init")
            init_runner = (
                f"_RP = {res_init!r}; _TK = {tok_init!r}\\n"
                "def _w(tag, msg=''):\\n"
                "    try:\\n"
                "        with open(_RP, 'a', encoding='utf-8') as _f:\\n"
                "            _f.write(_TK + ':' + tag + (':' + msg if msg else '') + chr(10)); _f.flush()\\n"
                "    except BaseException:\\n"
                "        import os as _os_res\\n"
                "        _os_res._exit(125)\\n"
                "try:\\n"
                "    import os, runpy, signal, sys\\n"
                "    m = runpy.run_path(sys.argv[1])\\n"
                "    g = m['main'].__globals__\\n"
                "    real_fsenc = g['os'].fsencode\\n"
                "    fired = [False]\\n"
                "    def sigterm_on_fsencode(x):\\n"
                "        if not fired[0]:\\n"
                "            fired[0] = True\\n"
                "            _w('ARMED')\\n"
                "            os.kill(os.getpid(), signal.SIGTERM)\\n"
                "        return real_fsenc(x)\\n"
                "    g['os'].fsencode = sigterm_on_fsencode\\n"
                "    _rc = m['main'](sys.argv[1:])\\n"
                "    _w('MAIN_RC', str(_rc))\\n"
                "except BaseException as _exc:\\n"
                "    if _exc.__class__.__name__ == 'CancelledBySignal':\\n"
                "        _w('FAIL_CANCEL')\\n"
                "        raise SystemExit(10)\\n"
                "    _w('FAULT', f'{type(_exc).__name__}: {_exc}')\\n"
                "    raise SystemExit(125)\\n"
                "raise SystemExit(_rc)\\n"
            )
            p_init = subprocess.Popen(
                [sys.executable, "-I", "-c", init_runner, sys.argv[1], sys.argv[2], sys.argv[4], sys.argv[4], "proof/x"],
                stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            )
            try:
                init_out, init_err = _communicate_inner(p_init, 3.0, "06_sigterm_init", "06_sigterm_init inner process hung")
                if p_init.returncode == 10:
                    _iraw = _read_inner_res(res_init)
                    _ilines = _iraw[:-1].split("\\n") if _iraw else []
                    _iep = getattr(init_err, "err_proto", None)
                    if (_ilines == [f"{tok_init}:ARMED", f"{tok_init}:FAIL_CANCEL"]
                            and not init_out and not init_err
                            and (_iep is None or _iep == (0, 0, None, False))):
                        raise AssertionError("06_sigterm_init: CancelledBySignal escaped main() during init (R90)")
                    raise _ProbeFault(f"06_sigterm_init exited rc=10 without valid FAIL_CANCEL state lines={_ilines!r} out={init_out[:128]!r} err={init_err[:256]!r}")
                _verify_runner_res(p_init.returncode, "06_sigterm_init", res_init, tok_init, expected_sig=signal.SIGTERM, require_armed=True, err_bytes=init_err, out_bytes=init_out)
            finally:
                _stop_inner(p_init)
                _unlink_quiet(res_init)
                p_init.stdout.close()
                p_init.stderr.close()
            # 6c) R91: When SIG_UNBLOCK fails during cancel cleanup, main() must emit PRECHECK FAULT GIT cancel and return 2 (never implicit None / exit 0).
            res_ub, tok_ub = _make_inner_res(pg_dir, "06_unblock")
            unblock_runner = (
                f"_RP = {res_ub!r}; _TK = {tok_ub!r}\\n"
                "def _w(tag, msg=''):\\n"
                "    try:\\n"
                "        with open(_RP, 'a', encoding='utf-8') as _f:\\n"
                "            _f.write(_TK + ':' + tag + (':' + msg if msg else '') + chr(10)); _f.flush()\\n"
                "    except BaseException:\\n"
                "        import os as _os_res\\n"
                "        _os_res._exit(125)\\n"
                "try:\\n"
                "    import errno, os, runpy, signal, sys\\n"
                "    m = runpy.run_path(sys.argv[1])\\n"
                "    g = m['main'].__globals__\\n"
                "    orig_pm = g['signal'].pthread_sigmask\\n"
                "    def deny_unblock(how, sigs):\\n"
                "        if how == signal.SIG_UNBLOCK and len(sigs) == 1:\\n"
                "            raise PermissionError(errno.EPERM, 'Operation not permitted')\\n"
                "        return orig_pm(how, sigs)\\n"
                "    g['signal'].pthread_sigmask = deny_unblock\\n"
                "    def trigger_cancel(*a, **kw):\\n"
                "        os.kill(os.getpid(), signal.SIGTERM)\\n"
                "        raise AssertionError('SIGTERM did not interrupt check')\\n"
                "    g['check'] = trigger_cancel\\n"
                "    _rc = m['main'](sys.argv[1:])\\n"
                "    if _rc is None:\\n"
                "        _w('FAIL_NONE')\\n"
                "    else:\\n"
                "        _w('MAIN_RC', str(_rc))\\n"
                "except BaseException as _exc:\\n"
                "    _w('FAULT', f'{type(_exc).__name__}: {_exc}')\\n"
                "    raise SystemExit(125)\\n"
                "raise SystemExit(10 if _rc is None else _rc)\\n"
            )
            p_ub = subprocess.Popen(
                [sys.executable, "-I", "-c", unblock_runner, sys.argv[1], sys.argv[2], sys.argv[4], sys.argv[4], "proof/x"],
                stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            )
            try:
                ub_out, ub_err = _communicate_inner(p_ub, 3.0, "06_sigterm_unblock_fail", "06_sigterm_unblock_fail hung")
                if p_ub.returncode == 10:
                    _uraw = _read_inner_res(res_ub)
                    _ulines = _uraw[:-1].split("\\n") if _uraw else []
                    _uep = getattr(ub_err, "err_proto", None)
                    if (_ulines == [f"{tok_ub}:FAIL_NONE"] and not ub_out and not ub_err
                            and (_uep is None or _uep == (0, 0, None, False))):
                        raise AssertionError("06_sigterm_unblock_fail: main() returned implicit None on SIG_UNBLOCK failure (R91)")
                    raise _ProbeFault(f"06_sigterm_unblock_fail exited rc=10 without valid FAIL_NONE state lines={_ulines!r} out={ub_out[:128]!r} err={ub_err[:256]!r}")
                _verify_runner_res(p_ub.returncode, "06_sigterm_unblock_fail", res_ub, tok_ub, expected_rc=2, expected_fault_code="GIT", err_bytes=ub_err, out_bytes=ub_out)
                assert ub_out == b"", f"unexpected stdout on SIG_UNBLOCK cancel fallback: {ub_out!r}"
                assert b"PRECHECK FAULT GIT cancel " in ub_err, f"missing GIT cancel FAULT on SIG_UNBLOCK failure: {ub_err!r}"
            finally:
                _stop_inner(p_ub)
                _unlink_quiet(res_ub)
                p_ub.stdout.close()
                p_ub.stderr.close()
            # 6d) R94: Failing to install SIGTERM/SIGINT/SIGHUP handler must fail closed with GIT cancel FAULT (rc=2) BEFORE spawning any Git subprocess.
            res_ins, tok_ins = _make_inner_res(pg_dir, "06_ins")
            ins_body = (
                "import errno, os, runpy, signal, sys\\n"
                "m = runpy.run_path(sys.argv[1])\\n"
                "g = m['main'].__globals__\\n"
                "orig_sig = g['signal'].signal\\n"
                "orig_fork = g['os'].fork\\n"
                "orig_open_std = g['open_std_fd']\\n"
                "fork_n = [0]\\n"
                "def count_fork():\\n"
                "    fork_n[0] += 1\\n"
                "    return orig_fork()\\n"
                "def deny_sigterm(sig, hdl):\\n"
                "    if sig == signal.SIGTERM and hdl is g['_raise_cancel']:\\n"
                "        raise PermissionError(errno.EPERM, 'Operation not permitted')\\n"
                "    return orig_sig(sig, hdl)\\n"
                "r_io, w_io = os.pipe()\\n"
                "r_ie, w_ie = os.pipe()\\n"
                "g['signal'].signal = deny_sigterm\\n"
                "g['os'].fork = count_fork\\n"
                "g['open_std_fd'] = lambda fd: w_io if fd == 1 else (w_ie if fd == 2 else orig_open_std(fd))\\n"
                "try:\\n"
                "    rc_ins = m['main']([sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[3], 'proof/x'])\\n"
                "    os.close(w_io); w_io = None\\n"
                "    os.close(w_ie); w_ie = None\\n"
                "    out_ins = os.read(r_io, 4096)\\n"
                "    err_ins = os.read(r_ie, 4096)\\n"
                "    assert rc_ins == 2, f'expected rc=2 when SIGTERM handler install fails, got {rc_ins}'\\n"
                "    assert fork_n[0] == 0, f'Git subprocess launched despite SIGTERM handler install failure: {fork_n[0]}'\\n"
                "    assert out_ins == b'', f'unexpected stdout when cancel handler install failed: {out_ins!r}'\\n"
                "    assert b'PRECHECK FAULT GIT cancel ' in err_ins, f'missing GIT cancel FAULT on handler install failure: {err_ins!r}'\\n"
                "finally:\\n"
                "    g['signal'].signal = orig_sig\\n"
                "    g['os'].fork = orig_fork\\n"
                "    g['open_std_fd'] = orig_open_std\\n"
                "    os.close(r_io); os.close(r_ie)\\n"
                "    if w_io is not None: os.close(w_io)\\n"
                "    if w_ie is not None: os.close(w_ie)\\n"
            )
            p_ins = subprocess.Popen(
                [sys.executable, "-I", "-c", _wrap_assert_script(ins_body, res_ins, tok_ins), sys.argv[1], sys.argv[2], sys.argv[4]],
                stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            )
            try:
                ins_out, ins_err = _communicate_inner(p_ins, 3.0, "06_sigterm_install_fail", "06_sigterm_install_fail hung")
                _verify_assert_res(p_ins.returncode, "06_sigterm_install_fail", res_ins, tok_ins, ins_err, out_bytes=ins_out)
            finally:
                _stop_inner(p_ins)
                _unlink_quiet(res_ins)
                p_ins.stdout.close()
                p_ins.stderr.close()
            # 6e/6f/6g) R95/R96/R97/R98: Inherited SIGTERM=SIG_IGN and blocked SIGTERM must both be deliverable during check(),
            # during final cleanup (pending while blocked), and during stdout backpressure in emit(GREEN), without ever emitting GREEN;
            # startup SIG_UNBLOCK failure must fail closed with 0 Git spawns.
            res_c59, tok_c59 = _make_inner_res(pg_dir, "06_c59")
            c59_body = (
                "import errno, fcntl, os, runpy, signal, subprocess, sys, time\\n"
                "m = runpy.run_path(sys.argv[1])\\n"
                "g = m['main'].__globals__\\n"
                "want_s = os.fsencode(sys.argv[3])\\n"
                "orig_sig = g['signal'].signal\\n"
                "orig_pm = g['signal'].pthread_sigmask\\n"
                "orig_fork = g['os'].fork\\n"
                "orig_open_std = g['open_std_fd']\\n"
                "orig_check = g['check']\\n"
                "def _drain_eof(fd):\\n"
                "    buf = []\\n"
                "    while True:\\n"
                "        ch = os.read(fd, 4096)\\n"
                "        if not ch: break\\n"
                "        buf.append(ch)\\n"
                "    return b''.join(buf)\\n"
                "want_green_s = b'PRECHECK GREEN OK ' + want_s + b' role=proof' + bytes([10])\\n"
                "# (0) R118: Linux PID 1 (os.getpid() == 1) must fail closed with GIT pid1 FAULT (rc=2), 0 forks, 0 stdout.\\n"
                "orig_getpid = g['os'].getpid\\n"
                "fork_p1 = [0]\\n"
                "def count_fork_p1(): fork_p1[0] += 1; return orig_fork()\\n"
                "rp1o, wp1o = os.pipe(); rp1e, wp1e = os.pipe()\\n"
                "try:\\n"
                "    g['os'].getpid = lambda: 1\\n"
                "    g['os'].fork = count_fork_p1\\n"
                "    g['open_std_fd'] = lambda fd: wp1o if fd == 1 else (wp1e if fd == 2 else orig_open_std(fd))\\n"
                "    rc_p1 = m['main']([sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[3], 'proof/x'])\\n"
                "    os.close(wp1o); wp1o = None; os.close(wp1e); wp1e = None\\n"
                "    out_p1 = _drain_eof(rp1o); err_p1 = _drain_eof(rp1e)\\n"
                "    assert rc_p1 == 2 and fork_p1[0] == 0 and out_p1 == b'' and b'PRECHECK FAULT GIT pid1 ' in err_p1, f'PID 1 was not rejected (R118): rc={rc_p1} fork={fork_p1[0]} out={out_p1!r} err={err_p1!r}'\\n"
                "finally:\\n"
                "    g['os'].getpid = orig_getpid; g['os'].fork = orig_fork; g['open_std_fd'] = orig_open_std\\n"
                "    os.close(rp1o); os.close(rp1e)\\n"
                "    if wp1o is not None: os.close(wp1o)\\n"
                "    if wp1e is not None: os.close(wp1e)\\n"
                "# (1) Inherited SIGTERM=SIG_IGN: green run must install _raise_cancel during check(), emit exact GREEN line and empty stderr.\\n"
                "seen_hdl = []\\n"
                "signal.signal(signal.SIGTERM, signal.SIG_IGN)\\n"
                "r1o, w1o = os.pipe(); r1e, w1e = os.pipe()\\n"
                "try:\\n"
                "    def check_seen_hdl(*a, **kw):\\n"
                "        seen_hdl.append(signal.getsignal(signal.SIGTERM))\\n"
                "        return want_s, b'proof'\\n"
                "    g['check'] = check_seen_hdl\\n"
                "    g['open_std_fd'] = lambda fd: w1o if fd == 1 else (w1e if fd == 2 else orig_open_std(fd))\\n"
                "    rc1 = m['main']([sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[3], 'proof/x'])\\n"
                "    os.close(w1o); w1o = None; os.close(w1e); w1e = None\\n"
                "    out1 = _drain_eof(r1o); err1 = _drain_eof(r1e)\\n"
                "    assert rc1 == 0, f'inherited SIG_IGN green run failed: rc={rc1} out={out1!r} err={err1!r}'\\n"
                "    assert out1 == want_green_s and err1 == b'', f'inherited SIG_IGN unexpected output (R95): out={out1!r} err={err1!r}'\\n"
                "    assert seen_hdl == [g['_raise_cancel']], f'SIGTERM=SIG_IGN skipped cancel handler registration (R95): {seen_hdl!r}'\\n"
                "finally:\\n"
                "    g['check'] = orig_check; g['open_std_fd'] = orig_open_std\\n"
                "    signal.signal(signal.SIGTERM, signal.SIG_DFL)\\n"
                "    os.close(r1o); os.close(r1e)\\n"
                "    if w1o is not None: os.close(w1o)\\n"
                "    if w1e is not None: os.close(w1e)\\n"
                "# (2) Inherited blocked SIGTERM: check() must run with SIGTERM unblocked, emit exact GREEN line and empty stderr; startup SIG_UNBLOCK EPERM must fail closed with 0 forks.\\n"
                "seen_blk = []\\n"
                "saved_m = orig_pm(signal.SIG_BLOCK, {signal.SIGTERM})\\n"
                "r2o, w2o = os.pipe(); r2e, w2e = os.pipe()\\n"
                "try:\\n"
                "    def check_unblocked(*a, **kw):\\n"
                "        seen_blk.append(signal.SIGTERM in orig_pm(signal.SIG_BLOCK, set()))\\n"
                "        return want_s, b'proof'\\n"
                "    g['check'] = check_unblocked\\n"
                "    g['open_std_fd'] = lambda fd: w2o if fd == 1 else (w2e if fd == 2 else orig_open_std(fd))\\n"
                "    rc2 = m['main']([sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[3], 'proof/x'])\\n"
                "    os.close(w2o); w2o = None; os.close(w2e); w2e = None\\n"
                "    out2 = _drain_eof(r2o); err2 = _drain_eof(r2e)\\n"
                "    assert rc2 == 0, f'inherited blocked SIGTERM green run failed: rc={rc2} out={out2!r} err={err2!r}'\\n"
                "    assert out2 == want_green_s and err2 == b'', f'inherited blocked SIGTERM unexpected output (R96): out={out2!r} err={err2!r}'\\n"
                "    assert seen_blk == [False], f'SIGTERM stayed blocked during check() (R96): {seen_blk!r}'\\n"
                "finally:\\n"
                "    g['check'] = orig_check; g['open_std_fd'] = orig_open_std\\n"
                "    orig_pm(signal.SIG_SETMASK, saved_m)\\n"
                "    os.close(r2o); os.close(r2e)\\n"
                "    if w2o is not None: os.close(w2o)\\n"
                "    if w2e is not None: os.close(w2e)\\n"
                "fork_u = [0]\\n"
                "def count_fork_u(): fork_u[0] += 1; return orig_fork()\\n"
                "def deny_start_unblock(how, sigs):\\n"
                "    if how == signal.SIG_UNBLOCK:\\n"
                "        raise PermissionError(errno.EPERM, 'Operation not permitted')\\n"
                "    return orig_pm(how, sigs)\\n"
                "r3o, w3o = os.pipe(); r3e, w3e = os.pipe()\\n"
                "try:\\n"
                "    g['signal'].pthread_sigmask = deny_start_unblock\\n"
                "    g['os'].fork = count_fork_u\\n"
                "    g['open_std_fd'] = lambda fd: w3o if fd == 1 else (w3e if fd == 2 else orig_open_std(fd))\\n"
                "    rc3 = m['main']([sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[3], 'proof/x'])\\n"
                "    os.close(w3o); w3o = None; os.close(w3e); w3e = None\\n"
                "    out3 = _drain_eof(r3o); err3 = _drain_eof(r3e)\\n"
                "    assert rc3 == 2 and fork_u[0] == 0 and out3 == b'' and b'PRECHECK FAULT GIT cancel ' in err3, f'startup SIG_UNBLOCK EPERM did not fail closed: rc={rc3} fork={fork_u[0]} out={out3!r} err={err3!r}'\\n"
                "finally:\\n"
                "    g['signal'].pthread_sigmask = orig_pm; g['os'].fork = orig_fork; g['open_std_fd'] = orig_open_std\\n"
                "    os.close(r3o); os.close(r3e)\\n"
                "    if w3o is not None: os.close(w3o)\\n"
                "    if w3e is not None: os.close(w3e)\\n"
            )
            p_c59 = subprocess.Popen(
                [sys.executable, "-I", "-c", _wrap_assert_script(c59_body, res_c59, tok_c59), sys.argv[1], sys.argv[2], sys.argv[4]],
                stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            )
            try:
                c59_out, c59_err = _communicate_inner(p_c59, 8.0, "06_sigterm_r59_cancel", "06_sigterm_r59_cancel hung")
                _verify_assert_res(p_c59.returncode, "06_sigterm_r59_cancel", res_c59, tok_c59, c59_err, out_bytes=c59_out)
            finally:
                _stop_inner(p_c59)
                _unlink_quiet(res_c59)
                p_c59.stdout.close()
                p_c59.stderr.close()
            # (3) R97: SIGTERM arriving during final cleanup while blocked (under inherited SIG_IGN or blocked SIGTERM) must terminate with -SIGTERM and ZERO GREEN.
            for mode in ("ign", "blk"):
                res_cl, tok_cl = _make_inner_res(pg_dir, f"06_r97_{mode}")
                child_cl = _wrap_main_runner(res_cl, tok_cl, [
                    "import os, runpy, signal, sys",
                    "if sys.argv[4] == 'ign': signal.signal(signal.SIGTERM, signal.SIG_IGN)",
                    "else: signal.pthread_sigmask(signal.SIG_BLOCK, {signal.SIGTERM})",
                    "m = runpy.run_path(sys.argv[1])",
                    "g = m['main'].__globals__",
                    "want_c = os.fsencode(sys.argv[3])",
                    "g['check'] = lambda *a, **kw: (want_c, b'proof')",
                    "orig_cl = g['cleanup_active_procs']",
                    "sent = [False]",
                    "def send_during_cleanup():",
                    "    orig_cl()",
                    "    if not sent[0]:",
                    "        sent[0] = True",
                    "        os.kill(os.getpid(), signal.SIGTERM)",
                    "g['cleanup_active_procs'] = send_during_cleanup",
                ])
                p_cl = subprocess.Popen(
                    [sys.executable, "-I", "-c", child_cl, sys.argv[1], sys.argv[2], sys.argv[4], mode],
                    stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                )
                try:
                    co, ce = _communicate_inner(p_cl, 3.0, f"06_r97_{mode}", f"06_r97_{mode} subprocess hung")
                    _verify_runner_res(p_cl.returncode, f"06_r97_{mode}", res_cl, tok_cl, expected_sig=signal.SIGTERM, require_enter=True, err_bytes=ce, out_bytes=co)
                    assert co == b"", f"cleanup pending SIGTERM ({mode}) leaked stdout (R97): {co!r}"
                finally:
                    _stop_inner(p_cl)
                    _unlink_quiet(res_cl)
                    p_cl.stdout.close()
                    p_cl.stderr.close()
            # (4) R98: SIGTERM arriving during stdout backpressure in emit(GREEN) (under inherited SIG_IGN or blocked SIGTERM) must terminate with -SIGTERM and ZERO GREEN.
            for mode in ("ign", "blk"):
                r_bp, w_bp = os.pipe()
                r_rd, w_rd = os.pipe()
                res_bp, tok_bp = _make_inner_res(pg_dir, f"06_r98_{mode}")
                try:
                    fl = fcntl.fcntl(w_bp, fcntl.F_GETFL)
                    fcntl.fcntl(w_bp, fcntl.F_SETFL, fl | os.O_NONBLOCK)
                    filled_bp = 0
                    try:
                        while True:
                            filled_bp += os.write(w_bp, b"Z" * 4096)
                    except BlockingIOError:
                        pass
                    fcntl.fcntl(w_bp, fcntl.F_SETFL, fl)
                    child_bp = _wrap_main_runner(res_bp, tok_bp, [
                        "import os, runpy, signal, sys",
                        "if sys.argv[4] == 'ign': signal.signal(signal.SIGTERM, signal.SIG_IGN)",
                        "else: signal.pthread_sigmask(signal.SIG_BLOCK, {signal.SIGTERM})",
                        "m = runpy.run_path(sys.argv[1])",
                        "g = m['main'].__globals__",
                        "g['STDOUT_WRITE_TIMEOUT_SEC'] = 0.4",
                        "want_c = os.fsencode(sys.argv[3])",
                        "g['check'] = lambda *a, **kw: (want_c, b'proof')",
                        "orig_emit = g['emit']",
                        "ready_fd = int(sys.argv[5])",
                        "def notify_emit(fd, kind, *a, **kw):",
                        "    if kind == b'GREEN':",
                        "        os.write(ready_fd, b'R')",
                        "        os.close(ready_fd)",
                        "    return orig_emit(fd, kind, *a, **kw)",
                        "g['emit'] = notify_emit",
                    ])
                    p_bp = subprocess.Popen(
                        [sys.executable, "-I", "-c", child_bp, sys.argv[1], sys.argv[2], sys.argv[4], mode, str(w_rd)],
                        stdout=w_bp, stderr=subprocess.PIPE, pass_fds=(w_rd,),
                    )
                    os.close(w_rd); w_rd = None
                    os.close(w_bp); w_bp = None
                    try:
                        assert os.read(r_rd, 1) == b"R", f"backpressure child ({mode}) did not reach emit(GREEN)"
                        time.sleep(0.05)
                        os.kill(p_bp.pid, signal.SIGTERM)
                        extra_bp, bp_err = _communicate_inner_custom_out(p_bp, 3.0, f"06_r98_{mode}", f"backpressure SIGTERM ({mode}) hung without cancelling (R98)", r_bp, b"Z" * filled_bp)
                        _verify_runner_res(p_bp.returncode, f"06_r98_{mode}", res_bp, tok_bp, expected_sig=signal.SIGTERM, require_enter=True, err_bytes=bp_err, out_bytes=extra_bp)
                        assert extra_bp == b"", f"backpressure SIGTERM ({mode}) leaked stdout (R98): {extra_bp[:128]!r}"
                    finally:
                        _stop_inner(p_bp)
                        p_bp.stderr.close()
                finally:
                    _unlink_quiet(res_bp)
                    os.close(r_bp); os.close(r_rd)
                    if w_bp is not None: os.close(w_bp)
                    if w_rd is not None: os.close(w_rd)
            # (5) R112: Consecutive cancel signals (SIGTERM followed by SIGINT during stack unwinding before main()'s except handler) must NOT re-raise to abort cleanup_active_procs() or replace -SIGTERM.
            pid_112 = os.path.join(pg_dir, f"precheck-r112-{os.getpid()}.pid")
            _unlink_quiet(pid_112)
            res_112, tok_112 = _make_inner_res(pg_dir, "06_r112")
            child_112 = _wrap_main_runner(res_112, tok_112, [
                "import os, runpy, signal, sys, time",
                "m = runpy.run_path(sys.argv[1])",
                "g = m['main'].__globals__",
                "pid_file = sys.argv[4]",
                "def mock_check(*a, **kw):",
                "    bg = g['spawn_process']([os.fsencode(sys.executable), b'-I', b'-c', ('import os, time; open(' + repr(pid_file) + ', chr(119)).write(str(os.getpid())); time.sleep(30)').encode()])",
                "    for _ in range(100):",
                "        if os.path.exists(pid_file) and open(pid_file).read().strip().isdigit(): break",
                "        time.sleep(0.02)",
                "    try:",
                "        os.kill(os.getpid(), signal.SIGTERM)",
                "    finally:",
                "        os.kill(os.getpid(), signal.SIGINT)",
                "    return (os.fsencode(sys.argv[3]), b'proof')",
                "g['check'] = mock_check",
            ])
            p_112 = subprocess.Popen(
                [sys.executable, "-I", "-c", child_112, sys.argv[1], sys.argv[2], sys.argv[4], pid_112],
                stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            )
            try:
                o112, e112 = _communicate_inner(p_112, 4.0, "06_r112_dual_cancel", "06_r112_dual_cancel subprocess hung")
                _verify_runner_res(p_112.returncode, "06_r112_dual_cancel", res_112, tok_112, expected_sig=signal.SIGTERM, allowed_sigs=(signal.SIGINT,), require_enter=True, err_bytes=e112, out_bytes=o112)
                assert o112 == b"", f"R112 leaked stdout: {o112!r}"
                assert os.path.exists(pid_112), "R112 child never started active subprocess"
                wait_dead(pid_112, "r112-dual-cancel")
            finally:
                _stop_inner(p_112)
                _unlink_quiet(res_112)
                p_112.stdout.close()
                p_112.stderr.close()
                _unlink_quiet(pid_112)

        _run_forked_probe('06_sigterm_cleanup', _probe_fn_06_sigterm_cleanup)
        def _probe_fn_07_blocking_pipe_sigalrm():
            # 7) Full blocking pipe: SIGALRM must break blocking os.write directly without poll() and without setting O_NONBLOCK.
            r_t, w_t = os.pipe()
            try:
                import errno as _errno
                fl = fcntl.fcntl(w_t, fcntl.F_GETFL)
                fcntl.fcntl(w_t, fcntl.F_SETFL, fl | os.O_NONBLOCK)
                try:
                    while True:
                        os.write(w_t, b"t" * 4096)
                except BlockingIOError:
                    pass
                fcntl.fcntl(w_t, fcntl.F_SETFL, fl)
                t2 = time.monotonic()
                err_write = m["write_bounded_fd"](w_t, b"q" * 8192, deadline=t2 + 0.05)
                assert isinstance(err_write, OSError) and err_write.errno == _errno.ETIMEDOUT and time.monotonic() - t2 < 0.5, (
                    f"blocking write not interrupted by SIGALRM: {err_write!r}"
                )
                assert (fcntl.fcntl(w_t, fcntl.F_GETFL) & os.O_NONBLOCK) == 0, "O_NONBLOCK leaked onto shared fd"
                # When caller owns SIGALRM/ITIMER_REAL (custom handler, active timer, or blocked/pending SIGALRM),
                # write_bounded_fd must fail closed (ETIMEDOUT) WITHOUT mutating signal handler, mask, pending set, or timer.
                orig_alrm_07 = signal.getsignal(signal.SIGALRM)
                orig_psig_07 = g["signal"].pthread_sigmask
                orig_sig_07 = g["signal"].signal
                try:
                    # (a) Active caller ITIMER_REAL (5.0, 0.5) with SIG_IGN: must NOT be overwritten or canceled!
                    signal.signal(signal.SIGALRM, signal.SIG_IGN)
                    signal.setitimer(signal.ITIMER_REAL, 5.0, 0.5)
                    t_act = time.monotonic()
                    err_act = m["write_bounded_fd"](w_t, b"q" * 8192, idle_timeout=0.3)
                    assert isinstance(err_act, OSError) and err_act.errno == _errno.ETIMEDOUT, f"active-timer write did not return ETIMEDOUT: {err_act!r}"
                    assert time.monotonic() - t_act < 0.2, "active-timer write blocked instead of failing fast without touching ITIMER_REAL"
                    rem1, int1 = signal.getitimer(signal.ITIMER_REAL)
                    assert rem1 > 0.5 and abs(int1 - 0.5) < 0.01, f"active caller ITIMER_REAL overwritten or canceled: {(rem1, int1)!r}"
                    signal.setitimer(signal.ITIMER_REAL, 0.0, 0.0)

                    # (b) Custom caller SIGALRM handler (even with getitimer == (0, 0)): signal.signal must NOT be called to replace it!
                    caller_fired_at = []
                    def caller_alrm_handler(signum, frame):
                        caller_fired_at.append(time.monotonic())
                    signal.signal(signal.SIGALRM, caller_alrm_handler)
                    sig_replace_calls = []
                    def spy_signal(sig, hdl):
                        if sig == signal.SIGALRM:
                            sig_replace_calls.append(hdl)
                        return orig_sig_07(sig, hdl)
                    g["signal"].signal = spy_signal
                    try:
                        err_ch = m["write_bounded_fd"](w_t, b"q", idle_timeout=0.05)
                        assert isinstance(err_ch, OSError) and err_ch.errno == _errno.ETIMEDOUT, f"custom-handler write did not return ETIMEDOUT: {err_ch!r}"
                        assert not sig_replace_calls, f"write_bounded_fd replaced custom caller SIGALRM handler: {sig_replace_calls!r}"
                        assert orig_sig_07(signal.SIGALRM, caller_alrm_handler) is caller_alrm_handler
                    finally:
                        g["signal"].signal = orig_sig_07

                    # (d) pthread_sigmask raising EPERM during readiness check: must return ETIMEDOUT without touching SIGALRM handler!
                    signal.signal(signal.SIGALRM, signal.SIG_IGN)
                    def fail_psig(how, sigs):
                        raise PermissionError(_errno.EPERM, "Operation not permitted")
                    g["signal"].pthread_sigmask = fail_psig
                    try:
                        err_rb = m["write_bounded_fd"](w_t, b"q", idle_timeout=0.05)
                        assert isinstance(err_rb, OSError) and err_rb.errno == _errno.ETIMEDOUT, f"psigmask EPERM did not return ETIMEDOUT: {err_rb!r}"
                        assert signal.getsignal(signal.SIGALRM) == signal.SIG_IGN, "SIGALRM handler mutated on pthread_sigmask EPERM"
                    finally:
                        g["signal"].pthread_sigmask = orig_psig_07

                    # (e) Missing setitimer with pthread_kill available + active caller ITIMER_REAL: getitimer must still be checked and refuse SIGALRM borrow!
                    import types as _types
                    orig_sig_mod_07 = g["signal"]
                    try:
                        signal.signal(signal.SIGALRM, signal.SIG_IGN)
                        signal.setitimer(signal.ITIMER_REAL, 5.0, 0.5)
                        noset_calls = []
                        def spy_noset_signal(sig, hdl):
                            if sig == signal.SIGALRM:
                                noset_calls.append(hdl)
                            return orig_sig_07(sig, hdl)
                        ns_noset = _types.SimpleNamespace(**{k: getattr(orig_sig_mod_07, k) for k in dir(orig_sig_mod_07) if k != "setitimer"})
                        ns_noset.signal = spy_noset_signal
                        g["signal"] = ns_noset
                        t_noset = time.monotonic()
                        err_noset = m["write_bounded_fd"](w_t, b"q" * 8192, idle_timeout=0.3)
                        assert isinstance(err_noset, OSError) and err_noset.errno == _errno.ETIMEDOUT, f"missing-setitimer active-timer did not return ETIMEDOUT: {err_noset!r}"
                        assert time.monotonic() - t_noset < 0.2, "missing-setitimer active-timer blocked instead of failing fast"
                        assert not noset_calls, f"write_bounded_fd replaced SIGALRM handler despite active timer when setitimer absent: {noset_calls!r}"
                        rem2, int2 = orig_sig_mod_07.getitimer(signal.ITIMER_REAL)
                        assert rem2 > 0.5 and abs(int2 - 0.5) < 0.01, f"active timer disturbed when setitimer absent: {(rem2, int2)!r}"
                        orig_sig_mod_07.setitimer(signal.ITIMER_REAL, 0.0, 0.0)

                        # (f) Missing getitimer with pthread_kill available: cannot prove timer idle -> must refuse SIGALRM borrow without calling signal.signal!
                        noget_calls = []
                        def spy_noget_signal(sig, hdl):
                            if sig == signal.SIGALRM:
                                noget_calls.append(hdl)
                            return orig_sig_07(sig, hdl)
                        ns_noget = _types.SimpleNamespace(**{k: getattr(orig_sig_mod_07, k) for k in dir(orig_sig_mod_07) if k != "getitimer"})
                        ns_noget.signal = spy_noget_signal
                        g["signal"] = ns_noget
                        err_noget = m["write_bounded_fd"](w_t, b"q", idle_timeout=0.05)
                        assert isinstance(err_noget, OSError) and err_noget.errno == _errno.ETIMEDOUT, f"missing-getitimer did not return ETIMEDOUT: {err_noget!r}"
                        assert not noget_calls, f"write_bounded_fd replaced SIGALRM handler when getitimer absent: {noget_calls!r}"

                        # (g) getitimer raising EPERM with pthread_kill available: must refuse SIGALRM borrow without calling signal.signal!
                        eperm_get_calls = []
                        def spy_eperm_get_signal(sig, hdl):
                            if sig == signal.SIGALRM:
                                eperm_get_calls.append(hdl)
                            return orig_sig_07(sig, hdl)
                        def deny_getitimer(which):
                            raise PermissionError(_errno.EPERM, "Operation not permitted")
                        ns_eget = _types.SimpleNamespace(**{k: getattr(orig_sig_mod_07, k) for k in dir(orig_sig_mod_07)})
                        ns_eget.getitimer = deny_getitimer
                        ns_eget.signal = spy_eperm_get_signal
                        g["signal"] = ns_eget
                        err_eget = m["write_bounded_fd"](w_t, b"q", idle_timeout=0.05)
                        assert isinstance(err_eget, OSError) and err_eget.errno == _errno.ETIMEDOUT, f"getitimer EPERM did not return ETIMEDOUT: {err_eget!r}"
                        assert not eperm_get_calls, f"write_bounded_fd replaced SIGALRM handler on getitimer EPERM: {eperm_get_calls!r}"
                    finally:
                        g["signal"] = orig_sig_mod_07
                        signal.setitimer(signal.ITIMER_REAL, 0.0, 0.0)

                    # (h) R93: SIGALRM firing AFTER kernel write(2) succeeded and BEFORE return/assignment to written MUST NOT misclassify written GREEN line as ETIMEDOUT!
                    signal.signal(signal.SIGALRM, signal.SIG_IGN)
                    r_ok, w_ok = os.pipe()
                    orig_raw_w = g.get("_raw_write_once")
                    orig_os_w = g["os"].write
                    try:
                        def post_write_alrm_raw(fd, buf):
                            n = orig_raw_w(fd, buf)
                            if fd == w_ok:
                                os.kill(os.getpid(), signal.SIGALRM)
                            return n
                        def post_write_alrm_os(fd, buf):
                            n = orig_os_w(fd, buf)
                            if fd == w_ok:
                                os.kill(os.getpid(), signal.SIGALRM)
                            return n
                        if orig_raw_w is not None:
                            g["_raw_write_once"] = post_write_alrm_raw
                        g["os"].write = post_write_alrm_os
                        green_msg = b"PRECHECK GREEN OK " + want + b" role=proof\\n"
                        err_pw = m["write_bounded_fd"](w_ok, green_msg, idle_timeout=0.5)
                        assert err_pw is None, f"SIGALRM after successful write(2) misclassified GREEN as failure (R93): {err_pw!r}"
                        os.close(w_ok); w_ok = None
                        assert os.read(r_ok, 4096) == green_msg, "post-write SIGALRM corrupted GREEN payload"
                    finally:
                        if orig_raw_w is not None:
                            g["_raw_write_once"] = orig_raw_w
                        g["os"].write = orig_os_w
                        os.close(r_ok)
                        if w_ok is not None:
                            os.close(w_ok)

                    # (i) R100: Failing to disarm ITIMER_REAL or restore SIGALRM handler in _write_bounded must propagate error to caller and never restore SIG_DFL while timer remains armed.
                    orig_setit_07 = g["signal"].setitimer
                    r_r1, w_r1 = os.pipe()
                    try:
                        signal.signal(signal.SIGALRM, signal.SIG_DFL)
                        def deny_disarm(which, sec, iv=0.0):
                            if sec == 0.0 and iv == 0.0:
                                raise PermissionError(_errno.EPERM, "Operation not permitted")
                            return orig_setit_07(which, sec, iv)
                        g["signal"].setitimer = deny_disarm
                        try:
                            tot_d, err_d = m["_write_bounded"](w_r1, b"ok", idle_timeout=0.5)
                        except OSError as _ed:
                            raise AssertionError(f"_write_bounded leaked uncaught setitimer disarm error: {_ed!r}")
                        assert tot_d == 2, f"unexpected written count on disarm EPERM: {tot_d}"
                        assert isinstance(err_d, OSError) and err_d.errno == _errno.EPERM, f"_write_bounded swallowed setitimer disarm EPERM (R100): {err_d!r}"
                        assert signal.getsignal(signal.SIGALRM) is g["_noop_write_alarm"], f"SIG_DFL restored while ITIMER_REAL still armed (R100): {signal.getsignal(signal.SIGALRM)!r}"
                    finally:
                        g["signal"].setitimer = orig_setit_07
                        orig_setit_07(signal.ITIMER_REAL, 0.0, 0.0)
                        signal.signal(signal.SIGALRM, signal.SIG_IGN)
                        os.close(r_r1)
                        os.close(w_r1)
                    r_r2, w_r2 = os.pipe()
                    try:
                        signal.signal(signal.SIGALRM, signal.SIG_IGN)
                        def deny_restore_alrm(sig, hdl):
                            if sig == signal.SIGALRM and hdl == signal.SIG_IGN:
                                raise PermissionError(_errno.EPERM, "Operation not permitted")
                            return orig_sig_07(sig, hdl)
                        g["signal"].signal = deny_restore_alrm
                        tot_h, err_h = m["_write_bounded"](w_r2, b"ok", idle_timeout=0.5)
                        assert tot_h == 2, f"unexpected written count on SIGALRM restore EPERM: {tot_h}"
                        assert isinstance(err_h, OSError) and err_h.errno == _errno.EPERM, f"_write_bounded swallowed SIGALRM restore EPERM (R100): {err_h!r}"
                    finally:
                        g["signal"].signal = orig_sig_07
                        orig_setit_07(signal.ITIMER_REAL, 0.0, 0.0)
                        signal.signal(signal.SIGALRM, signal.SIG_IGN)
                        os.close(r_r2)
                        os.close(w_r2)

                    # (j) R105: Once main() commits a complete atomic GREEN line to stdout, a post-write setitimer(0,0) or SIGALRM restore failure must exit 0 (never contradictory GREEN + FAULT + rc=2), while a dirty SIGALRM state left before GREEN emit still fails closed with rc=2 and zero stdout.
                    orig_chk_105 = g["check"]
                    orig_std_105 = g["open_std_fd"]
                    want_green_105 = b"PRECHECK GREEN OK " + want + b" role=proof\\n"
                    try:
                        g["check"] = lambda *a, **kw: (want, b"proof")
                        # (j1) setitimer(0, 0) fails after full GREEN write -> rc=0, exact GREEN, zero FAULT, _noop_write_alarm preserved.
                        r_g1, w_g1 = os.pipe()
                        r_ge1, w_ge1 = os.pipe()
                        try:
                            signal.signal(signal.SIGALRM, signal.SIG_DFL)
                            g["open_std_fd"] = lambda fd: w_g1 if fd == 1 else (w_ge1 if fd == 2 else orig_std_105(fd))
                            def deny_disarm_105(which, sec, iv=0.0):
                                if sec == 0.0 and iv == 0.0:
                                    raise PermissionError(_errno.EPERM, "Operation not permitted")
                                return orig_setit_07(which, sec, iv)
                            g["signal"].setitimer = deny_disarm_105
                            rc_g1 = m["main"]([sys.argv[1], sys.argv[2], sys.argv[4], sys.argv[4], "proof/x"])
                            os.close(w_g1); w_g1 = None
                            os.close(w_ge1); w_ge1 = None
                            out_g1 = os.read(r_g1, 4096)
                            err_g1 = os.read(r_ge1, 4096)
                            assert rc_g1 == 0, f"full GREEN write with post-write disarm EPERM exited {rc_g1} (R105): out={out_g1!r} err={err_g1!r}"
                            assert out_g1 == want_green_105, f"unexpected stdout in R105(j1): {out_g1!r}"
                            assert err_g1 == b"", f"contradictory stderr FAULT emitted after full GREEN (R105): {err_g1!r}"
                            assert signal.getsignal(signal.SIGALRM) is g["_noop_write_alarm"], f"SIG_DFL restored while ITIMER_REAL armed in R105(j1): {signal.getsignal(signal.SIGALRM)!r}"
                        finally:
                            g["signal"].setitimer = orig_setit_07
                            orig_setit_07(signal.ITIMER_REAL, 0.0, 0.0)
                            signal.signal(signal.SIGALRM, signal.SIG_IGN)
                            os.close(r_g1)
                            if w_g1 is not None: os.close(w_g1)
                            os.close(r_ge1)
                            if w_ge1 is not None: os.close(w_ge1)
                        # (j2) SIGALRM handler restore fails after full GREEN write -> rc=0, exact GREEN, zero FAULT.
                        r_g2, w_g2 = os.pipe()
                        r_ge2, w_ge2 = os.pipe()
                        try:
                            signal.signal(signal.SIGALRM, signal.SIG_IGN)
                            g["open_std_fd"] = lambda fd: w_g2 if fd == 1 else (w_ge2 if fd == 2 else orig_std_105(fd))
                            def deny_restore_105(sig, hdl):
                                if sig == signal.SIGALRM and hdl == signal.SIG_IGN:
                                    raise PermissionError(_errno.EPERM, "Operation not permitted")
                                return orig_sig_07(sig, hdl)
                            g["signal"].signal = deny_restore_105
                            rc_g2 = m["main"]([sys.argv[1], sys.argv[2], sys.argv[4], sys.argv[4], "proof/x"])
                            os.close(w_g2); w_g2 = None
                            os.close(w_ge2); w_ge2 = None
                            out_g2 = os.read(r_g2, 4096)
                            err_g2 = os.read(r_ge2, 4096)
                            assert rc_g2 == 0, f"full GREEN write with post-write SIGALRM restore EPERM exited {rc_g2} (R105): out={out_g2!r} err={err_g2!r}"
                            assert out_g2 == want_green_105, f"unexpected stdout in R105(j2): {out_g2!r}"
                            assert err_g2 == b"", f"contradictory stderr FAULT emitted after full GREEN restore EPERM (R105): {err_g2!r}"
                        finally:
                            g["signal"].signal = orig_sig_07
                            orig_setit_07(signal.ITIMER_REAL, 0.0, 0.0)
                            signal.signal(signal.SIGALRM, signal.SIG_IGN)
                            os.close(r_g2)
                            if w_g2 is not None: os.close(w_g2)
                            os.close(r_ge2)
                            if w_ge2 is not None: os.close(w_ge2)
                        # (j3) Prior write left SIGALRM occupied before GREEN emit -> fails closed BEFORE writing 0 bytes (rc=2, zero stdout).
                        r_g3, w_g3 = os.pipe()
                        r_ge3, w_ge3 = os.pipe()
                        try:
                            signal.signal(signal.SIGALRM, g["_noop_write_alarm"])
                            g["open_std_fd"] = lambda fd: w_g3 if fd == 1 else (w_ge3 if fd == 2 else orig_std_105(fd))
                            rc_g3 = m["main"]([sys.argv[1], sys.argv[2], sys.argv[4], sys.argv[4], "proof/x"])
                            os.close(w_g3); w_g3 = None
                            os.close(w_ge3); w_ge3 = None
                            out_g3 = os.read(r_g3, 4096)
                            err_g3 = os.read(r_ge3, 4096)
                            assert rc_g3 == 2, f"occupied SIGALRM before GREEN emit did not exit 2 (R105): rc={rc_g3} out={out_g3!r} err={err_g3!r}"
                            assert out_g3 == b"" and err_g3 == b"", f"occupied SIGALRM wrote unexpected output before failing (R105): out={out_g3!r} err={err_g3!r}"
                        finally:
                            signal.signal(signal.SIGALRM, signal.SIG_IGN)
                            os.close(r_g3)
                            if w_g3 is not None: os.close(w_g3)
                            os.close(r_ge3)
                            if w_ge3 is not None: os.close(w_ge3)
                        # (k) R109: Fail-closed cancel precedence during GREEN emit (CANCEL_SIGNALS unblocked, SA_RESTART=0):
                        # (k1) real CLI subprocess receiving SIGTERM right after kernel write(2) OR during post-write setitimer(0,0) cleanup MUST exit -SIGTERM (fail-closed, never exit 0 and zero PRECHECK FAULT);
                        # (k2) real CLI subprocess blocked on full stdout pipe receiving SIGTERM followed immediately by reader drain MUST still exit -SIGTERM with ZERO GREEN (no 20ms drain race window);
                        # (k3) real CLI subprocess receiving SIGTERM before write(2) on a WRITABLE stdout pipe MUST exit -SIGTERM with ZERO GREEN.
                        for stage_k1 in ("after_write", "after_disarm"):
                            res_k1, tok_k1 = _make_inner_res(pg_dir, f"07_r109_{stage_k1}")
                            k1_code = _wrap_main_runner(res_k1, tok_k1, [
                                "import os, runpy, signal, sys",
                                "m = runpy.run_path(sys.argv[1])",
                                "g = m['main'].__globals__",
                                "want_c = os.fsencode(sys.argv[3])",
                                "stage = sys.argv[4]",
                                "g['check'] = lambda *a, **kw: (want_c, b'proof')",
                                "if stage == 'after_write':",
                                "    orig_rw = g['_raw_write_once']",
                                "    def post_rw(fd, buf):",
                                "        n = orig_rw(fd, buf)",
                                "        if fd == g['OUT_FD']:",
                                "            os.kill(os.getpid(), signal.SIGTERM)",
                                "        return n",
                                "    g['_raw_write_once'] = post_rw",
                                "else:",
                                "    orig_si = g['signal'].setitimer",
                                "    def post_disarm(which, sec, iv=0.0):",
                                "        res = orig_si(which, sec, iv)",
                                "        if sec == 0.0 and iv == 0.0:",
                                "            os.kill(os.getpid(), signal.SIGTERM)",
                                "        return res",
                                "    g['signal'].setitimer = post_disarm",
                            ])
                            p_k1 = subprocess.Popen(
                                [sys.executable, "-I", "-c", k1_code, sys.argv[1], sys.argv[2], sys.argv[4], stage_k1],
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                            )
                            try:
                                out_k1, err_k1 = _communicate_inner(p_k1, 3.0, f"07_r109_{stage_k1}", f"R109 {stage_k1} subprocess hung")
                                _verify_runner_res(p_k1.returncode, f"07_r109_{stage_k1}", res_k1, tok_k1, expected_sig=signal.SIGTERM, require_enter=True, err_bytes=err_k1, out_bytes=out_k1)
                                assert b"PRECHECK FAULT" not in err_k1, f"post-write SIGTERM ({stage_k1}) emitted contradictory FAULT: {err_k1!r}"
                            finally:
                                _stop_inner(p_k1)
                                _unlink_quiet(res_k1)
                                p_k1.stdout.close()
                                p_k1.stderr.close()
                        # (k2a) Blocked-reader backpressure SIGTERM: reader stays blocked until child exits -> guarantees -SIGTERM AND strictly zero GREEN bytes.
                        # (k2b) Concurrent-drain race: reader drains immediately after SIGTERM -> guarantees fail-closed -SIGTERM (never exit 0, zero FAULT, kills R109 without scheduling flake).
                        for drain_concurrent in (False, True):
                            r_k2, w_k2 = os.pipe()
                            r_k2_rdy, w_k2_rdy = os.pipe()
                            res_k2, tok_k2 = _make_inner_res(pg_dir, f"07_r109_k2_{drain_concurrent}")
                            try:
                                fl_k2 = fcntl.fcntl(w_k2, fcntl.F_GETFL)
                                fcntl.fcntl(w_k2, fcntl.F_SETFL, fl_k2 | os.O_NONBLOCK)
                                filled_k2 = 0
                                try:
                                    while True:
                                        filled_k2 += os.write(w_k2, b"Z" * 4096)
                                except BlockingIOError:
                                    pass
                                fcntl.fcntl(w_k2, fcntl.F_SETFL, fl_k2)
                                k2_code = _wrap_main_runner(res_k2, tok_k2, [
                                    "import os, runpy, sys",
                                    "m = runpy.run_path(sys.argv[1])",
                                    "g = m['main'].__globals__",
                                    "want_c = os.fsencode(sys.argv[3])",
                                    "g['STDOUT_WRITE_TIMEOUT_SEC'] = 0.4",
                                    "g['check'] = lambda *a, **kw: (want_c, b'proof')",
                                    "orig_rw = g['_raw_write_once']",
                                    "rdy_fd = int(sys.argv[4])",
                                    "def notify_rw(fd, buf):",
                                    "    if fd == g['OUT_FD']:",
                                    "        os.write(rdy_fd, b'R')",
                                    "        os.close(rdy_fd)",
                                    "    return orig_rw(fd, buf)",
                                    "g['_raw_write_once'] = notify_rw",
                                ])
                                p_k2 = subprocess.Popen(
                                    [sys.executable, "-I", "-c", k2_code, sys.argv[1], sys.argv[2], sys.argv[4], str(w_k2_rdy)],
                                    stdout=w_k2, stderr=subprocess.PIPE, pass_fds=(w_k2_rdy,),
                                )
                                os.close(w_k2_rdy); w_k2_rdy = None
                                os.close(w_k2); w_k2 = None
                                try:
                                    assert os.read(r_k2_rdy, 1) == b"R", f"k2 child (drain={drain_concurrent}) did not reach _raw_write_once"
                                    time.sleep(0.03)
                                    os.kill(p_k2.pid, signal.SIGTERM)
                                    if not drain_concurrent:
                                        extra_k2, err_k2 = _communicate_inner_custom_out(p_k2, 3.0, "07_r109_k2a", "blocked-reader SIGTERM hung without cancelling (R109 k2a)", r_k2, b"Z" * filled_k2)
                                    else:
                                        time.sleep(0.002)
                                        fl_rk2 = fcntl.fcntl(r_k2, fcntl.F_GETFL)
                                        sel_rk2 = _pselectors.DefaultSelector()
                                        got_k2 = bytearray()
                                        got_k2_eof = False
                                        k2_cap = filled_k2 + 4 * 1024 * 1024
                                        try:
                                            fcntl.fcntl(r_k2, fcntl.F_SETFL, fl_rk2 | os.O_NONBLOCK)
                                            sel_rk2.register(r_k2, _pselectors.EVENT_READ)
                                            k2_end = time.monotonic() + 3.0
                                            while time.monotonic() < k2_end:
                                                try:
                                                    ch_k2 = os.read(r_k2, 65536)
                                                except BlockingIOError:
                                                    rem_k2 = k2_end - time.monotonic()
                                                    if rem_k2 <= 0:
                                                        break
                                                    try:
                                                        sel_rk2.select(min(rem_k2, 0.05))
                                                    except InterruptedError:
                                                        pass
                                                    continue
                                                except InterruptedError:
                                                    continue
                                                except OSError as exc_k2:
                                                    raise _ProbeFault(f"07_r109_k2b custom stdout pipe read failed: {exc_k2}")
                                                if not ch_k2:
                                                    got_k2_eof = True
                                                    break
                                                if len(got_k2) + len(ch_k2) > k2_cap:
                                                    raise _ProbeFault("07_r109_k2b custom stdout pipe exceeded bounded capture cap")
                                                got_k2.extend(ch_k2)
                                        finally:
                                            sel_rk2.close()
                                            try:
                                                fcntl.fcntl(r_k2, fcntl.F_SETFL, fl_rk2)
                                            except (OSError, ValueError):
                                                pass
                                        try:
                                            _, err_k2 = _communicate_inner(p_k2, 3.0 if got_k2_eof else 0.05, "07_r109_k2b", "concurrent-drain SIGTERM hung without cancelling (R109 k2b)")
                                        except _ProbeTimeout:
                                            if not got_k2_eof:
                                                got_k2.extend(_drain_custom_pipe_eof(r_k2, b"", "07_r109_k2b"))
                                            if len(got_k2) < filled_k2 or bytes(got_k2[:filled_k2]) != b"Z" * filled_k2:
                                                raise _ProbeFault(f"07_r109_k2b custom stdout pipe prefill mismatch before timeout len={len(got_k2)} want_prefix={filled_k2}")
                                            extra_to = bytes(got_k2[filled_k2:])
                                            if not _InnerStdoutProtocolValid(extra_to, allow_green=False, allow_red=True):
                                                raise _ProbeFault(f"07_r109_k2b custom stdout emitted invalid or misplaced record before timeout extra={extra_to[:256]!r}")
                                            raise
                                        if not got_k2_eof:
                                            got_k2.extend(_drain_custom_pipe_eof(r_k2, b"", "07_r109_k2b"))
                                        if len(got_k2) < filled_k2 or bytes(got_k2[:filled_k2]) != b"Z" * filled_k2:
                                            raise _ProbeFault(f"07_r109_k2b custom stdout pipe prefill mismatch len={len(got_k2)} want_prefix={filled_k2}")
                                        extra_k2 = bytes(got_k2[filled_k2:])
                                    _verify_runner_res(p_k2.returncode, f"07_r109_k2_{drain_concurrent}", res_k2, tok_k2, expected_sig=signal.SIGTERM, require_enter=True, err_bytes=err_k2, out_bytes=extra_k2)
                                    assert b"PRECHECK FAULT" not in err_k2, f"backpressure SIGTERM (drain={drain_concurrent}) emitted FAULT: {err_k2!r}"
                                    if not drain_concurrent:
                                        assert extra_k2 == b"", f"blocked-reader SIGTERM leaked stdout (R109 k2a): extra={extra_k2!r}"
                                finally:
                                    _stop_inner(p_k2)
                                    p_k2.stderr.close()
                            finally:
                                _unlink_quiet(res_k2)
                                os.close(r_k2); os.close(r_k2_rdy)
                                if w_k2 is not None: os.close(w_k2)
                                if w_k2_rdy is not None: os.close(w_k2_rdy)
                        # (k3) Real CLI subprocess on WRITABLE stdout pipe: SIGTERM delivered before _raw_write_once MUST cancel with -SIGTERM and ZERO GREEN.
                        res_k3, tok_k3 = _make_inner_res(pg_dir, "07_r109_k3")
                        k3_code = _wrap_main_runner(res_k3, tok_k3, [
                            "import os, runpy, signal, sys",
                            "m = runpy.run_path(sys.argv[1])",
                            "g = m['main'].__globals__",
                            "want_c = os.fsencode(sys.argv[3])",
                            "g['check'] = lambda *a, **kw: (want_c, b'proof')",
                            "orig_si = g['signal'].setitimer",
                            "fired = [False]",
                            "def send_before_write(which, sec, iv=0.0):",
                            "    res = orig_si(which, sec, iv)",
                            "    if sec > 0 and not fired[0]:",
                            "        fired[0] = True",
                            "        os.kill(os.getpid(), signal.SIGTERM)",
                            "    return res",
                            "g['signal'].setitimer = send_before_write",
                        ])
                        p_k3 = subprocess.Popen(
                            [sys.executable, "-I", "-c", k3_code, sys.argv[1], sys.argv[2], sys.argv[4]],
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                        )
                        try:
                            out_k3, err_k3 = _communicate_inner(p_k3, 3.0, "07_r109_writable_prewrite", "R109 pre-write subprocess hung")
                            _verify_runner_res(p_k3.returncode, "07_r109_writable_prewrite", res_k3, tok_k3, expected_sig=signal.SIGTERM, require_enter=True, err_bytes=err_k3, out_bytes=out_k3)
                            assert out_k3 == b"", f"pre-write SIGTERM on writable pipe leaked GREEN (R109 k3): {out_k3!r}"
                        finally:
                            _stop_inner(p_k3)
                            _unlink_quiet(res_k3)
                            p_k3.stdout.close()
                            p_k3.stderr.close()
                        # (k4a) R115: main() must hand CANCEL_SIGNALS back to kernel SIG_DFL under SIG_BLOCK before output/return,
                        # so SIGTERM arriving during atexit / interpreter teardown terminates with -SIGTERM (never swallowed by atexit into rc=0).
                        res_k4, tok_k4 = _make_inner_res(pg_dir, "07_r115")
                        k4_code = _wrap_main_runner(res_k4, tok_k4, [
                            "import atexit, os, runpy, signal, sys",
                            "m = runpy.run_path(sys.argv[1])",
                            "g = m['main'].__globals__",
                            "want_c = os.fsencode(sys.argv[3])",
                            "g['check'] = lambda *a, **kw: (want_c, b'proof')",
                            "def _atexit_term():",
                            "    if signal.getsignal(signal.SIGTERM) != signal.SIG_DFL:",
                            "        os.write(2, b'NOT_SIG_DFL')",
                            "    os.kill(os.getpid(), signal.SIGTERM)",
                            "atexit.register(_atexit_term)",
                        ])
                        p_k4 = subprocess.Popen(
                            [sys.executable, "-I", "-c", k4_code, sys.argv[1], sys.argv[2], sys.argv[4]],
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                        )
                        try:
                            out_k4, err_k4 = _communicate_inner(p_k4, 3.0, "07_r115_atexit_sigdfl", "R115 atexit subprocess hung")
                            _verify_runner_res(p_k4.returncode, "07_r115_atexit_sigdfl", res_k4, tok_k4, expected_sig=signal.SIGTERM, require_enter=True, err_bytes=err_k4, out_bytes=out_k4, allow_atexit_cancel_tb=True)
                            assert out_k4 == want_green_105 and err_k4 == b"", f"atexit SIGTERM unexpected output (R115): out={out_k4!r} err={err_k4!r}"
                        finally:
                            _stop_inner(p_k4)
                            _unlink_quiet(res_k4)
                            p_k4.stdout.close()
                            p_k4.stderr.close()
                        # (k4b) R116: Failing to hand CANCEL_SIGNALS back to SIG_DFL must fail closed with GIT cancel FAULT (rc=2) and ZERO GREEN (never return 0).
                        res_k4b, tok_k4b = _make_inner_res(pg_dir, "07_r116_fail")
                        k4b_code = _wrap_main_runner(res_k4b, tok_k4b, [
                            "import errno, os, runpy, signal, sys",
                            "m = runpy.run_path(sys.argv[1])",
                            "g = m['main'].__globals__",
                            "want_c = os.fsencode(sys.argv[3])",
                            "g['check'] = lambda *a, **kw: (want_c, b'proof')",
                            "orig_sig = g['signal'].signal",
                            "def deny_sigdfl(sig, hdl):",
                            "    if sig == signal.SIGTERM and hdl == signal.SIG_DFL:",
                            "        raise PermissionError(errno.EPERM, 'cannot restore SIG_DFL')",
                            "    return orig_sig(sig, hdl)",
                            "g['signal'].signal = deny_sigdfl",
                        ])
                        p_k4b = subprocess.Popen(
                            [sys.executable, "-I", "-c", k4b_code, sys.argv[1], sys.argv[2], sys.argv[4]],
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                        )
                        try:
                            out_k4b, err_k4b = _communicate_inner(p_k4b, 3.0, "07_r116_sigdfl_fail", "R116 SIG_DFL failure subprocess hung")
                            _verify_runner_res(p_k4b.returncode, "07_r116_sigdfl_fail", res_k4b, tok_k4b, expected_rc=2, expected_fault_code="GIT", err_bytes=err_k4b, out_bytes=out_k4b)
                            assert out_k4b == b"", f"SIG_DFL handoff failure emitted GREEN/stdout (R116): {out_k4b!r}"
                            assert b"PRECHECK FAULT GIT cancel " in err_k4b, f"missing GIT cancel FAULT on SIG_DFL handoff failure (R116): {err_k4b!r}"
                        finally:
                            _stop_inner(p_k4b)
                            _unlink_quiet(res_k4b)
                            p_k4b.stdout.close()
                            p_k4b.stderr.close()
                        # (k4c) R116: SIG_DFL handoff must run strictly while CANCEL_SIGNALS are blocked (no unblocked switch race),
                        # and SIGTERM queued in kernel during the switch must terminate with -SIGTERM and ZERO GREEN upon SIG_UNBLOCK.
                        res_k4c, tok_k4c = _make_inner_res(pg_dir, "07_r116_blk")
                        k4c_code = _wrap_main_runner(res_k4c, tok_k4c, [
                            "import os, runpy, signal, sys",
                            "m = runpy.run_path(sys.argv[1])",
                            "g = m['main'].__globals__",
                            "want_c = os.fsencode(sys.argv[3])",
                            "g['check'] = lambda *a, **kw: (want_c, b'proof')",
                            "orig_sig = g['signal'].signal",
                            "orig_pm = g['signal'].pthread_sigmask",
                            "def spy_sigdfl(sig, hdl):",
                            "    if sig == signal.SIGTERM and hdl == signal.SIG_DFL:",
                            "        cur_blk = orig_pm(signal.SIG_BLOCK, set())",
                            "        if signal.SIGTERM not in cur_blk:",
                            "            os.write(2, b'UNBLOCKED_SIG_DFL')",
                            "        else:",
                            "            os.kill(os.getpid(), signal.SIGTERM)",
                            "    return orig_sig(sig, hdl)",
                            "g['signal'].signal = spy_sigdfl",
                        ])
                        p_k4c = subprocess.Popen(
                            [sys.executable, "-I", "-c", k4c_code, sys.argv[1], sys.argv[2], sys.argv[4]],
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                        )
                        try:
                            out_k4c, err_k4c = _communicate_inner(p_k4c, 3.0, "07_r116_blocked_switch", "R116 blocked switch subprocess hung")
                            _verify_runner_res(p_k4c.returncode, "07_r116_blocked_switch", res_k4c, tok_k4c, expected_sig=signal.SIGTERM, require_enter=True, err_bytes=err_k4c, out_bytes=out_k4c)
                            assert b"UNBLOCKED_SIG_DFL" not in err_k4c, f"SIG_DFL handoff ran while SIGTERM was unblocked (R116): err={err_k4c!r}"
                            assert out_k4c == b"", f"SIGTERM queued during blocked SIG_DFL switch leaked stdout (R116): {out_k4c!r}"
                        finally:
                            _stop_inner(p_k4c)
                            _unlink_quiet(res_k4c)
                            p_k4c.stdout.close()
                            p_k4c.stderr.close()
                        # (k4d) R91: When final cleanup_active_procs() fails leaving live ACTIVE_PROCS, main() MUST NOT hand CANCEL_SIGNALS to SIG_DFL;
                        # SIGTERM arriving during emit() must still invoke except CancelledBySignal -> retry cleanup_active_procs() and kill the surviving process-group grandchild (which PR_SET_PDEATHSIG alone cannot kill).
                        pid_k4d = os.path.join(pg_dir, "k4d-active.pid")
                        _unlink_quiet(pid_k4d)
                        res_k4d, tok_k4d = _make_inner_res(pg_dir, "07_r91_active")
                        k4d_gc = f"import os, time; f = open({pid_k4d!r}, 'w'); f.write(str(os.getpid())); f.flush(); f.close(); time.sleep(30)"
                        k4d_child = f"import subprocess, sys, time; subprocess.Popen([sys.executable, '-I', '-c', {k4d_gc!r}]); time.sleep(30)"
                        k4d_code = _wrap_main_runner(res_k4d, tok_k4d, [
                            "import os, runpy, signal, sys, time",
                            "m = runpy.run_path(sys.argv[1])",
                            "g = m['main'].__globals__",
                            "want_c = os.fsencode(sys.argv[3])",
                            f"child_py = {k4d_child!r}",
                            f"pid_file = {pid_k4d!r}",
                            "live_holder = []",
                            "def check_spawn_live(*a, **kw):",
                            "    p_lv = m['spawn_process']([os.fsencode(sys.executable), b'-I', b'-c', child_py.encode('utf-8')])",
                            "    live_holder.append(p_lv)",
                            "    for _ in range(100):",
                            "        if os.path.exists(pid_file) and open(pid_file).read().strip().isdigit(): break",
                            "        time.sleep(0.01)",
                            "    return want_c, b'proof'",
                            "g['check'] = check_spawn_live",
                            "orig_cap = g['cleanup_active_procs']",
                            "cap_calls = [0]",
                            "def fail_first_cap():",
                            "    cap_calls[0] += 1",
                            "    if cap_calls[0] == 1:",
                            "        raise m['Fault']('GIT', b'git', 'simulated first cleanup failure')",
                            "    _w_res('CLEANUP_RETRY')",
                            "    return orig_cap()",
                            "g['cleanup_active_procs'] = fail_first_cap",
                            "orig_emit = g['emit']",
                            "em_hit = [False]",
                            "def cancel_on_emit(*a, **kw):",
                            "    if not em_hit[0]:",
                            "        em_hit[0] = True",
                            "        _w_res('ARMED')",
                            "        os.kill(os.getpid(), signal.SIGTERM)",
                            "    return orig_emit(*a, **kw)",
                            "g['emit'] = cancel_on_emit",
                        ])
                        p_k4d = subprocess.Popen(
                            [sys.executable, "-I", "-c", k4d_code, sys.argv[1], sys.argv[2], sys.argv[4]],
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                        )
                        try:
                            out_k4d, err_k4d = _communicate_inner(p_k4d, 3.0, "07_r91_active_procs_keep_cancel", "R91 active procs cancel retry hung")
                            _verify_runner_res(p_k4d.returncode, "07_r91_active_procs_keep_cancel", res_k4d, tok_k4d, expected_sig=signal.SIGTERM, require_enter=True, require_armed=True, allowed_tags=("CLEANUP_RETRY",), err_bytes=err_k4d, out_bytes=out_k4d)
                            k4d_raw = _read_inner_res(res_k4d)
                            k4d_lines = k4d_raw[:-1].split("\\n") if k4d_raw else []
                            assert f"{tok_k4d}:CLEANUP_RETRY" in k4d_lines, f"R91 cancel cleanup retry was skipped (SIG_DFL handoff with ACTIVE_PROCS): {k4d_lines!r}"
                            assert out_k4d == b"", f"R91 active procs cancel leaked stdout: {out_k4d!r}"
                            wait_dead(pid_k4d, "r91-active-procs-sigdfl-bypass")
                        except (AssertionError, _ProbeTimeout):
                            _stop_inner(p_k4d)
                            _drain_descendants()
                            raise
                        finally:
                            _stop_inner(p_k4d)
                            _unlink_quiet(res_k4d)
                            _unlink_quiet(pid_k4d)
                            p_k4d.stdout.close()
                            p_k4d.stderr.close()
                    finally:
                        g["check"] = orig_chk_105
                        g["open_std_fd"] = orig_std_105
                        g["signal"].setitimer = orig_setit_07
                        g["signal"].signal = orig_sig_07
                finally:
                    g["signal"].signal = orig_sig_07
                    g["signal"].pthread_sigmask = orig_psig_07
                    signal.setitimer(signal.ITIMER_REAL, 0.0, 0.0)
                    signal.signal(signal.SIGALRM, orig_alrm_07)
            finally:
                os.close(r_t)
                os.close(w_t)

        _run_forked_probe('07_blocking_pipe_sigalrm', _probe_fn_07_blocking_pipe_sigalrm)
        def _probe_fn_07b_r85_sigalrm_blocked_pending():
            # 7b) R85: Dedicated isolated probe proving blocked + pending one-shot SIGALRM is never unblocked or swallowed (nor hung) by write_bounded_fd.
            r_85, w_85 = os.pipe()
            orig_alrm_85 = signal.getsignal(signal.SIGALRM)
            try:
                import errno as _errno
                fl_85 = fcntl.fcntl(w_85, fcntl.F_GETFL)
                fcntl.fcntl(w_85, fcntl.F_SETFL, fl_85 | os.O_NONBLOCK)
                try:
                    while True:
                        os.write(w_85, b"t" * 4096)
                except BlockingIOError:
                    pass
                fcntl.fcntl(w_85, fcntl.F_SETFL, fl_85)
                signal.signal(signal.SIGALRM, signal.SIG_IGN)
                old_blk_mask = signal.pthread_sigmask(signal.SIG_BLOCK, {signal.SIGALRM})
                try:
                    os.kill(os.getpid(), signal.SIGALRM)
                    assert signal.SIGALRM in signal.sigpending(), "failed to stage pending SIGALRM"
                    err_bp = m["write_bounded_fd"](w_85, b"q", idle_timeout=0.05)
                    assert isinstance(err_bp, OSError) and err_bp.errno == _errno.ETIMEDOUT, f"blocked-pending write did not return ETIMEDOUT: {err_bp!r}"
                    assert signal.SIGALRM in signal.pthread_sigmask(signal.SIG_BLOCK, set()), "blocked SIGALRM was unblocked"
                    assert signal.SIGALRM in signal.sigpending(), "pending caller SIGALRM was swallowed"
                finally:
                    signal.pthread_sigmask(signal.SIG_SETMASK, old_blk_mask)
                    time.monotonic()
            finally:
                signal.signal(signal.SIGALRM, orig_alrm_85)
                os.close(r_85)
                os.close(w_85)

        _run_forked_probe('07b_r85_sigalrm_blocked_pending', _probe_fn_07b_r85_sigalrm_blocked_pending, limit=3.0)
        def _probe_fn_08_cli_fault_full_stderr():
            # 8) End-to-end CLI writing final PRECHECK FAULT onto a full blocking stderr pipe must still exit 2 quickly.
            r_cli, w_cli = os.pipe()
            res_cli, tok_cli = _make_inner_res(pg_dir, "08_cli")
            try:
                fl = fcntl.fcntl(w_cli, fcntl.F_GETFL)
                fcntl.fcntl(w_cli, fcntl.F_SETFL, fl | os.O_NONBLOCK)
                try:
                    while True:
                        os.write(w_cli, b"f" * 4096)
                except BlockingIOError:
                    pass
                fcntl.fcntl(w_cli, fcntl.F_SETFL, fl)
                cli_runner = (
                    f"_RP = {res_cli!r}; _TK = {tok_cli!r}\\n"
                    "def _w(tag, msg=''):\\n"
                    "    try:\\n"
                    "        with open(_RP, 'a', encoding='utf-8') as _f:\\n"
                    "            _f.write(_TK + ':' + tag + (':' + msg if msg else '') + chr(10)); _f.flush()\\n"
                    "    except BaseException:\\n"
                    "        import os as _os_res\\n"
                    "        _os_res._exit(125)\\n"
                    "try:\\n"
                    "    import runpy, sys\\n"
                    "    m = runpy.run_path(sys.argv[1])\\n"
                    "    g = m['main'].__globals__\\n"
                    "    _orig_wbf = g['write_bounded_fd']\\n"
                    "    def _track_wbf(fd, data, *a, **kw):\\n"
                    "        if fd == 2 and b'PRECHECK FAULT BAD_REV ' in data:\\n"
                    "            _w('ARMED')\\n"
                    "        return _orig_wbf(fd, data, *a, **kw)\\n"
                    "    g['write_bounded_fd'] = _track_wbf\\n"
                    "    _rc = m['main'](sys.argv[1:])\\n"
                    "    _w('MAIN_RC', str(_rc))\\n"
                    "except BaseException as _exc:\\n"
                    "    _w('FAULT', f'{type(_exc).__name__}: {_exc}')\\n"
                    "    raise SystemExit(125)\\n"
                    "raise SystemExit(_rc)\\n"
                )
                p_cli = subprocess.Popen(
                    [sys.executable, "-I", "-c", cli_runner, sys.argv[1], sys.argv[2], sys.argv[4], "refs/heads/no-such-branch", "proof/x"],
                    stdout=subprocess.PIPE, stderr=w_cli,
                )
                try:
                    cli_out, cli_err = _communicate_inner(p_cli, 3.0, "08_cli_fault_full_stderr", "08_cli_fault_full_stderr hung on full stderr pipe")
                finally:
                    _stop_inner(p_cli)
                    p_cli.stdout.close()
                _verify_runner_res(p_cli.returncode, "08_cli_fault_full_stderr", res_cli, tok_cli, expected_rc=2, require_armed=True, allow_empty_fault=True, err_bytes=cli_err, out_bytes=cli_out)
                assert cli_out == b"", f"08_cli_fault_full_stderr emitted unexpected stdout: {cli_out[:128]!r}"
                assert (fcntl.fcntl(w_cli, fcntl.F_GETFL) & os.O_NONBLOCK) == 0, "CLI modified O_NONBLOCK on stderr"
            finally:
                _unlink_quiet(res_cli)
                os.close(r_cli)
                os.close(w_cli)

        _run_forked_probe('08_cli_fault_full_stderr', _probe_fn_08_cli_fault_full_stderr)
        def _probe_fn_09a_sigterm_popen_race():
            # 9a) SIGTERM arriving between Popen() returning and ACTIVE_PROCS.add() must be deferred until registered and still kill grandchild.
            pid_win = os.path.join(pg_dir, "sigterm-win.pid")
            res_win, tok_win = _make_inner_res(pg_dir, "09a_win")
            win_child = (
                f"import os, time; f = open({pid_win!r}, 'w'); f.write(str(os.getpid())); "
                "f.flush(); f.close(); time.sleep(30)"
            )
            win_runner = (
                f"_RP = {res_win!r}; _TK = {tok_win!r}\\n"
                "def _w(tag, msg=''):\\n"
                "    try:\\n"
                "        with open(_RP, 'a', encoding='utf-8') as _f:\\n"
                "            _f.write(_TK + ':' + tag + (':' + msg if msg else '') + chr(10)); _f.flush()\\n"
                "    except BaseException:\\n"
                "        import os as _os_res\\n"
                "        _os_res._exit(125)\\n"
                "try:\\n"
                "    import os, runpy, signal, subprocess, sys, time\\n"
                "    m = runpy.run_path(sys.argv[1])\\n"
                "    g = m['main'].__globals__\\n"
                f"    g['git_argv'] = lambda *a, **kw: ([b'/bin/sh', b'-c', {sh_cmd!r}, b'git-win', "
                f"os.fsencode(sys.executable), b'-I', b'-c', {os.fsencode(win_child)!r}], True)\\n"
                "    real_fork = g['os'].fork\\n"
                "    def racing_fork():\\n"
                "        cpid = real_fork()\\n"
                "        if cpid == 0:\\n"
                "            return 0\\n"
                "        _ready = False\\n"
                "        for _ in range(100):\\n"
                f"            if os.path.exists({pid_win!r}) and open({pid_win!r}).read().strip().isdigit(): _ready = True; break\\n"
                "            time.sleep(0.02)\\n"
                "        if not _ready:\\n"
                "            _w('FAULT', 'grandchild pid file not ready')\\n"
                "            os._exit(125)\\n"
                "        _w('ARMED')\\n"
                "        os.kill(os.getpid(), signal.SIGTERM)\\n"
                "        return cpid\\n"
                "    m['_require_killpg']()\\n"
                "    g['os'].fork = racing_fork\\n"
                "    _rc = m['main'](sys.argv[1:])\\n"
                "    _w('MAIN_RC', str(_rc))\\n"
                "except BaseException as _exc:\\n"
                "    _w('FAULT', f'{type(_exc).__name__}: {_exc}')\\n"
                "    raise SystemExit(125)\\n"
                "raise SystemExit(_rc)\\n"
            )
            p_win = subprocess.Popen(
                [sys.executable, "-I", "-c", win_runner, sys.argv[1], sys.argv[2], sys.argv[4], sys.argv[4], "proof/x"],
                stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            )
            try:
                win_out, win_err = _communicate_inner(p_win, 3.0, "09a_sigterm_popen_race", "09a_sigterm_popen_race inner process hung")
                _verify_runner_res(p_win.returncode, "09a_sigterm_popen_race", res_win, tok_win, expected_sig=signal.SIGTERM, require_armed=True, err_bytes=win_err, out_bytes=win_out)
                wait_dead(pid_win, "sigterm-spawn-window")
            except (AssertionError, _ProbeTimeout):
                _stop_inner(p_win)
                _drain_descendants()
                raise
            finally:
                _stop_inner(p_win)
                _unlink_quiet(res_win)
                p_win.stdout.close()
                p_win.stderr.close()

        _run_forked_probe('09a_sigterm_popen_race', _probe_fn_09a_sigterm_popen_race)
        def _probe_fn_09b_sigterm_waitpid_lock():
            # 9b) SIGTERM arriving while holding proc._waitpid_lock must unwind cleanly without self-deadlock.
            pid_lock = os.path.join(pg_dir, "sigterm-lock.pid")
            res_lock, tok_lock = _make_inner_res(pg_dir, "09b_lock")
            lock_child = (
                f"import os, time; f = open({pid_lock!r}, 'w'); f.write(str(os.getpid())); "
                "f.flush(); f.close(); time.sleep(30)"
            )
            lock_runner = (
                f"_RP = {res_lock!r}; _TK = {tok_lock!r}\\n"
                "def _w(tag, msg=''):\\n"
                "    try:\\n"
                "        with open(_RP, 'a', encoding='utf-8') as _f:\\n"
                "            _f.write(_TK + ':' + tag + (':' + msg if msg else '') + chr(10)); _f.flush()\\n"
                "    except BaseException:\\n"
                "        import os as _os_res\\n"
                "        _os_res._exit(125)\\n"
                "try:\\n"
                "    import os, runpy, signal, subprocess, sys, threading, time\\n"
                "    m = runpy.run_path(sys.argv[1])\\n"
                "    g = m['main'].__globals__\\n"
                f"    g['git_argv'] = lambda *a, **kw: ([b'/bin/sh', b'-c', {sh_cmd!r}, b'git-lock', "
                f"os.fsencode(sys.executable), b'-I', b'-c', {os.fsencode(lock_child)!r}], True)\\n"
                "    real_comm = g['_communicate_unreaped']\\n"
                "    def locked_comm(p, data, deadline, **kw):\\n"
                "        _ready = False\\n"
                "        for _ in range(100):\\n"
                f"            if os.path.exists({pid_lock!r}) and open({pid_lock!r}).read().strip().isdigit(): _ready = True; break\\n"
                "            if p.poll() is not None: break\\n"
                "            time.sleep(0.02)\\n"
                "        if not _ready:\\n"
                "            _w('FAULT', 'grandchild pid file not ready')\\n"
                "            os._exit(125)\\n"
                "        reent_lock = threading.Lock()\\n"
                "        orig_wait = p.wait\\n"
                "        def guarded_wait(*wa, **wkw):\\n"
                "            with reent_lock:\\n"
                "                return orig_wait(*wa, **wkw)\\n"
                "        p.wait = guarded_wait\\n"
                "        with reent_lock:\\n"
                "            _w('ARMED')\\n"
                "            os.kill(os.getpid(), signal.SIGTERM)\\n"
                "            time.sleep(5)\\n"
                "        return real_comm(p, data, deadline, **kw)\\n"
                "    g['_communicate_unreaped'] = locked_comm\\n"
                "    _rc = m['main'](sys.argv[1:])\\n"
                "    _w('MAIN_RC', str(_rc))\\n"
                "except BaseException as _exc:\\n"
                "    _w('FAULT', f'{type(_exc).__name__}: {_exc}')\\n"
                "    raise SystemExit(125)\\n"
                "raise SystemExit(_rc)\\n"
            )
            p_lock = subprocess.Popen(
                [sys.executable, "-I", "-c", lock_runner, sys.argv[1], sys.argv[2], sys.argv[4], sys.argv[4], "proof/x"],
                stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            )
            try:
                lock_out, lock_err = _communicate_inner(p_lock, 3.0, "09b_sigterm_waitpid_lock", "09b_sigterm_waitpid_lock inner process hung")
                _verify_runner_res(p_lock.returncode, "09b_sigterm_waitpid_lock", res_lock, tok_lock, expected_sig=signal.SIGTERM, require_armed=True, err_bytes=lock_err, out_bytes=lock_out)
                wait_dead(pid_lock, "sigterm-waitpid-lock")
            except (AssertionError, _ProbeTimeout):
                _stop_inner(p_lock)
                _drain_descendants()
                raise
            finally:
                _stop_inner(p_lock)
                _unlink_quiet(res_lock)
                p_lock.stdout.close()
                p_lock.stderr.close()

        _run_forked_probe('09b_sigterm_waitpid_lock', _probe_fn_09b_sigterm_waitpid_lock)
        def _probe_fn_09c_sigterm_timeout_cleanup():
            # 9c) SIGTERM arriving right after TimeoutExpired before kill_process_group sends SIGKILL must not deregister proc early.
            pid_tc = os.path.join(pg_dir, "sigterm-timeout-overlap.pid")
            res_tc, tok_tc = _make_inner_res(pg_dir, "09c_tc")
            tc_child = (
                f"import os, time; f = open({pid_tc!r}, 'w'); f.write(str(os.getpid())); "
                "f.flush(); f.close(); time.sleep(30)"
            )
            tc_runner = (
                f"_RP = {res_tc!r}; _TK = {tok_tc!r}\\n"
                "def _w(tag, msg=''):\\n"
                "    try:\\n"
                "        with open(_RP, 'a', encoding='utf-8') as _f:\\n"
                "            _f.write(_TK + ':' + tag + (':' + msg if msg else '') + chr(10)); _f.flush()\\n"
                "    except BaseException:\\n"
                "        import os as _os_res\\n"
                "        _os_res._exit(125)\\n"
                "try:\\n"
                "    import os, runpy, signal, sys, time\\n"
                "    m = runpy.run_path(sys.argv[1])\\n"
                "    g = m['main'].__globals__\\n"
                "    g['GIT_TIMEOUT_SEC'] = 0.25\\n"
                f"    g['git_argv'] = lambda *a, **kw: ([b'/bin/sh', b'-c', {sh_cmd!r}, b'git-tc', "
                f"os.fsencode(sys.executable), b'-I', b'-c', {os.fsencode(tc_child)!r}], True)\\n"
                "    real_kill_pg = g['kill_process_group']\\n"
                "    hit = [False]\\n"
                "    def racing_kill_pg(proc):\\n"
                "        if not hit[0]:\\n"
                "            hit[0] = True\\n"
                "            _ready = False\\n"
                "            for _ in range(50):\\n"
                f"                if os.path.exists({pid_tc!r}) and open({pid_tc!r}).read().strip().isdigit(): _ready = True; break\\n"
                "                if proc.poll() is not None: break\\n"
                "                time.sleep(0.02)\\n"
                "            if not _ready:\\n"
                "                _w('FAULT', 'grandchild pid file not ready')\\n"
                "                os._exit(125)\\n"
                "            _w('ARMED')\\n"
                "            os.kill(os.getpid(), signal.SIGTERM)\\n"
                "        return real_kill_pg(proc)\\n"
                "    g['kill_process_group'] = racing_kill_pg\\n"
                "    _rc = m['main'](sys.argv[1:])\\n"
                "    _w('MAIN_RC', str(_rc))\\n"
                "except BaseException as _exc:\\n"
                "    _w('FAULT', f'{type(_exc).__name__}: {_exc}')\\n"
                "    raise SystemExit(125)\\n"
                "raise SystemExit(_rc)\\n"
            )
            p_tc = subprocess.Popen(
                [sys.executable, "-I", "-c", tc_runner, sys.argv[1], sys.argv[2], sys.argv[4], sys.argv[4], "proof/x"],
                stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            )
            try:
                tc_out, tc_err = _communicate_inner(p_tc, 3.0, "09c_sigterm_timeout_cleanup", "09c_sigterm_timeout_cleanup inner process hung")
                _verify_runner_res(p_tc.returncode, "09c_sigterm_timeout_cleanup", res_tc, tok_tc, expected_sig=signal.SIGTERM, require_armed=True, err_bytes=tc_err, out_bytes=tc_out)
                wait_dead(pid_tc, "sigterm-timeout-overlap")
            except (AssertionError, _ProbeTimeout):
                _stop_inner(p_tc)
                _drain_descendants()
                raise
            finally:
                _stop_inner(p_tc)
                _unlink_quiet(res_tc)
                p_tc.stdout.close()
                p_tc.stderr.close()

        _run_forked_probe('09c_sigterm_timeout_cleanup', _probe_fn_09c_sigterm_timeout_cleanup)
        def _probe_fn_09d_dstate_wait_bound():
            # 9d) R99: kill_process_group must bound proc.wait() with KILL_WAIT_TIMEOUT_SEC, report reap TimeoutExpired/OSError as Fault,
            # retain un-reaped proc in ACTIVE_PROCS for bounded retry, discard once retry confirms reap, and restore sigmask.
            orig_kill_wait = g["KILL_WAIT_TIMEOUT_SEC"]
            orig_waitid_09d = g["os"].waitid
            g["KILL_WAIT_TIMEOUT_SEC"] = 0.15
            fake_d = None
            fake_o = None
            try:
                class FakeDStateProc:
                    pid = 99999999
                    returncode = None
                    def __init__(self):
                        self.seen_timeout = None
                        self.calls = 0
                    def kill(self):
                        pass
                    def wait(self, timeout=None):
                        self.seen_timeout = timeout
                        self.calls += 1
                        if timeout is None:
                            raise AssertionError("kill_process_group called unbounded proc.wait()")
                        if self.calls == 1:
                            raise subprocess.TimeoutExpired(["fake"], timeout)
                        self.returncode = -signal.SIGKILL
                        return self.returncode
                fake_d = FakeDStateProc()
                g["os"].waitid = lambda idtype, pid, opts: None if pid in (fake_d.pid, 99999998) else orig_waitid_09d(idtype, pid, opts)
                g["ACTIVE_PROCS"].add(fake_d)
                try:
                    m["kill_process_group"](fake_d)
                except m["Fault"] as fd_err:
                    assert fd_err.args[0] == "GIT", f"unexpected wait-timeout fault: {fd_err.args}"
                else:
                    raise AssertionError("kill_process_group swallowed proc.wait TimeoutExpired (R99)")
                assert fake_d.seen_timeout == 0.15, f"unexpected kill_process_group wait timeout: {fake_d.seen_timeout}"
                assert fake_d in g["ACTIVE_PROCS"], "un-reaped fake_d was discarded from ACTIVE_PROCS before reap (R99)"
                assert signal.SIGTERM not in signal.pthread_sigmask(signal.SIG_BLOCK, set()), "SIGTERM remained blocked"
                m["cleanup_active_procs"]()
                assert fake_d.calls == 2, f"cleanup_active_procs did not retry retained fake_d: {fake_d.calls}"
                assert fake_d not in g["ACTIVE_PROCS"], "reaped fake_d remained in ACTIVE_PROCS after retry"
                class FakeWaitErrProc:
                    pid = 99999998
                    returncode = None
                    def kill(self):
                        pass
                    def wait(self, timeout=None):
                        import errno as _errno_9d
                        raise PermissionError(_errno_9d.EPERM, "Operation not permitted")
                fake_o = FakeWaitErrProc()
                g["ACTIVE_PROCS"].add(fake_o)
                try:
                    m["kill_process_group"](fake_o)
                except m["Fault"] as fo_err:
                    assert fo_err.args[0] == "GIT", f"unexpected wait-OSError fault: {fo_err.args}"
                else:
                    raise AssertionError("kill_process_group swallowed proc.wait OSError (R99)")
                assert fake_o in g["ACTIVE_PROCS"], "un-reaped fake_o was discarded from ACTIVE_PROCS on OSError (R99)"
            finally:
                g["os"].waitid = orig_waitid_09d
                if fake_d is not None:
                    g["ACTIVE_PROCS"].discard(fake_d)
                if fake_o is not None:
                    g["ACTIVE_PROCS"].discard(fake_o)
                g["KILL_WAIT_TIMEOUT_SEC"] = orig_kill_wait

        _run_forked_probe('09d_dstate_wait_bound', _probe_fn_09d_dstate_wait_bound)
        def _probe_fn_09e1_r101_spawn_startup_timeout():
            # 9e1) R101: Dedicated isolated probe proving pre-execve stall in spawn_process respects deadline timeout and reaps the stalled child.
            pid_to = os.path.join(pg_dir, "spawn-stall-to.pid")
            orig_execve = g["os"].execve
            orig_to_9e = g["GIT_TIMEOUT_SEC"]
            def stall_execve_to(path, argv, env):
                with open(pid_to, "w", encoding="ascii") as sf:
                    sf.write(str(os.getpid()))
                    sf.flush()
                time.sleep(30)
            g["GIT_TIMEOUT_SEC"] = 0.25
            g["os"].execve = stall_execve_to
            t0 = time.monotonic()
            try:
                try:
                    m["git"](None, b"--version")
                except m["Fault"] as f_to:
                    assert f_to.args[0] == "GIT", f"unexpected startup timeout fault: {f_to.args}"
                else:
                    raise AssertionError("git() did not fail on pre-execve startup stall (R101)")
                assert time.monotonic() - t0 < 2.0, "spawn_process did not enforce startup deadline (R101)"
                assert not g["ACTIVE_PROCS"], f"ACTIVE_PROCS leaked after startup timeout: {g['ACTIVE_PROCS']!r}"
                wait_dead(pid_to, "spawn-stall-timeout")
            finally:
                g["os"].execve = orig_execve
                g["GIT_TIMEOUT_SEC"] = orig_to_9e

        _run_forked_probe('09e1_r101_spawn_startup_timeout', _probe_fn_09e1_r101_spawn_startup_timeout, limit=4.0)
        def _probe_fn_09e2_r102_spawn_startup_sigterm():
            # 9e2) R102: Dedicated isolated probe proving SIGTERM during pre-execve handshake cancels promptly and reaps the stalled child.
            pid_term = os.path.join(pg_dir, "spawn-stall-term.pid")
            res_st, tok_st = _make_inner_res(pg_dir, "09e_st")
            st_runner = (
                f"_RP = {res_st!r}; _TK = {tok_st!r}\\n"
                "def _w(tag, msg=''):\\n"
                "    try:\\n"
                "        with open(_RP, 'a', encoding='utf-8') as _f:\\n"
                "            _f.write(_TK + ':' + tag + (':' + msg if msg else '') + chr(10)); _f.flush()\\n"
                "    except BaseException:\\n"
                "        import os as _os_res\\n"
                "        _os_res._exit(125)\\n"
                "try:\\n"
                "    import os, runpy, signal, sys, time\\n"
                "    m = runpy.run_path(sys.argv[1])\\n"
                "    g = m['main'].__globals__\\n"
                "    g['GIT_TIMEOUT_SEC'] = 30.0\\n"
                "    def stall_execve_term(path, argv, env):\\n"
                f"        with open({pid_term!r}, 'w', encoding='ascii') as sf:\\n"
                "            sf.write(str(os.getpid())); sf.flush()\\n"
                "        time.sleep(30)\\n"
                "    g['os'].execve = stall_execve_term\\n"
                "    _w('ARMED')\\n"
                "    _rc = m['main'](sys.argv[1:])\\n"
                "    _w('MAIN_RC', str(_rc))\\n"
                "except BaseException as _exc:\\n"
                "    _w('FAULT', f'{type(_exc).__name__}: {_exc}')\\n"
                "    raise SystemExit(125)\\n"
                "raise SystemExit(_rc)\\n"
            )
            p_st = subprocess.Popen(
                [sys.executable, "-I", "-c", st_runner, sys.argv[1], sys.argv[2], sys.argv[4], sys.argv[4], "proof/x"],
                stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            )
            try:
                ready_st = False
                for _ in range(100):
                    if os.path.exists(pid_term) and open(pid_term, encoding="ascii").read().strip().isdigit():
                        ready_st = True
                        break
                    if p_st.poll() is not None:
                        break
                    time.sleep(0.02)
                assert ready_st, "pre-execve stalled child did not reach execve hook (R102)"
                os.kill(p_st.pid, signal.SIGTERM)
                st_out, st_err = _communicate_inner(p_st, 3.0, "09e2_r102_spawn_startup_sigterm", "09e2_r102_spawn_startup_sigterm inner process hung")
                _verify_runner_res(p_st.returncode, "09e2_r102_spawn_startup_sigterm", res_st, tok_st, expected_sig=signal.SIGTERM, require_armed=True, err_bytes=st_err, out_bytes=st_out)
                wait_dead(pid_term, "spawn-stall-sigterm")
            finally:
                _stop_inner(p_st)
                _unlink_quiet(res_st)
                p_st.stdout.close()
                p_st.stderr.close()

        _run_forked_probe('09e2_r102_spawn_startup_sigterm', _probe_fn_09e2_r102_spawn_startup_sigterm, limit=5.0)
        def _probe_fn_09e_spawn_startup_bounds():
            # 9e) R103/R107/R108/R111/R117: _close_nonstd_fds must rely exclusively on kernel close_range(2) covering [3, keep_fd-1] and [keep_fd+1, UINT_MAX]
            # (never falling back to /proc/self/fd or /dev/fd, and never capping at RLIMIT_NOFILE); when close_range(2) is absent or fails (ENOSYS/EPERM/EINVAL),
            # fail closed with OSError before execve even if /proc/self/fd is complete or partial.
            res_fd, tok_fd = _make_inner_res(pg_dir, "09e_fd")
            fd_body = (
                "import ctypes, errno, os, resource, runpy, sys\\n"
                "m = runpy.run_path(sys.argv[1])\\n"
                "g = m['main'].__globals__\\n"
                "cr_calls = []\\n"
                "mock_cr_calls = []\\n"
                "orig_cr = g['os'].closerange\\n"
                "orig_ld = g['os'].listdir\\n"
                "orig_cl = g['os'].close\\n"
                "real_libc_cr = m['_get_libc_close_range']()\\n"
                "def spy_cr(lo, hi):\\n"
                "    cr_calls.append((lo, hi))\\n"
                "    return orig_cr(lo, hi)\\n"
                "r_ex, w_ex = os.pipe()\\n"
                "r_kp, w_kp = os.pipe()\\n"
                "g['os'].closerange = spy_cr\\n"
                "orig_nofile = resource.getrlimit(resource.RLIMIT_NOFILE)\\n"
                "r_ep = w_ep = r_fb = w_fb = hi_fd = r_fb2 = w_fb2 = hi_fd2 = None\\n"
                "try:\\n"
                "    # (a) Primary close_range(2) path (R107/R117): even when /proc/self/fd exposes an incomplete view containing only {0, 1, 2, keep_fd}\\n"
                "    # (passing keep_fd stat check while hiding extra FDs), _close_nonstd_fds MUST prefer kernel close_range(2) covering [3, keep_fd-1] and [keep_fd+1, UINT_MAX]\\n"
                "    # and close ALL hidden FDs (including hi_fd above a lowered RLIMIT_NOFILE) without calling os.closerange.\\n"
                "    soft0, hard0 = orig_nofile\\n"
                "    fb_fds = [r_ex, w_ex, w_kp]\\n"
                "    if soft0 == resource.RLIM_INFINITY or soft0 > r_kp + 20:\\n"
                "        hi_fd = 300 if soft0 == resource.RLIM_INFINITY else min(300, soft0 - 8)\\n"
                "        os.dup2(w_ex, hi_fd)\\n"
                "        fb_fds.append(hi_fd)\\n"
                "        low_soft = max(r_kp + 8, min(64, hi_fd - 8))\\n"
                "        if low_soft < hi_fd:\\n"
                "            resource.setrlimit(resource.RLIMIT_NOFILE, (low_soft, hard0))\\n"
                "    def partial_proc(p):\\n"
                "        if p == '/proc/self/fd':\\n"
                "            return ['0', '1', '2', str(r_kp)]\\n"
                "        return orig_ld(p)\\n"
                "    def mock_close_range(lo, hi, flags):\\n"
                "        mock_cr_calls.append((lo, hi, flags))\\n"
                "        for tfd in list(fb_fds):\\n"
                "            if lo <= tfd <= hi:\\n"
                "                try: orig_cl(tfd)\\n"
                "                except OSError: pass\\n"
                "        return 0\\n"
                "    g['os'].listdir = partial_proc\\n"
                "    g['_LIBC_CLOSE_RANGE'] = mock_close_range\\n"
                "    m['_close_nonstd_fds'](r_kp)\\n"
                "    assert not cr_calls, f'primary close_range called os.closerange (R107): {cr_calls!r}'\\n"
                "    assert mock_cr_calls and any(hi == 0xFFFFFFFF for _, hi, _ in mock_cr_calls), f'primary close_range did not cover UINT_MAX (R107/R117): {mock_cr_calls!r}'\\n"
                "    os.fstat(r_kp)\\n"
                "    for cfd in fb_fds:\\n"
                "        try:\\n"
                "            os.fstat(cfd)\\n"
                "            raise AssertionError(f'primary close_range left hidden fd {cfd} open under partial /proc/self/fd (R107/R117)')\\n"
                "        except OSError as e_fb:\\n"
                "            assert e_fb.errno == errno.EBADF\\n"
                "    resource.setrlimit(resource.RLIMIT_NOFILE, orig_nofile)\\n"
                "    # (a2) Real kernel close_range(2) integration check under partial /proc/self/fd when host libc/kernel supports it.\\n"
                "    host_cr_ok = False\\n"
                "    if real_libc_cr is not None:\\n"
                "        pr_cr, pw_cr = os.pipe()\\n"
                "        try:\\n"
                "            ctypes.set_errno(0)\\n"
                "            host_cr_ok = (real_libc_cr(pw_cr, pw_cr, 0) == 0)\\n"
                "        finally:\\n"
                "            for pfd in (pr_cr, pw_cr):\\n"
                "                try: orig_cl(pfd)\\n"
                "                except OSError: pass\\n"
                "    if host_cr_ok:\\n"
                "        r_fb2, w_fb2 = os.pipe()\\n"
                "        fb2_fds = [r_fb2, w_fb2]\\n"
                "        if soft0 == resource.RLIM_INFINITY or soft0 > r_kp + 20:\\n"
                "            hi_fd2 = 300 if soft0 == resource.RLIM_INFINITY else min(300, soft0 - 8)\\n"
                "            os.dup2(w_fb2, hi_fd2)\\n"
                "            fb2_fds.append(hi_fd2)\\n"
                "            low2 = max(r_kp + 8, min(64, hi_fd2 - 8))\\n"
                "            if low2 < hi_fd2:\\n"
                "                resource.setrlimit(resource.RLIMIT_NOFILE, (low2, hard0))\\n"
                "        g['os'].listdir = partial_proc\\n"
                "        g['_LIBC_CLOSE_RANGE'] = real_libc_cr\\n"
                "        m['_close_nonstd_fds'](r_kp)\\n"
                "        os.fstat(r_kp)\\n"
                "        for cfd in fb2_fds:\\n"
                "            try:\\n"
                "                os.fstat(cfd)\\n"
                "                raise AssertionError(f'real close_range left hidden fd {cfd} open under partial /proc/self/fd')\\n"
                "            except OSError as e_fb2:\\n"
                "                assert e_fb2.errno == errno.EBADF\\n"
                "        resource.setrlimit(resource.RLIMIT_NOFILE, orig_nofile)\\n"
                "    # (b) Fail closed whenever kernel close_range(2) is absent or fails (ENOSYS/EPERM/EINVAL), EVEN when /proc/self/fd is present (complete OR partial) or /dev/fd exists (R108/R111).\\n"
                "    # First test the exact combination: close_range unavailable/denied + partial /proc/self/fd view hiding an extra open FD.\\n"
                "    r_fb, w_fb = os.pipe()\\n"
                "    g['os'].listdir = partial_proc\\n"
                "    g['_LIBC_CLOSE_RANGE'] = None\\n"
                "    try:\\n"
                "        m['_close_nonstd_fds'](r_kp)\\n"
                "    except OSError as e_part_none:\\n"
                "        assert e_part_none.errno == errno.ENOSYS, f'unexpected errno on close_range=None + partial /proc/self/fd (R111): {e_part_none!r}'\\n"
                "    else:\\n"
                "        raise AssertionError('_close_nonstd_fds fell back to partial /proc/self/fd when close_range was None (R111)')\\n"
                "    def deny_libc_cr(lo, hi, flags):\\n"
                "        ctypes.set_errno(errno.EPERM)\\n"
                "        return -1\\n"
                "    g['_LIBC_CLOSE_RANGE'] = deny_libc_cr\\n"
                "    try:\\n"
                "        m['_close_nonstd_fds'](r_kp)\\n"
                "    except OSError as e_part_eperm:\\n"
                "        assert e_part_eperm.errno == errno.EPERM, f'unexpected errno on close_range=EPERM + partial /proc/self/fd (R111): {e_part_eperm!r}'\\n"
                "    else:\\n"
                "        raise AssertionError('_close_nonstd_fds fell back to partial /proc/self/fd when close_range returned EPERM (R111)')\\n"
                "    def enosys_libc_cr(lo, hi, flags):\\n"
                "        ctypes.set_errno(errno.ENOSYS)\\n"
                "        return -1\\n"
                "    g['_LIBC_CLOSE_RANGE'] = enosys_libc_cr\\n"
                "    try:\\n"
                "        m['_close_nonstd_fds'](r_kp)\\n"
                "    except OSError as e_part_enosys:\\n"
                "        assert e_part_enosys.errno == errno.ENOSYS, f'unexpected errno on close_range=ENOSYS + partial /proc/self/fd (R111): {e_part_enosys!r}'\\n"
                "    else:\\n"
                "        raise AssertionError('_close_nonstd_fds fell back to partial /proc/self/fd when close_range returned ENOSYS (R111)')\\n"
                "    for cfd in (r_fb, w_fb):\\n"
                "        try: orig_cl(cfd)\\n"
                "        except OSError: pass\\n"
                "    r_fb = w_fb = None\\n"
                "    # Even with full live /proc/self/fd, unavailable or failing close_range(2) MUST fail closed (never trust unprovably complete /proc/self/fd).\\n"
                "    g['os'].listdir = orig_ld\\n"
                "    for bad_cr, want_err in ((None, errno.ENOSYS), (enosys_libc_cr, errno.ENOSYS), (deny_libc_cr, errno.EPERM)):\\n"
                "        g['_LIBC_CLOSE_RANGE'] = bad_cr\\n"
                "        try:\\n"
                "            m['_close_nonstd_fds'](r_kp)\\n"
                "        except OSError as e_full:\\n"
                "            assert e_full.errno == want_err, f'unexpected errno on full /proc/self/fd with failed close_range: {e_full!r}'\\n"
                "        else:\\n"
                "            raise AssertionError('_close_nonstd_fds trusted /proc/self/fd when close_range was unavailable/denied (R108/R111)')\\n"
                "    def einval_libc_cr(lo, hi, flags):\\n"
                "        ctypes.set_errno(errno.EINVAL)\\n"
                "        return -1\\n"
                "    def hi_only_eperm_cr(lo, hi, flags):\\n"
                "        if hi == 0xFFFFFFFF:\\n"
                "            ctypes.set_errno(errno.EPERM)\\n"
                "            return -1\\n"
                "        return 0\\n"
                "    for err_cr, want_ec in ((einval_libc_cr, errno.EINVAL), (hi_only_eperm_cr, errno.EPERM)):\\n"
                "        g['_LIBC_CLOSE_RANGE'] = err_cr\\n"
                "        try:\\n"
                "            m['_close_nonstd_fds'](r_kp)\\n"
                "        except OSError as e_inv:\\n"
                "            assert e_inv.errno == want_ec, f'unexpected errno on close_range failure: {e_inv!r}'\\n"
                "        else:\\n"
                "            raise AssertionError('_close_nonstd_fds swallowed close_range failure (R108)')\\n"
                "    def only_empty_devfd(p):\\n"
                "        if p == '/dev/fd':\\n"
                "            return []\\n"
                "        raise FileNotFoundError(errno.ENOENT, 'no proc', p)\\n"
                "    g['os'].listdir = only_empty_devfd\\n"
                "    g['_LIBC_CLOSE_RANGE'] = None\\n"
                "    try:\\n"
                "        m['_close_nonstd_fds'](r_kp)\\n"
                "    except OSError as e_devfd:\\n"
                "        assert e_devfd.errno == errno.ENOSYS, f'unexpected errno on /dev/fd rejection (R111): {e_devfd!r}'\\n"
                "    else:\\n"
                "        raise AssertionError('_close_nonstd_fds trusted static /dev/fd when close_range was None (R111)')\\n"
                "    # End-to-end spawn_process must fail closed with Fault(GIT) before execve when close_range is unavailable or denied (even under partial /proc/self/fd).\\n"
                "    g['os'].listdir = partial_proc\\n"
                "    for bad_cr_sp in (None, deny_libc_cr):\\n"
                "        g['_LIBC_CLOSE_RANGE'] = bad_cr_sp\\n"
                "        try:\\n"
                "            m['spawn_process']([b'/bin/true'])\\n"
                "        except m['Fault'] as f_sp:\\n"
                "            assert f_sp.args[0] == 'GIT', f'unexpected spawn_process fail-closed fault: {f_sp.args}'\\n"
                "        else:\\n"
                "            raise AssertionError('spawn_process executed child despite unavailable/denied close_range (R108/R111)')\\n"
                "    assert not cr_calls, f'_close_nonstd_fds unexpectedly called os.closerange (R103): {cr_calls!r}'\\n"
                "    # Python 3.8 compatibility: _waitstatus_to_exitcode must decode normal exit and signaled status when os.waitstatus_to_exitcode is absent.\\n"
                "    import types as _types_38, signal as _sig_38\\n"
                "    orig_os_38 = g['os']\\n"
                "    g['os'] = _types_38.SimpleNamespace(**{k: getattr(orig_os_38, k) for k in dir(orig_os_38) if k != 'waitstatus_to_exitcode'})\\n"
                "    try:\\n"
                "        assert m['_waitstatus_to_exitcode'](0) == 0\\n"
                "        assert m['_waitstatus_to_exitcode'](7 << 8) == 7\\n"
                "        assert m['_waitstatus_to_exitcode'](_sig_38.SIGKILL) == -_sig_38.SIGKILL\\n"
                "    finally:\\n"
                "        g['os'] = orig_os_38\\n"
                "finally:\\n"
                "    resource.setrlimit(resource.RLIMIT_NOFILE, orig_nofile)\\n"
                "    g['os'].close = orig_cl\\n"
                "    g['os'].closerange = orig_cr\\n"
                "    g['os'].listdir = orig_ld\\n"
                "    g['_LIBC_CLOSE_RANGE'] = real_libc_cr\\n"
                "    for cfd in (r_ex, w_ex, r_kp, w_kp, r_ep, w_ep, r_fb, w_fb, hi_fd, r_fb2, w_fb2, hi_fd2):\\n"
                "        if cfd is not None:\\n"
                "            try: orig_cl(cfd)\\n"
                "            except OSError: pass\\n"
            )
            p_fd = subprocess.Popen(
                [sys.executable, "-I", "-c", _wrap_assert_script(fd_body, res_fd, tok_fd), sys.argv[1]],
                stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            )
            try:
                fd_out, fd_err = _communicate_inner(p_fd, 3.0, "09e_close_nonstd_fds", "09e_close_nonstd_fds hung")
                _verify_assert_res(p_fd.returncode, "09e_close_nonstd_fds", res_fd, tok_fd, fd_err, out_bytes=fd_out)
            finally:
                _stop_inner(p_fd)
                _unlink_quiet(res_fd)
                p_fd.stdout.close()
                p_fd.stderr.close()

        _run_forked_probe('09e_spawn_startup_bounds', _probe_fn_09e_spawn_startup_bounds)
        def _probe_fn_10a_nonzero_git_bg():
            # 10a) Non-zero git() exit with detached background descendant (closed stdio) must still kill the process group.
            pid_bg_git = os.path.join(pg_dir, "bg-git.pid")
            bg_grandchild = (
                f"import os, time; os.close(0); os.close(1); os.close(2); "
                f"f = open({pid_bg_git!r}, 'w'); f.write(str(os.getpid())); f.flush(); f.close(); time.sleep(30)"
            )
            bg_sh_tpl = b'"$1" -I -c "$2" </dev/null >/dev/null 2>&1 & i=0; while [ ! -s "$3" ] && [ $i -lt 100 ]; do sleep 0.02; i=$((i+1)); done; exit 2'
            g["git_argv"] = lambda *a, **kw: (
                [b"/bin/sh", b"-c", bg_sh_tpl, b"bg-git", os.fsencode(sys.executable), os.fsencode(bg_grandchild), os.fsencode(pid_bg_git)],
                True,
            )
            try:
                m["git"](None, b"--version")
            except m["Fault"] as f:
                assert f.args[0] == "GIT", f"unexpected fault for nonzero git with bg child: {f.args}"
            else:
                raise AssertionError("nonzero git exit unexpectedly succeeded")
            wait_dead(pid_bg_git, "git-nonzero-bg-descendant")

        _run_forked_probe('10a_nonzero_git_bg', _probe_fn_10a_nonzero_git_bg)
        def _probe_fn_10b_nonzero_cf_bg():
            # 10b) Non-zero CatFileStream.close(check_eof=True) exit with detached background descendant must also kill the process group.
            pid_bg_cf = os.path.join(pg_dir, "bg-cf.pid")
            bg_cf_child = (
                f"import os, time; os.close(0); os.close(1); os.close(2); "
                f"f = open({pid_bg_cf!r}, 'w'); f.write(str(os.getpid())); f.flush(); f.close(); time.sleep(30)"
            )
            bg_cf_parent = (
                "import os, subprocess, sys, time\\n"
                "line = sys.stdin.buffer.readline().strip()\\n"
                "sys.stdout.buffer.write(line + b' commit 10' + bytes([10])); sys.stdout.buffer.flush()\\n"
                f"subprocess.Popen([sys.executable, '-I', '-c', {bg_cf_child!r}], stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)\\n"
                "for _ in range(100):\\n"
                f"    if os.path.exists({pid_bg_cf!r}) and open({pid_bg_cf!r}).read().strip().isdigit(): break\\n"
                "    time.sleep(0.02)\\n"
                "sys.exit(2)"
            )
            g["git_argv"] = lambda *a, **kw: ([os.fsencode(sys.executable), b"-I", b"-c", os.fsencode(bg_cf_parent)], True)
            stream = m["CatFileStream"](gitdir, m["OBJECT_METADATA"])
            try:
                got_meta = stream.query([want])
                assert got_meta == {want: (b"commit", 10)}, f"unexpected mock meta for bg_cf: {got_meta}"
                try:
                    stream.close(check_eof=True)
                except m["Fault"] as f:
                    assert f.args[0] == "GIT", f"unexpected fault for nonzero cat-file close: {f.args}"
                else:
                    raise AssertionError("nonzero cat-file close unexpectedly succeeded")
            finally:
                stream.close(check_eof=False)
            wait_dead(pid_bg_cf, "cat-file-nonzero-bg-descendant")

        _run_forked_probe('10b_nonzero_cf_bg', _probe_fn_10b_nonzero_cf_bg)
        def _probe_fn_10c_ok128_bg():
            # 10c) Exit code in ok=(0, 128) (e.g. show-ref exit 128) with detached background descendant must still kill the process group.
            pid_bg_ok = os.path.join(pg_dir, "bg-ok128.pid")
            bg_ok_child = (
                f"import os, time; os.close(0); os.close(1); os.close(2); "
                f"f = open({pid_bg_ok!r}, 'w'); f.write(str(os.getpid())); f.flush(); f.close(); time.sleep(30)"
            )
            bg_ok_tpl = b'"$1" -I -c "$2" </dev/null >/dev/null 2>&1 & i=0; while [ ! -s "$3" ] && [ $i -lt 100 ]; do sleep 0.02; i=$((i+1)); done; exit 128'
            g["git_argv"] = lambda *a, **kw: (
                [b"/bin/sh", b"-c", bg_ok_tpl, b"bg-ok", os.fsencode(sys.executable), os.fsencode(bg_ok_child), os.fsencode(pid_bg_ok)],
                True,
            )
            rc_ok128, _ = m["git"](None, b"show-ref", ok=(0, 128))
            assert rc_ok128 == 128, f"expected rc=128, got {rc_ok128}"
            wait_dead(pid_bg_ok, "git-ok128-bg-descendant")

        _run_forked_probe('10c_ok128_bg', _probe_fn_10c_ok128_bg)
        def _probe_fn_10d_cf_stdin_blk():
            # 10d) CatFileStream.query() must time out when writing OID to a full blocked stdin pipe and kill its process group.
            pid_stdin_blk = os.path.join(pg_dir, "cf-stdin-blk.pid")
            stdin_blk_child = (
                f"import os, time; f = open({pid_stdin_blk!r}, 'w'); f.write(str(os.getpid())); "
                "f.flush(); f.close(); time.sleep(30)"
            )
            g["git_argv"] = lambda *a, **kw: (
                [b"/bin/sh", b"-c", b'"$@"; exit $?', b"cf-in-blk",
                 os.fsencode(sys.executable), b"-I", b"-c", os.fsencode(stdin_blk_child)],
                True,
            )
            stream = m["CatFileStream"](gitdir, m["OBJECT_METADATA"])
            try:
                proc_in = stream._start()
                fl_in = fcntl.fcntl(stream.in_fd, fcntl.F_GETFL)
                fcntl.fcntl(stream.in_fd, fcntl.F_SETFL, fl_in | os.O_NONBLOCK)
                try:
                    while True:
                        os.write(stream.in_fd, b"Z" * 4096)
                except BlockingIOError:
                    pass
                fcntl.fcntl(stream.in_fd, fcntl.F_SETFL, fl_in)
                ready_in = False
                for _ in range(50):
                    rc_in = proc_in.poll()
                    if rc_in is not None:
                        raise _ProbeFault(f"10d_cf_stdin_blk mock child exited before ready rc={rc_in}")
                    if os.path.exists(pid_stdin_blk) and open(pid_stdin_blk).read().strip().isdigit():
                        ready_in = True
                        break
                    time.sleep(0.02)
                if not ready_in:
                    raise _ProbeFault("10d_cf_stdin_blk mock child pid file not ready")
                t_in = time.monotonic()
                try:
                    stream.query([want])
                except m["Fault"] as f:
                    dt_in = time.monotonic() - t_in
                    assert f.args[0] == "GIT" and "\\u8d85\\u65f6" in f.args[2] and 0.08 <= dt_in < 2.0, (
                        f"unexpected stdin block fault (dt={dt_in:.3f}s): {f.args}"
                    )
                else:
                    raise AssertionError("cat-file query did not time out on blocked stdin")
            finally:
                stream.close(check_eof=False)
            wait_dead(pid_stdin_blk, "cat-file-stdin-blocked")

        _run_forked_probe('10d_cf_stdin_blk', _probe_fn_10d_cf_stdin_blk)
        def _probe_fn_11a_pipe_buf_atomic():
            # 11a) Mid-stream pipe backpressure must emit complete records only (zero truncated lines) and cap record length <= 4096.
            huge_rec = m["format_record"](b"RED", "PATH_GRAMMAR", b"formal_math/" + b"x" * 10000, "m" * 2000)
            assert len(huge_rec) <= 4096 and huge_rec.endswith(b"\\n"), f"record exceeded PIPE_BUF or missing LF: {len(huge_rec)}"
            r_bp, w_bp = os.pipe()
            try:
                page_sz = os.sysconf("SC_PAGE_SIZE")
                fl = fcntl.fcntl(w_bp, fcntl.F_GETFL)
                fcntl.fcntl(w_bp, fcntl.F_SETFL, fl | os.O_NONBLOCK)
                filler = 0
                try:
                    while True:
                        filler += os.write(w_bp, b"P" * page_sz)
                except BlockingIOError:
                    pass
                fcntl.fcntl(w_bp, fcntl.F_SETFL, fl)
                # Free more than one real OS page slot so at least one record fits cleanly across 4 KiB / 16 KiB / 64 KiB Linux pages.
                drained = os.read(r_bp, page_sz + 1024)
                remain_filler = filler - len(drained)
                emitted_ok = 0
                hit_err = None
                for i in range(max(20, (page_sz // 512) + 8)):
                    obj = b"formal_math/Chan/Thm/" + b"a" * 800 + (f"_{i:02d}.lean").encode("ascii")
                    err = m["emit"](w_bp, b"RED", "PATH_SCOPE", obj, "bad", idle_timeout=0.05)
                    if err is not None:
                        hit_err = err
                        break
                    emitted_ok += 1
                assert emitted_ok >= 1 and hit_err is not None, (emitted_ok, hit_err)
                os.close(w_bp)
                w_bp = None
                chunks = []
                while True:
                    blk = os.read(r_bp, 65536)
                    if not blk:
                        break
                    chunks.append(blk)
                payload = b"".join(chunks)[remain_filler:]
                assert payload.endswith(b"\\n"), f"truncated line without trailing LF: {payload[-40:]!r}"
                assert _InnerStdoutProtocolValid(payload, allow_green=False, allow_red=True, require_nonempty=True), f"invalid RED stdout protocol payload: {payload[:256]!r}"
                lines = payload.splitlines()
                assert len(lines) == emitted_ok, f"partial line leaked: {len(lines)} vs {emitted_ok}"
                for ln in lines:
                    assert ln.startswith(b"PRECHECK RED PATH_SCOPE ") and ln.endswith(b" bad"), f"malformed line: {ln!r}"
            finally:
                os.close(r_bp)
                if w_bp is not None:
                    os.close(w_bp)
            # R90: Positive short write on final GREEN line (e.g., regular file quota limit) must NOT loop and commit GREEN; must fail with PRECHECK FAULT OUTPUT and rc=2.
            r_swo, w_swo = os.pipe()
            r_swe, w_swe = os.pipe()
            orig_raw_sw = g["_raw_write_once"]
            orig_chk_sw = g["check"]
            orig_std_sw = g["open_std_fd"]
            sw_calls = [0]
            try:
                g["check"] = lambda *a, **kw: (want, b"proof")
                g["open_std_fd"] = lambda fd: w_swo if fd == 1 else (w_swe if fd == 2 else orig_std_sw(fd))
                def _short_write_once(fd, buf):
                    if fd == w_swo:
                        sw_calls[0] += 1
                        if sw_calls[0] == 1:
                            return orig_raw_sw(fd, buf[:10])
                    return orig_raw_sw(fd, buf)
                g["_raw_write_once"] = _short_write_once
                rc_sw = m["main"]([sys.argv[1], sys.argv[2], sys.argv[4], sys.argv[4], "proof/x"])
                os.close(w_swo); w_swo = None
                os.close(w_swe); w_swe = None
                def _drain_sw(fd):
                    buf = []
                    while True:
                        ch = os.read(fd, 65536)
                        if not ch:
                            break
                        buf.append(ch)
                    return b"".join(buf)
                out_sw = _drain_sw(r_swo)
                err_sw = _drain_sw(r_swe)
                want_green_sw = b"PRECHECK GREEN OK " + want + b" role=proof\\n"
                _sc_sw = _InnerStderrProtocolScanner()
                _sc_sw.feed(err_sw)
                _sc_sw.finish()
                assert rc_sw == 2, f"positive short write on GREEN exited {rc_sw} instead of 2 (R90): out={out_sw!r} err={err_sw!r}"
                assert sw_calls[0] == 1 and out_sw == want_green_sw[:10], f"GREEN short write continued or wrote wrong prefix (R90): calls={sw_calls[0]} out={out_sw!r} want={want_green_sw[:10]!r}"
                assert _sc_sw.summary() == (len(err_sw), 1, "OUTPUT", False) and err_sw.startswith(b"PRECHECK FAULT OUTPUT stdout ") and err_sw.endswith(b"\\n") and err_sw.count(b"\\n") == 1, f"invalid OUTPUT FAULT after GREEN short write (R90): proto={_sc_sw.summary()!r} err={err_sw!r}"
            finally:
                g["_raw_write_once"] = orig_raw_sw
                g["check"] = orig_chk_sw
                g["open_std_fd"] = orig_std_sw
                os.close(r_swo); os.close(r_swe)
                if w_swo is not None: os.close(w_swo)
                if w_swe is not None: os.close(w_swe)

        _run_forked_probe('11a_pipe_buf_atomic', _probe_fn_11a_pipe_buf_atomic)
        def _probe_fn_11c_pollout_page_slot():
            # 11c) Pipe with all page slots allocated yet 2000B free in last page (poll(POLLOUT) == []) must still write a green line immediately.
            r_lp, w_lp = os.pipe()
            try:
                page_sz = os.sysconf("SC_PAGE_SIZE")
                fl = fcntl.fcntl(w_lp, fcntl.F_GETFL)
                fcntl.fcntl(w_lp, fcntl.F_SETFL, fl | os.O_NONBLOCK)
                cap = 0
                try:
                    while True:
                        cap += os.write(w_lp, b"L" * page_sz)
                except BlockingIOError:
                    pass
                fcntl.fcntl(w_lp, fcntl.F_SETFL, fl)
                # Drain full pipe, then fill cap - 2000 bytes so every slot is allocated with 2000B free in the last page.
                got_drain = 0
                while got_drain < cap:
                    got_drain += len(os.read(r_lp, 65536))
                pre_fill = cap - 2000
                sent = 0
                while sent < pre_fill:
                    sent += os.write(w_lp, b"L" * min(page_sz, pre_fill - sent))
                err_lp = m["emit"](w_lp, b"GREEN", "OK", want, "role=proof", idle_timeout=0.1)
                assert err_lp is None, f"green line falsely timed out when last pipe page had 2000B free: {err_lp!r}"
            finally:
                os.close(r_lp)
                os.close(w_lp)

        _run_forked_probe('11c_pollout_page_slot', _probe_fn_11c_pollout_page_slot)
        def _probe_fn_11d_stderr_leading_lf():
            # 11d) Partial stderr diagnostic without trailing LF must cause subsequent PRECHECK FAULT to prepend LF so it sits on its own line.
            r_sf, w_sf = os.pipe()
            orig_err_fd2 = g["ERR_FD"]
            orig_needs_lf = g["STDERR_NEEDS_LF"]
            try:
                g["ERR_FD"] = w_sf
                g["STDERR_NEEDS_LF"] = False
                m["forward_stderr"](b"warning: partial-line-no-lf")
                assert g["STDERR_NEEDS_LF"] is True, "STDERR_NEEDS_LF not set after partial diagnostic"
                err_sf = m["emit"](w_sf, b"FAULT", "GIT", b"x", "boom", idle_timeout=0.1, leading_lf=g["STDERR_NEEDS_LF"])
                assert err_sf is None, f"fault emit failed: {err_sf!r}"
                os.close(w_sf)
                w_sf = None
                sf_data = os.read(r_sf, 65536)
                assert sf_data == b"warning: partial-line-no-lf\\nPRECHECK FAULT GIT x boom\\n", f"unexpected stderr: {sf_data!r}"
            finally:
                g["ERR_FD"] = orig_err_fd2
                g["STDERR_NEEDS_LF"] = orig_needs_lf
                os.close(r_sf)
                if w_sf is not None:
                    os.close(w_sf)

        _run_forked_probe('11d_stderr_leading_lf', _probe_fn_11d_stderr_leading_lf)
        def _probe_fn_12a_prereap_killpg():
            # 12a) R69: killpg must run strictly BEFORE leader proc is reaped (proc.returncode is None) on git() and CatFileStream.close(), and never after reaping.
            g["GIT_TIMEOUT_SEC"], g["git_argv"] = orig_timeout, orig_argv
            reaped_killpg = []
            live_killpg_count = [0]
            tracked_procs = {}
            orig_spawn_r69 = g["spawn_process"]
            orig_killpg_r69 = g["os"].killpg
            def track_spawn(*a, **kw):
                p = orig_spawn_r69(*a, **kw)
                tracked_procs[p.pid] = p
                return p
            def check_killpg(pgid, sig):
                p = tracked_procs.get(pgid)
                if p is not None:
                    if p.returncode is not None:
                        reaped_killpg.append((pgid, p.returncode))
                        return None
                    live_killpg_count[0] += 1
                return orig_killpg_r69(pgid, sig)
            g["spawn_process"] = track_spawn
            g["os"].killpg = check_killpg
            try:
                rc_ver, _ = m["git"](None, b"--version")
                assert rc_ver == 0, f"unexpected git --version rc: {rc_ver}"
                st_r69 = m["CatFileStream"](gitdir, m["OBJECT_METADATA"])
                st_r69.query([want])
                st_r69.close(check_eof=True)
                assert live_killpg_count[0] >= 2, f"expected pre-reap killpg on git() and CatFileStream, got {live_killpg_count[0]}"
                assert not reaped_killpg, f"killpg invoked AFTER leader was reaped (PID reuse race): {reaped_killpg!r}"
                # Calling kill_process_group again on an already-reaped proc must NOT call os.killpg.
                for p in list(tracked_procs.values()):
                    assert p.returncode is not None
                    m["kill_process_group"](p)
                assert not reaped_killpg, f"kill_process_group invoked killpg on already-reaped proc: {reaped_killpg!r}"
            finally:
                g["spawn_process"] = orig_spawn_r69
                g["os"].killpg = orig_killpg_r69

        _run_forked_probe('12a_prereap_killpg', _probe_fn_12a_prereap_killpg)
        def _probe_fn_12b_repeat_itimer():
            # 12b) R69: Repeating ITIMER_REAL must interrupt blocking os.write even if the first SIGALRM fires before write(2) enters the kernel.
            res_rep, tok_rep = _make_inner_res(pg_dir, "12b_rep")
            rep_body = (
                "import errno, fcntl, os, runpy, sys, time\\n"
                "m = runpy.run_path(sys.argv[1])\\n"
                "g = m['main'].__globals__\\n"
                "r_fd, w_fd = os.pipe()\\n"
                "try:\\n"
                "    fl = fcntl.fcntl(w_fd, fcntl.F_GETFL)\\n"
                "    fcntl.fcntl(w_fd, fcntl.F_SETFL, fl | os.O_NONBLOCK)\\n"
                "    try:\\n"
                "        while True: os.write(w_fd, b'R' * 4096)\\n"
                "    except BlockingIOError: pass\\n"
                "    fcntl.fcntl(w_fd, fcntl.F_SETFL, fl)\\n"
                "    real_write = g['_raw_write_once']\\n"
                "    def pre_delivered_write(fd, buf):\\n"
                "        if fd == w_fd:\\n"
                "            time.sleep(0.15)\\n"
                "        return real_write(fd, buf)\\n"
                "    g['_raw_write_once'] = pre_delivered_write\\n"
                "    t0 = time.monotonic()\\n"
                "    err = m['write_bounded_fd'](w_fd, b'PRECHECK GREEN OK x' + bytes([10]), idle_timeout=0.05)\\n"
                "    dt = time.monotonic() - t0\\n"
                "    assert err is not None and err.errno == errno.ETIMEDOUT, f'expected ETIMEDOUT, got {err!r}'\\n"
                "    assert dt < 1.0, f'repeat ITIMER_REAL too slow: {dt:.3f}s'\\n"
                "finally:\\n"
                "    os.close(r_fd); os.close(w_fd)\\n"
            )
            p_rep = subprocess.Popen(
                [sys.executable, "-I", "-c", _wrap_assert_script(rep_body, res_rep, tok_rep), sys.argv[1]],
                stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            )
            try:
                rep_out, rep_err = _communicate_inner(
                    p_rep, 2.0, "12b_repeat_itimer",
                    "blocking os.write hung when first SIGALRM fired before write(2) (one-shot timer bug)",
                )
                _verify_assert_res(p_rep.returncode, "12b_repeat_itimer", res_rep, tok_rep, rep_err, out_bytes=rep_out)
            finally:
                _unlink_quiet(res_rep)
                p_rep.stdout.close()
                p_rep.stderr.close()

        _run_forked_probe('12b_repeat_itimer', _probe_fn_12b_repeat_itimer)
        def _probe_fn_12c_nonblock_eagain():
            # 12c) R69: Inherited O_NONBLOCK stdout/stderr must retry EAGAIN up to idle_timeout without mutating FD flags, and time out cleanly if permanently full.
            import threading
            r_nb, w_nb = os.pipe()
            try:
                fl_nb = fcntl.fcntl(w_nb, fcntl.F_GETFL)
                fcntl.fcntl(w_nb, fcntl.F_SETFL, fl_nb | os.O_NONBLOCK)
                filled_nb = 0
                try:
                    while True:
                        filled_nb += os.write(w_nb, b"N" * 4096)
                except BlockingIOError:
                    pass
                drained_nb = []
                nb_drain_bytes = max(8192, os.sysconf("SC_PAGE_SIZE") + 1024)
                def delayed_drain():
                    time.sleep(0.08)
                    drained_nb.append(os.read(r_nb, nb_drain_bytes))
                t_nb = threading.Thread(target=delayed_drain)
                t_nb.start()
                err_nb = m["emit"](w_nb, b"GREEN", "OK", want, "role=proof", idle_timeout=0.5)
                t_nb.join(timeout=2.0)
                assert err_nb is None, f"inherited O_NONBLOCK write failed on transient EAGAIN: {err_nb!r}"
                assert (fcntl.fcntl(w_nb, fcntl.F_GETFL) & os.O_NONBLOCK) != 0, "O_NONBLOCK flag was cleared on shared fd"
                # Refill permanently down to 0 free bytes (portable across 4 KiB / 16 KiB / 64 KiB Linux pages) and verify EAGAIN retries stop at idle_timeout.
                for blk_nb in (b"N" * 4096, b"N" * 256, b"N"):
                    try:
                        while True:
                            os.write(w_nb, blk_nb)
                    except BlockingIOError:
                        pass
                t0_nb = time.monotonic()
                err_nb2 = m["emit"](w_nb, b"GREEN", "OK", want, "role=proof", idle_timeout=0.08)
                dt_nb = time.monotonic() - t0_nb
                assert err_nb2 is not None and err_nb2.errno == _errno.ETIMEDOUT, f"expected ETIMEDOUT on full O_NONBLOCK fd: {err_nb2!r}"
                assert dt_nb < 0.6, f"O_NONBLOCK EAGAIN retry exceeded idle_timeout: {dt_nb:.3f}s"
                assert (fcntl.fcntl(w_nb, fcntl.F_GETFL) & os.O_NONBLOCK) != 0, "O_NONBLOCK flag mutated on timeout"
            finally:
                os.close(r_nb)
                os.close(w_nb)

        _run_forked_probe('12c_nonblock_eagain', _probe_fn_12c_nonblock_eagain)
        def _probe_fn_12d_cf_close_flood():
            # 12d) R69: CatFileStream.close(check_eof=True) must stop immediately on first trailing stdout byte without unbounded buffering.
            flood_code = (
                "import sys\\n"
                "line = sys.stdin.buffer.readline()\\n"
                "oid = line.strip() if line else b''\\n"
                "sys.stdout.buffer.write(oid + b' commit 100' + bytes([10]))\\n"
                "sys.stdout.buffer.flush()\\n"
                "sys.stdin.buffer.read()\\n"
                "chunk = b'X' * 65536\\n"
                "try:\\n"
                "    for _ in range(512):\\n"
                "        sys.stdout.buffer.write(chunk)\\n"
                "        sys.stdout.buffer.flush()\\n"
                "except BrokenPipeError:\\n"
                "    pass\\n"
            )
            old_read_flood = g["os"].read
            close_out_reads = [0]
            close_out_bytes = [0]
            try:
                g["git_argv"] = lambda *a, **kw: ([os.fsencode(sys.executable), b"-I", b"-c", os.fsencode(flood_code)], False)
                st_fl = m["CatFileStream"](gitdir, m["OBJECT_METADATA"])
                st_fl.query([want])
                out_fd_fl = st_fl.out_fd
                def count_out_read(fd, n):
                    data = old_read_flood(fd, n)
                    if fd == out_fd_fl:
                        close_out_reads[0] += 1
                        close_out_bytes[0] += len(data)
                    return data
                g["os"].read = count_out_read
                got_fl_fault = None
                t0_fl = time.monotonic()
                try:
                    st_fl.close(check_eof=True)
                except m["Fault"] as exc:
                    got_fl_fault = exc
                dt_fl = time.monotonic() - t0_fl
                assert got_fl_fault is not None and got_fl_fault.args[0] == "GIT", f"expected GIT fault on flooding cat-file, got {got_fl_fault!r}"
                assert dt_fl < 1.5, f"flooding cat-file close took too long: {dt_fl:.3f}s"
                assert len(st_fl.buf) == 0, f"stream.buf retained trailing bytes: {len(st_fl.buf)}"
                assert close_out_reads[0] <= 1 and close_out_bytes[0] <= 64, (
                    f"unbounded stdout buffering in close(): reads={close_out_reads[0]}, bytes={close_out_bytes[0]}"
                )
            finally:
                g["os"].read = old_read_flood
                g["git_argv"] = orig_argv

        _run_forked_probe('12d_cf_close_flood', _probe_fn_12d_cf_close_flood)
        def _probe_fn_13a_sigchld_echild():
            # 13a) R70/R71/R79/R80/R81/R82/R83: Inherited SIGCHLD=SIG_IGN, ECHILD, waitid EPERM, pthread_sigmask EPERM, and killpg EPERM must all fail closed without unverified signaling or leaked ACTIVE_PROCS.
            res_chld, tok_chld = _make_inner_res(pg_dir, "13a_chld")
            sigchld_body = (
                "import errno, os, runpy, signal, sys, time\\n"
                "m = runpy.run_path(sys.argv[1])\\n"
                "g = m['main'].__globals__\\n"
                "gitdir = m['resolve_git_dir'](os.fsencode(sys.argv[2]))\\n"
                "want = os.fsencode(sys.argv[3])\\n"
                "signal.signal(signal.SIGCHLD, signal.SIG_IGN)\\n"
                "orig_argv = g['git_argv']\\n"
                "g['git_argv'] = lambda *a, **kw: ([os.fsencode(sys.executable), b'-I', b'-c', b'import sys; print(1); sys.exit(7)'], False)\\n"
                "try:\\n"
                "    m['git'](None, b'--version')\\n"
                "except m['Fault'] as f:\\n"
                "    assert f.args[0] == 'GIT', f'unexpected fault: {f.args}'\\n"
                "else:\\n"
                "    raise AssertionError('non-zero git exit treated as 0 under inherited SIGCHLD=SIG_IGN')\\n"
                "g['git_argv'] = orig_argv\\n"
                "orig_waitid = g['os'].waitid\\n"
                "orig_killpg = g['os'].killpg\\n"
                "orig_spawn = g['spawn_process']\\n"
                "orig_fork = g['os'].fork\\n"
                "orig_sigmask = g['signal'].pthread_sigmask\\n"
                "killpg_calls = []\\n"
                "spawned = []\\n"
                "fork_calls = [0]\\n"
                "def fake_echild(*a, **kw):\\n"
                "    raise ChildProcessError(10, 'No child processes')\\n"
                "def spy_killpg(pgid, sig):\\n"
                "    killpg_calls.append((pgid, sig))\\n"
                "    return None\\n"
                "def count_fork():\\n"
                "    fork_calls[0] += 1\\n"
                "    return orig_fork()\\n"
                "def track_spawn(*a, **kw):\\n"
                "    p = orig_spawn(*a, **kw)\\n"
                "    spawned.append(p)\\n"
                "    return p\\n"
                "g['os'].waitid = fake_echild\\n"
                "g['os'].killpg = spy_killpg\\n"
                "g['os'].fork = count_fork\\n"
                "g['spawn_process'] = track_spawn\\n"
                "try:\\n"
                "    try:\\n"
                "        m['git'](None, b'--version')\\n"
                "    except m['Fault'] as f2:\\n"
                "        assert f2.args[0] == 'GIT', f'unexpected git() ECHILD fault: {f2.args}'\\n"
                "    else:\\n"
                "        raise AssertionError('ECHILD in git() silently returned 0')\\n"
                "    assert not killpg_calls, f'git() invoked killpg after ECHILD ownership loss: {killpg_calls!r}'\\n"
                "    st_ec = m['CatFileStream'](gitdir, m['OBJECT_METADATA'])\\n"
                "    st_ec.query([want])\\n"
                "    try:\\n"
                "        st_ec.close(check_eof=True)\\n"
                "    except m['Fault'] as f3:\\n"
                "        assert f3.args[0] == 'GIT', f'unexpected CatFileStream.close() ECHILD fault: {f3.args}'\\n"
                "    else:\\n"
                "        raise AssertionError('ECHILD in CatFileStream.close() silently returned 0')\\n"
                "    assert not killpg_calls, f'CatFileStream.close() invoked killpg after ECHILD ownership loss: {killpg_calls!r}'\\n"
                "    rem_procs = list(g['ACTIVE_PROCS'])\\n"
                "    assert not rem_procs, f'ACTIVE_PROCS leaked after ECHILD: {rem_procs!r}'\\n"
                "    class FakeLostProc:\\n"
                "        pid = 88888888\\n"
                "        returncode = None\\n"
                "        def kill(self): killpg_calls.append(('kill', self.pid))\\n"
                "        def wait(self, timeout=None): return 0\\n"
                "    lost_p = FakeLostProc()\\n"
                "    g['ACTIVE_PROCS'].add(lost_p)\\n"
                "    m['kill_process_group'](lost_p)\\n"
                "    assert not killpg_calls, f'kill_process_group signaled unowned PID after waitid ECHILD: {killpg_calls!r}'\\n"
                "    assert lost_p not in g['ACTIVE_PROCS'], 'lost_p remained in ACTIVE_PROCS'\\n"
                "    g['os'].waitid = lambda *a, **kw: None\\n"
                "    m['kill_process_group'](lost_p)\\n"
                "    assert not killpg_calls, f'kill_process_group signaled already-discarded proc (R71): {killpg_calls!r}'\\n"
                "    def deny_waitid(*a, **kw): raise PermissionError(errno.EPERM, 'Operation not permitted')\\n"
                "    g['os'].waitid = deny_waitid\\n"
                "    before_pop = fork_calls[0]\\n"
                "    try:\\n"
                "        m['git'](None, b'--version')\\n"
                "    except m['Fault'] as f4:\\n"
                "        assert f4.args[0] == 'GIT' and f4.args[1] == b'waitid', f'unexpected waitid EPERM fault: {f4.args}'\\n"
                "    else:\\n"
                "        raise AssertionError('git() spawned subprocess despite waitid EPERM')\\n"
                "    assert fork_calls[0] == before_pop, 'fork was called despite waitid EPERM'\\n"
                "    unverified_p = FakeLostProc()\\n"
                "    unverified_p.pid = 88888889\\n"
                "    g['ACTIVE_PROCS'].add(unverified_p)\\n"
                "    try:\\n"
                "        m['kill_process_group'](unverified_p)\\n"
                "    except m['Fault'] as f4b:\\n"
                "        assert f4b.args[0] == 'GIT' and f4b.args[1] == b'waitid', f'unexpected kill_process_group waitid EPERM fault: {f4b.args}'\\n"
                "    else:\\n"
                "        raise AssertionError('kill_process_group did not report cleanup Fault on waitid EPERM')\\n"
                "    assert not killpg_calls, f'kill_process_group signaled unverified PID on waitid EPERM: {killpg_calls!r}'\\n"
                "    assert unverified_p in g['ACTIVE_PROCS'], 'unverified_p was discarded despite waitid EPERM'\\n"
                "    second_p = FakeLostProc()\\n"
                "    second_p.pid = 88888890\\n"
                "    g['ACTIVE_PROCS'].add(second_p)\\n"
                "    try:\\n"
                "        m['cleanup_active_procs']()\\n"
                "    except m['Fault'] as f4c:\\n"
                "        assert f4c.args[0] == 'GIT' and f4c.args[1] == b'waitid', f'unexpected cleanup_active_procs fault: {f4c.args}'\\n"
                "    else:\\n"
                "        raise AssertionError('cleanup_active_procs swallowed waitid EPERM cleanup Fault')\\n"
                "    assert not killpg_calls, f'cleanup_active_procs signaled unverified PIDs on waitid EPERM: {killpg_calls!r}'\\n"
                "    assert unverified_p in g['ACTIVE_PROCS'] and second_p in g['ACTIVE_PROCS'], 'cleanup_active_procs discarded unverified procs on waitid EPERM'\\n"
                "    g['ACTIVE_PROCS'].discard(unverified_p)\\n"
                "    g['ACTIVE_PROCS'].discard(second_p)\\n"
                "    g['os'].waitid = orig_waitid\\n"
                "    def deny_sigmask(*a, **kw): raise PermissionError(errno.EPERM, 'Operation not permitted')\\n"
                "    g['signal'].pthread_sigmask = deny_sigmask\\n"
                "    before_pop2 = fork_calls[0]\\n"
                "    try:\\n"
                "        m['git'](None, b'--version')\\n"
                "    except m['Fault'] as f4d:\\n"
                "        assert f4d.args[0] == 'GIT' and f4d.args[1] == b'sigmask', f'unexpected sigmask EPERM fault: {f4d.args}'\\n"
                "    else:\\n"
                "        raise AssertionError('git() spawned subprocess despite pthread_sigmask EPERM')\\n"
                "    assert fork_calls[0] == before_pop2, 'fork was called despite pthread_sigmask EPERM'\\n"
                "    g['signal'].pthread_sigmask = orig_sigmask\\n"
                "    def custom_chld_hdl(signum, frame): pass\\n"
                "    signal.signal(signal.SIGCHLD, custom_chld_hdl)\\n"
                "    before_pop_chld = fork_calls[0]\\n"
                "    try:\\n"
                "        m['git'](None, b'--version')\\n"
                "    except m['Fault'] as f_chld:\\n"
                "        assert f_chld.args[0] == 'GIT' and f_chld.args[1] == b'sigchld', f'unexpected custom SIGCHLD fault: {f_chld.args}'\\n"
                "    else:\\n"
                "        raise AssertionError('git() spawned subprocess despite custom SIGCHLD handler')\\n"
                "    assert fork_calls[0] == before_pop_chld, 'fork was called despite custom SIGCHLD handler'\\n"
                "    assert signal.getsignal(signal.SIGCHLD) is custom_chld_hdl, 'custom SIGCHLD handler was overwritten'\\n"
                "    orig_getsig = g['signal'].getsignal\\n"
                "    g['signal'].getsignal = lambda sig: None if sig == signal.SIGCHLD else orig_getsig(sig)\\n"
                "    try:\\n"
                "        before_pop_cchld = fork_calls[0]\\n"
                "        try:\\n"
                "            m['git'](None, b'--version')\\n"
                "        except m['Fault'] as f_cchld:\\n"
                "            assert f_cchld.args[0] == 'GIT' and f_cchld.args[1] == b'sigchld', f'unexpected C-level SIGCHLD fault: {f_cchld.args}'\\n"
                "        else:\\n"
                "            raise AssertionError('git() spawned subprocess despite unknown C-level SIGCHLD handler')\\n"
                "        assert fork_calls[0] == before_pop_cchld, 'fork was called despite unknown C-level SIGCHLD handler'\\n"
                "    finally:\\n"
                "        g['signal'].getsignal = orig_getsig\\n"
                "        signal.signal(signal.SIGCHLD, signal.SIG_DFL)\\n"
                "    saved_mask_89 = orig_sigmask(signal.SIG_BLOCK, set())\\n"
                "    def deny_setmask(how, sigs):\\n"
                "        if how == signal.SIG_SETMASK:\\n"
                "            raise PermissionError(errno.EPERM, 'Operation not permitted')\\n"
                "        return orig_sigmask(how, sigs)\\n"
                "    g['signal'].pthread_sigmask = deny_setmask\\n"
                "    orig_open_std_89 = g['open_std_fd']\\n"
                "    r_sm_o, w_sm_o = os.pipe()\\n"
                "    r_sm_e, w_sm_e = os.pipe()\\n"
                "    try:\\n"
                "        g['open_std_fd'] = lambda fd: w_sm_o if fd == 1 else (w_sm_e if fd == 2 else orig_open_std_89(fd))\\n"
                "        try:\\n"
                "            rc_sm_usage = m['main']([sys.argv[1]])\\n"
                "        except PermissionError as e_sm:\\n"
                "            raise AssertionError(f'SIG_SETMASK EPERM escaped main() on USAGE path: {e_sm}')\\n"
                "        assert rc_sm_usage == 2, f'expected rc=2 on SIG_SETMASK EPERM USAGE path, got {rc_sm_usage}'\\n"
                "        orig_check_89 = g['check']\\n"
                "        g['check'] = lambda *a, **kw: (want, b'proof')\\n"
                "        try:\\n"
                "            try:\\n"
                "                rc_sm_green = m['main']([sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[3], 'proof/x'])\\n"
                "            except PermissionError as e_sm2:\\n"
                "                raise AssertionError(f'SIG_SETMASK EPERM escaped main() on GREEN path: {e_sm2}')\\n"
                "            assert rc_sm_green == 2, f'expected rc=2 on SIG_SETMASK EPERM GREEN path, got {rc_sm_green}'\\n"
                "        finally:\\n"
                "            g['check'] = orig_check_89\\n"
                "        os.close(w_sm_o); w_sm_o = None\\n"
                "        os.close(w_sm_e); w_sm_e = None\\n"
                "        out_sm = os.read(r_sm_o, 8192)\\n"
                "        err_sm = os.read(r_sm_e, 8192)\\n"
                "        assert out_sm == b'', f'GREEN line leaked on SIG_SETMASK EPERM: {out_sm!r}'\\n"
                "        assert b'PRECHECK FAULT USAGE ' in err_sm and b'PRECHECK FAULT GIT sigmask ' in err_sm, f'missing expected FAULT lines on SIG_SETMASK EPERM: {err_sm!r}'\\n"
                "        # R92: Fail ONLY the final SIG_UNBLOCK in main() cleanup (after cleanup_active_procs succeeds): stdout MUST have ZERO GREEN line and rc MUST be 2 with GIT sigmask FAULT.\\n"
                "        orig_sigmask(signal.SIG_SETMASK, saved_mask_89)\\n"
                "        unblock_hits = [0]\\n"
                "        def deny_last_unblock(how, sigs):\\n"
                "            if how == signal.SIG_UNBLOCK:\\n"
                "                unblock_hits[0] += 1\\n"
                "                if unblock_hits[0] == 2:\\n"
                "                    raise PermissionError(errno.EPERM, 'Operation not permitted')\\n"
                "            return orig_sigmask(how, sigs)\\n"
                "        g['signal'].pthread_sigmask = deny_last_unblock\\n"
                "        r_sm2_o, w_sm2_o = os.pipe()\\n"
                "        r_sm2_e, w_sm2_e = os.pipe()\\n"
                "        orig_check_92 = g['check']\\n"
                "        try:\\n"
                "            g['open_std_fd'] = lambda fd: w_sm2_o if fd == 1 else (w_sm2_e if fd == 2 else orig_open_std_89(fd))\\n"
                "            g['check'] = lambda *a, **kw: (want, b'proof')\\n"
                "            rc_sm_last = m['main']([sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[3], 'proof/x'])\\n"
                "            os.close(w_sm2_o); w_sm2_o = None\\n"
                "            os.close(w_sm2_e); w_sm2_e = None\\n"
                "            out_sm2 = os.read(r_sm2_o, 8192)\\n"
                "            err_sm2 = os.read(r_sm2_e, 8192)\\n"
                "            assert unblock_hits[0] == 2, f'expected 2 SIG_UNBLOCK calls (startup + final cleanup), got {unblock_hits[0]}'\\n"
                "            assert rc_sm_last == 2, f'expected rc=2 when final SIG_UNBLOCK fails, got {rc_sm_last}'\\n"
                "            assert out_sm2 == b'', f'GREEN line written before final SIG_UNBLOCK failure (R92): {out_sm2!r}'\\n"
                "            assert b'PRECHECK FAULT GIT sigmask ' in err_sm2, f'missing GIT sigmask FAULT on final unblock failure: {err_sm2!r}'\\n"
                "        finally:\\n"
                "            g['check'] = orig_check_92\\n"
                "            os.close(r_sm2_o); os.close(r_sm2_e)\\n"
                "            if w_sm2_o is not None: os.close(w_sm2_o)\\n"
                "            if w_sm2_e is not None: os.close(w_sm2_e)\\n"
                "    finally:\\n"
                "        g['open_std_fd'] = orig_open_std_89\\n"
                "        g['signal'].pthread_sigmask = orig_sigmask\\n"
                "        orig_sigmask(signal.SIG_SETMASK, saved_mask_89)\\n"
                "        os.close(r_sm_o); os.close(r_sm_e)\\n"
                "        if w_sm_o is not None: os.close(w_sm_o)\\n"
                "        if w_sm_e is not None: os.close(w_sm_e)\\n"
                "    # R104: Transient killpg EPERM in wait_and_cleanup_group must NOT reap leader or discard ACTIVE_PROCS early so git() exception cleanup can safely retry and kill surviving background grandchild.\\n"
                "    import shutil as _sh_13a, tempfile as _tf_13a\\n"
                "    bg_kpg_dir = _tf_13a.mkdtemp(prefix='precheck-kpg-bg-')\\n"
                "    bg_kpg_pid = os.path.join(bg_kpg_dir, 'bg.pid')\\n"
                "    bg_py = f'import os, time; f=open({bg_kpg_pid!r}, chr(119)); f.write(str(os.getpid())); f.flush(); f.close(); time.sleep(30)'\\n"
                "    bg_sh = b'\\"$1\\" -I -c \\"$2\\" </dev/null >/dev/null 2>&1 & i=0; while [ ! -s \\"$3\\" ] && [ $i -lt 100 ]; do sleep 0.02; i=$((i+1)); done; exit 0'\\n"
                "    g['git_argv'] = lambda *a, **kw: ([b'/bin/sh', b'-c', bg_sh, b'bg-kpg', os.fsencode(sys.executable), os.fsencode(bg_py), os.fsencode(bg_kpg_pid)], True)\\n"
                "    kpg_tries = [0]\\n"
                "    def transient_killpg(pgid, sig):\\n"
                "        kpg_tries[0] += 1\\n"
                "        if kpg_tries[0] == 1:\\n"
                "            raise PermissionError(errno.EPERM, 'Operation not permitted')\\n"
                "        return orig_killpg(pgid, sig)\\n"
                "    g['os'].killpg = transient_killpg\\n"
                "    try:\\n"
                "        try:\\n"
                "            m['git'](None, b'--version')\\n"
                "        except m['Fault'] as f_tr:\\n"
                "            assert f_tr.args[0] == 'GIT', f'unexpected transient killpg fault: {f_tr.args}'\\n"
                "        else:\\n"
                "            raise AssertionError('git() returned rc=0 despite transient killpg EPERM')\\n"
                "        assert kpg_tries[0] >= 2, f'killpg was not retried after transient EPERM (R104): tries={kpg_tries[0]}'\\n"
                "        rem_tr = list(g['ACTIVE_PROCS'])\\n"
                "        assert not rem_tr, f'ACTIVE_PROCS not cleared after retry succeeded: {rem_tr!r}'\\n"
                "        bg_p = int(open(bg_kpg_pid, encoding='ascii').read().strip())\\n"
                "        bg_dead = False\\n"
                "        for _ in range(100):\\n"
                "            try:\\n"
                "                os.kill(bg_p, 0)\\n"
                "            except ProcessLookupError:\\n"
                "                bg_dead = True; break\\n"
                "            try:\\n"
                "                st_txt = open(f'/proc/{bg_p}/status', 'r', encoding='ascii', errors='ignore').read()\\n"
                "            except FileNotFoundError:\\n"
                "                bg_dead = True; break\\n"
                "            if any(ln.startswith('State:') and ln.split(':', 1)[1].lstrip().startswith(('Z', 'X')) for ln in st_txt.splitlines()):\\n"
                "                bg_dead = True; break\\n"
                "            time.sleep(0.02)\\n"
                "        assert bg_dead, f'background grandchild {bg_p} survived transient killpg EPERM (R104)'\\n"
                "    finally:\\n"
                "        g['git_argv'] = orig_argv\\n"
                "        _sh_13a.rmtree(bg_kpg_dir, ignore_errors=True)\\n"
                "    def deny_killpg(pgid, sig): raise PermissionError(errno.EPERM, 'Operation not permitted')\\n"
                "    g['os'].killpg = deny_killpg\\n"
                "    try:\\n"
                "        m['git'](None, b'--version')\\n"
                "    except m['Fault'] as f5:\\n"
                "        assert f5.args[0] == 'GIT', f'unexpected killpg EPERM fault in git(): {f5.args}'\\n"
                "    else:\\n"
                "        raise AssertionError('git() returned rc=0 despite killpg EPERM in wait_and_cleanup_group')\\n"
                "    rem_ep = list(g['ACTIVE_PROCS'])\\n"
                "    assert len(rem_ep) == 1 and rem_ep[0].returncode is None, f'persistent killpg EPERM must keep leader pinned unreaped in ACTIVE_PROCS (R104): {rem_ep!r}'\\n"
                "    st_ep = m['CatFileStream'](gitdir, m['OBJECT_METADATA'])\\n"
                "    st_ep.query([want])\\n"
                "    try:\\n"
                "        st_ep.close(check_eof=True)\\n"
                "    except m['Fault'] as f6:\\n"
                "        assert f6.args[0] == 'GIT', f'unexpected killpg EPERM fault in CatFileStream.close(): {f6.args}'\\n"
                "    else:\\n"
                "        raise AssertionError('CatFileStream.close() succeeded despite killpg EPERM')\\n"
                "    rem_ep2 = list(g['ACTIVE_PROCS'])\\n"
                "    assert len(rem_ep2) == 2 and all(p.returncode is None for p in rem_ep2), f'CatFileStream persistent killpg EPERM must keep leaders pinned unreaped (R104): {rem_ep2!r}'\\n"
                "    g['os'].killpg = orig_killpg\\n"
                "    m['cleanup_active_procs']()\\n"
                "    rem_ep3 = list(g['ACTIVE_PROCS'])\\n"
                "    assert not rem_ep3, f'ACTIVE_PROCS still non-empty after killpg recovered: {rem_ep3!r}'\\n"
                "    assert all(p.returncode is not None for p in rem_ep2), f'retained leaders were not reaped on retry: {rem_ep2!r}'\\n"
                "finally:\\n"
                "    g['os'].waitid = orig_waitid\\n"
                "    g['os'].killpg = orig_killpg\\n"
                "    g['spawn_process'] = orig_spawn\\n"
                "    g['os'].fork = orig_fork\\n"
                "    g['signal'].pthread_sigmask = orig_sigmask\\n"
                "    signal.signal(signal.SIGCHLD, signal.SIG_DFL)\\n"
                "    for p in spawned:\\n"
                "        try: p.wait(timeout=1.0)\\n"
                "        except Exception: pass\\n"
            )
            p_chld = subprocess.Popen(
                [sys.executable, "-I", "-c", _wrap_assert_script(sigchld_body, res_chld, tok_chld), sys.argv[1], sys.argv[2], sys.argv[4]],
                stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            )
            try:
                chld_out, chld_err = _communicate_inner(p_chld, 5.0, "13a_sigchld_echild", "13a_sigchld_echild timed out")
                _verify_assert_res(p_chld.returncode, "13a_sigchld_echild", res_chld, tok_chld, chld_err, out_bytes=chld_out)
            except (AssertionError, _ProbeTimeout):
                if p_chld.poll() is None:
                    p_chld.kill()
                    p_chld.wait()
                _drain_descendants()
                raise
            finally:
                if p_chld.poll() is None:
                    p_chld.kill()
                    p_chld.wait()
                _unlink_quiet(res_chld)
                p_chld.stdout.close()
                p_chld.stderr.close()
            # R92: Pre-flight _require_killpg() must reject killpg EPERM (both sig=0 and SIGKILL-only) and silent no-op killpg BEFORE launching any Git workload,
            # and unavailable/refused prctl(PR_SET_PDEATHSIG) must fail closed before execve; zero probe children may survive.
            res_kpg, tok_kpg = _make_inner_res(pg_dir, "13a_kpg_r92")
            kpg_body = (
                "import ctypes, errno, os, runpy, shutil, signal, sys, tempfile\\n"
                "m = runpy.run_path(sys.argv[1])\\n"
                "g = m['main'].__globals__\\n"
                "orig_killpg = g['os'].killpg\\n"
                "orig_execve = g['os'].execve\\n"
                "orig_kw = g['KILL_WAIT_TIMEOUT_SEC']\\n"
                "orig_prctl = m['_get_libc_prctl']()\\n"
                "exec_dir = tempfile.mkdtemp(prefix='precheck-kpg-r92-')\\n"
                "exec_mark = os.path.join(exec_dir, 'exec.mark')\\n"
                "def count_execve(p, a, e):\\n"
                "    fd_m = os.open(exec_mark, os.O_WRONLY | os.O_CREAT | os.O_APPEND | os.O_NOFOLLOW, 0o600)\\n"
                "    try:\\n"
                "        os.write(fd_m, b'1')\\n"
                "    finally:\\n"
                "        os.close(fd_m)\\n"
                "    return orig_execve(p, a, e)\\n"
                "g['os'].execve = count_execve\\n"
                "try:\\n"
                "    # Positive control: confirm cross-fork execve observer detects a real git --version execution.\\n"
                "    rc_ctl, _ = m['git'](None, b'--version')\\n"
                "    assert rc_ctl == 0 and os.path.exists(exec_mark) and len(open(exec_mark, 'rb').read()) >= 1, 'cross-fork execve observer did not record positive control'\\n"
                "    os.unlink(exec_mark)\\n"
                "    assert not os.path.exists(exec_mark), 'failed to clear exec_mark after positive control'\\n"
                "    # (a1) killpg EPERM on all signals (caught on sig=0 before probe fork).\\n"
                "    g['_KILLPG_VERIFIED'] = False\\n"
                "    g['os'].killpg = lambda pg, sg: (_ for _ in ()).throw(PermissionError(errno.EPERM, 'denied'))\\n"
                "    try:\\n"
                "        m['git'](None, b'--version')\\n"
                "    except m['Fault'] as fa1:\\n"
                "        assert fa1.args[0] == 'GIT' and fa1.args[1] == b'killpg', f'unexpected killpg EPERM fault: {fa1.args}'\\n"
                "    else:\\n"
                "        raise AssertionError('git() ran despite killpg EPERM')\\n"
                "    assert not os.path.exists(exec_mark) and not g['ACTIVE_PROCS'], 'execve or ACTIVE_PROCS leaked on killpg EPERM'\\n"
                "    # (a2) killpg allows sig=0 but refuses SIGKILL -> caught by zero-workload probe before Git execve.\\n"
                "    g['_KILLPG_VERIFIED'] = False\\n"
                "    def deny_killpg_sigkill(pg, sg):\\n"
                "        if sg == 0: return orig_killpg(pg, sg)\\n"
                "        raise PermissionError(errno.EPERM, 'sigkill denied')\\n"
                "    g['os'].killpg = deny_killpg_sigkill\\n"
                "    try:\\n"
                "        m['git'](None, b'--version')\\n"
                "    except m['Fault'] as fa2:\\n"
                "        assert fa2.args[0] == 'GIT' and fa2.args[1] == b'killpg', f'unexpected killpg SIGKILL EPERM fault: {fa2.args}'\\n"
                "    else:\\n"
                "        raise AssertionError('git() ran despite killpg(SIGKILL) EPERM')\\n"
                "    assert not os.path.exists(exec_mark) and not g['ACTIVE_PROCS'], 'execve or ACTIVE_PROCS leaked on killpg SIGKILL EPERM'\\n"
                "    # (b) Silent no-op killpg(SIGKILL) must be detected, probe child cleanly shut down via pipe EOF, and Git refused.\\n"
                "    g['_KILLPG_VERIFIED'] = False\\n"
                "    g['KILL_WAIT_TIMEOUT_SEC'] = 0.1\\n"
                "    g['os'].killpg = lambda pg, sg: orig_killpg(pg, sg) if sg == 0 else None\\n"
                "    try:\\n"
                "        m['git'](None, b'--version')\\n"
                "    except m['Fault'] as fb:\\n"
                "        assert fb.args[0] == 'GIT' and fb.args[1] == b'killpg', f'unexpected no-op killpg fault: {fb.args}'\\n"
                "    else:\\n"
                "        raise AssertionError('git() ran despite no-op killpg(SIGKILL)')\\n"
                "    assert not os.path.exists(exec_mark) and not g['ACTIVE_PROCS'], 'execve or ACTIVE_PROCS leaked on no-op killpg'\\n"
                "    # (c) Unavailable or failing prctl(PR_SET_PDEATHSIG) must fail closed in spawn_process before execve.\\n"
                "    g['os'].killpg = orig_killpg\\n"
                "    g['KILL_WAIT_TIMEOUT_SEC'] = orig_kw\\n"
                "    g['_KILLPG_VERIFIED'] = True\\n"
                "    def _fail_prctl(*a):\\n"
                "        ctypes.set_errno(errno.EPERM)\\n"
                "        return -1\\n"
                "    for _pr_val in (None, _fail_prctl):\\n"
                "        g['_LIBC_PRCTL'] = _pr_val\\n"
                "        try:\\n"
                "            m['spawn_process']([b'/bin/true'])\\n"
                "        except m['Fault'] as fc:\\n"
                "            assert fc.args[0] == 'GIT', f'unexpected prctl fail-closed fault: {fc.args}'\\n"
                "        else:\\n"
                "            raise AssertionError('spawn_process executed despite unavailable/denied PR_SET_PDEATHSIG')\\n"
                "    assert not os.path.exists(exec_mark) and not g['ACTIVE_PROCS'], 'execve ran despite PR_SET_PDEATHSIG failure'\\n"
                "finally:\\n"
                "    g['os'].killpg = orig_killpg\\n"
                "    g['os'].execve = orig_execve\\n"
                "    g['KILL_WAIT_TIMEOUT_SEC'] = orig_kw\\n"
                "    g['_LIBC_PRCTL'] = orig_prctl\\n"
                "    shutil.rmtree(exec_dir, ignore_errors=True)\\n"
            )
            p_kpg = subprocess.Popen(
                [sys.executable, "-I", "-c", _wrap_assert_script(kpg_body, res_kpg, tok_kpg), sys.argv[1]],
                stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            )
            try:
                kpg_out, kpg_err = _communicate_inner(p_kpg, 5.0, "13a_r92_killpg_preflight", "13a_r92_killpg_preflight timed out")
                _verify_assert_res(p_kpg.returncode, "13a_r92_killpg_preflight", res_kpg, tok_kpg, kpg_err, out_bytes=kpg_out)
            except (AssertionError, _ProbeTimeout):
                if p_kpg.poll() is None:
                    p_kpg.kill()
                    p_kpg.wait()
                _drain_descendants()
                raise
            finally:
                if p_kpg.poll() is None:
                    p_kpg.kill()
                    p_kpg.wait()
                _unlink_quiet(res_kpg)
                p_kpg.stdout.close()
                p_kpg.stderr.close()
            # R92: Persistent runtime killpg+kill EPERM through CLI exit must still terminate the timed-out child via kernel PR_SET_PDEATHSIG(SIGKILL).
            pid_pd = os.path.join(pg_dir, "r92-pdeathsig.pid")
            _unlink_quiet(pid_pd)
            res_pd, tok_pd = _make_inner_res(pg_dir, "13a_pd_r92")
            pd_child_py = f"import os, time; f = open({pid_pd!r}, 'w', encoding='ascii'); f.write(str(os.getpid())); f.flush(); f.close(); time.sleep(30)"
            pd_code = _wrap_main_runner(res_pd, tok_pd, [
                "import errno, os, runpy, sys",
                "m = runpy.run_path(sys.argv[1])",
                "g = m['main'].__globals__",
                "m['_require_killpg']()",
                "g['GIT_TIMEOUT_SEC'] = 0.4",
                "g['KILL_WAIT_TIMEOUT_SEC'] = 0.2",
                f"g['git_argv'] = lambda *a, **kw: ([os.fsencode(sys.executable), b'-I', b'-c', {os.fsencode(pd_child_py)!r}], False)",
                "armed_pd = [False]",
                "def _persist_deny_killpg(pg, sg):",
                "    if not armed_pd[0]:",
                "        armed_pd[0] = True",
                "        _w_res('ARMED')",
                "    raise PermissionError(errno.EPERM, 'persistent killpg denied')",
                "orig_ok_pd = g['os'].kill",
                "def _persist_deny_kill(pid_k, sg):",
                "    if pid_k != os.getpid():",
                "        raise PermissionError(errno.EPERM, 'persistent kill denied')",
                "    return orig_ok_pd(pid_k, sg)",
                "g['os'].killpg = _persist_deny_killpg",
                "g['os'].kill = _persist_deny_kill",
            ])
            p_pd = subprocess.Popen(
                [sys.executable, "-I", "-c", pd_code, sys.argv[1], sys.argv[2], sys.argv[4]],
                stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            )
            try:
                pd_out, pd_err = _communicate_inner(p_pd, 5.0, "13a_r92_pdeathsig_eperm", "13a_r92_pdeathsig_eperm timed out")
                _verify_runner_res(p_pd.returncode, "13a_r92_pdeathsig_eperm", res_pd, tok_pd, expected_rc=2, expected_fault_code="GIT", require_enter=True, require_armed=True, err_bytes=pd_err, out_bytes=pd_out)
                wait_dead(pid_pd, "r92-pdeathsig-persistent-eperm")
            except (AssertionError, _ProbeTimeout):
                _stop_inner(p_pd)
                _drain_descendants()
                raise
            finally:
                _stop_inner(p_pd)
                _unlink_quiet(res_pd)
                _unlink_quiet(pid_pd)
                p_pd.stdout.close()
                p_pd.stderr.close()

        _run_forked_probe('13a_sigchld_echild', _probe_fn_13a_sigchld_echild, limit=12.0)
        def _probe_fn_13b_bounded_stdout_hdr():
            # 13b) R70: Bounded stdout in git() and bounded header line in CatFileStream._readline must reject oversized output before OOM.
            big_out_code = (
                "import sys\\n"
                "blk = b'A' * 65536\\n"
                "try:\\n"
                "    for _ in range(32):\\n"
                "        sys.stdout.buffer.write(blk)\\n"
                "        sys.stdout.buffer.flush()\\n"
                "except BrokenPipeError:\\n"
                "    pass\\n"
            )
            try:
                g["git_argv"] = lambda *a, **kw: ([os.fsencode(sys.executable), b"-I", b"-c", os.fsencode(big_out_code)], False)
                try:
                    m["git"](None, b"--version")
                except m["Fault"] as f_big:
                    assert f_big.args[0] == "GIT", f"unexpected oversized git stdout fault: {f_big.args}"
                else:
                    raise AssertionError("oversized git stdout was not rejected")
                # Oversized cat-file header without newline must fail immediately in _readline before reading megabytes.
                old_read_hdr = g["os"].read
                hdr_bytes = [0]
                st_hdr = m["CatFileStream"](gitdir, m["OBJECT_METADATA"])
                try:
                    st_hdr._start()
                    out_fd_hdr = st_hdr.out_fd
                    def count_hdr_read(fd, n):
                        data = old_read_hdr(fd, n)
                        if fd == out_fd_hdr:
                            hdr_bytes[0] += len(data)
                        return data
                    g["os"].read = count_hdr_read
                    st_hdr.query([want])
                except m["Fault"] as f_hdr:
                    assert f_hdr.args[0] == "GIT", f"unexpected oversized cat-file header fault: {f_hdr.args}"
                    assert hdr_bytes[0] <= 16384, f"oversized cat-file header buffered too much: {hdr_bytes[0]}"
                else:
                    raise AssertionError("oversized cat-file header was not rejected")
                finally:
                    g["os"].read = old_read_hdr
                    st_hdr.close(check_eof=False)
            finally:
                g["git_argv"] = orig_argv

        _run_forked_probe('13b_bounded_stdout_hdr', _probe_fn_13b_bounded_stdout_hdr)
        def _probe_fn_13c_open_reg_toctou():
            # 13c) R72: lstat->open TOCTOU swapping commondir or loose ref to a FIFO must fail immediately via O_NONBLOCK + fstat without blocking open(2).
            res_toc, tok_toc = _make_inner_res(pg_dir, "13c_toc")
            fifo_toctou_body = (
                "import os, runpy, sys, tempfile\\n"
                "m = runpy.run_path(sys.argv[1])\\n"
                "g = m['main'].__globals__\\n"
                "with tempfile.TemporaryDirectory(prefix='r72-toctou-') as td:\\n"
                "    gd = os.path.join(os.fsencode(td), b'wt')\\n"
                "    os.makedirs(os.path.join(gd, b'refs', b'heads'))\\n"
                "    cd = os.path.join(gd, b'commondir')\\n"
                "    refp = os.path.join(gd, b'refs', b'heads', b'topic')\\n"
                "    open(cd, 'wb').write(b'.')\\n"
                "    open(refp, 'wb').write(b'0' * 40)\\n"
                "    real_lstat = g['os'].lstat\\n"
                "    swapped = set()\\n"
                "    def swap_to_fifo(p):\\n"
                "        st = real_lstat(p)\\n"
                "        if p in (cd, refp) and p not in swapped:\\n"
                "            swapped.add(p)\\n"
                "            os.unlink(p)\\n"
                "            os.mkfifo(p)\\n"
                "        return st\\n"
                "    g['os'].lstat = swap_to_fifo\\n"
                "    try:\\n"
                "        try:\\n"
                "            m['common_git_dir'](gd)\\n"
                "        except m['Fault'] as f1:\\n"
                "            assert f1.args[0] == 'GIT', f1.args\\n"
                "        else:\\n"
                "            raise AssertionError('commondir TOCTOU FIFO not rejected')\\n"
                "        os.unlink(cd)\\n"
                "        try:\\n"
                "            m['verify_loose_ref_case'](gd, b'refs/heads/topic', b'refs/heads/topic', (2, 40, 0))\\n"
                "        except m['Fault'] as f2:\\n"
                "            assert f2.args[0] == 'GIT', f2.args\\n"
                "        else:\\n"
                "            raise AssertionError('loose ref TOCTOU FIFO not rejected')\\n"
                "        assert cd in swapped and refp in swapped, f'TOCTOU FIFO swap hooks did not fire: {swapped!r}'\\n"
                "    finally:\\n"
                "        g['os'].lstat = real_lstat\\n"
            )
            p_toctou = subprocess.Popen(
                [sys.executable, "-I", "-c", _wrap_assert_script(fifo_toctou_body, res_toc, tok_toc), sys.argv[1]],
                stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            )
            try:
                t_out, t_err = _communicate_inner(
                    p_toctou, 2.0, "13c_open_reg_toctou",
                    "R72 TOCTOU FIFO open(2) blocked without O_NONBLOCK + fstat",
                )
                _verify_assert_res(p_toctou.returncode, "13c_open_reg_toctou", res_toc, tok_toc, t_err, out_bytes=t_out)
            finally:
                _unlink_quiet(res_toc)
                p_toctou.stdout.close()
                p_toctou.stderr.close()

        _run_forked_probe('13c_open_reg_toctou', _probe_fn_13c_open_reg_toctou)
        def _probe_fn_13d_no_sigalrm_full_stderr():
            # 13d) R58/R66/R72: Platform without SIGALRM/setitimer/pthread_kill (simulated Windows) with a full stderr pipe must return ETIMEDOUT (not AttributeError/EIO) and exit 2 promptly instead of hanging.
            res_wf, tok_wf = _make_inner_res(pg_dir, "13d_wf")
            win_full_body = (
                "import errno, runpy, select, signal, sys, types\\n"
                "sys.platform = 'win32'\\n"
                "sys.modules['resource'] = None\\n"
                "ws = types.ModuleType('select'); ws.select = select.select; sys.modules['select'] = ws\\n"
                "for a in ('SIGALRM', 'ITIMER_REAL', 'setitimer', 'getitimer', 'pthread_sigmask', 'pthread_kill', 'SIGHUP'):\\n"
                "    if hasattr(signal, a): delattr(signal, a)\\n"
                "try:\\n"
                "    m = runpy.run_path(sys.argv[1])\\n"
                "except ModuleNotFoundError as _mne:\\n"
                "    if _mne.name == 'resource':\\n"
                "        raise AssertionError(f'precheck imported resource at module top level: {_mne}')\\n"
                "    raise\\n"
                "try:\\n"
                "    err = m['write_bounded_fd'](2, b'x', idle_timeout=0.05)\\n"
                "except AttributeError as _ae1:\\n"
                "    raise AssertionError(f'write_bounded_fd raised AttributeError without SIGALRM: {_ae1}')\\n"
                "assert err is not None and err.errno == errno.ETIMEDOUT, f'expected ETIMEDOUT without SIGALRM, got {err!r}'\\n"
                "try:\\n"
                "    rc_wf = m['main'](sys.argv[1:])\\n"
                "except AttributeError as _ae2:\\n"
                "    raise AssertionError(f'main raised AttributeError without SIGALRM: {_ae2}')\\n"
                "assert rc_wf == 2, f'expected rc=2 on no-SIGALRM full stderr, got {rc_wf}'\\n"
            )
            r_wf, w_wf = os.pipe()
            try:
                fl_wf = fcntl.fcntl(w_wf, fcntl.F_GETFL)
                fcntl.fcntl(w_wf, fcntl.F_SETFL, fl_wf | os.O_NONBLOCK)
                try:
                    while True:
                        os.write(w_wf, b"W" * 4096)
                except BlockingIOError:
                    pass
                fcntl.fcntl(w_wf, fcntl.F_SETFL, fl_wf)
                p_wf = subprocess.Popen(
                    [sys.executable, "-I", "-c", _wrap_assert_script(win_full_body, res_wf, tok_wf), sys.argv[1], sys.argv[2], sys.argv[4], sys.argv[4], "proof/x"],
                    stdout=subprocess.PIPE, stderr=w_wf,
                )
                try:
                    wf_out, wf_err = _communicate_inner(
                        p_wf, 2.0, "13d_no_sigalrm_full_stderr",
                        "no-SIGALRM platform hung writing FAULT to full stderr pipe",
                    )
                    _verify_assert_res(p_wf.returncode, "13d_no_sigalrm_full_stderr", res_wf, tok_wf, wf_err, out_bytes=wf_out)
                finally:
                    _unlink_quiet(res_wf)
                    p_wf.stdout.close()
            finally:
                os.close(r_wf)
                os.close(w_wf)

        _run_forked_probe('13d_no_sigalrm_full_stderr', _probe_fn_13d_no_sigalrm_full_stderr)
        def _probe_fn_13e_setitimer_pkill_fallback():
            # 13e) R73/R74/R75: When setitimer() fails with OSError at runtime, pthread_kill(SIGALRM) watchdog must keep os.write synchronous on main thread:
            #   (1) last-page-writable pipe (2000B free where select/poll == []) still emits GREEN rc=0;
            #   (2) shared-pipe TOCTOU (pipe becomes full right before os.write) interrupts cleanly rc=2, writes PRECHECK FAULT OUTPUT to writable stderr, and emits ZERO late GREEN after drain.
            orig_setitimer_r73 = g["signal"].setitimer
            orig_check_r73 = g["check"]
            orig_open_std_r73 = g["open_std_fd"]
            orig_out_to_r73 = g["STDOUT_WRITE_TIMEOUT_SEC"]
            orig_write_r73 = g["os"].write
            r_ti_out, w_ti_out = os.pipe()
            r_ti_err, w_ti_err = os.pipe()
            try:
                def fail_setitimer(*a, **kw):
                    raise PermissionError(_errno.EPERM, "Operation not permitted")
                g["signal"].setitimer = fail_setitimer
                g["check"] = lambda *a, **kw: (want, b"proof")
                g["STDOUT_WRITE_TIMEOUT_SEC"] = 0.08
                g["open_std_fd"] = lambda fd: w_ti_out if fd == 1 else (w_ti_err if fd == 2 else orig_open_std_r73(fd))
                # (1) Fill cap - 2000 bytes so all page slots are allocated with 2000B free in last page (select == []): GREEN must still succeed rc=0.
                pg_ti = os.sysconf("SC_PAGE_SIZE")
                fl_ti = fcntl.fcntl(w_ti_out, fcntl.F_GETFL)
                fcntl.fcntl(w_ti_out, fcntl.F_SETFL, fl_ti | os.O_NONBLOCK)
                cap_ti = 0
                try:
                    while True:
                        cap_ti += orig_write_r73(w_ti_out, b"T" * pg_ti)
                except BlockingIOError:
                    pass
                fcntl.fcntl(w_ti_out, fcntl.F_SETFL, fl_ti)
                got_dr = 0
                while got_dr < cap_ti:
                    got_dr += len(os.read(r_ti_out, 65536))
                pre_ti = cap_ti - 2000
                sent_ti = 0
                while sent_ti < pre_ti:
                    sent_ti += orig_write_r73(w_ti_out, b"T" * min(pg_ti, pre_ti - sent_ti))
                rc_ti_ok = m["main"]([sys.argv[1], sys.argv[2], sys.argv[4], sys.argv[4], "proof/x"])
                assert rc_ti_ok == 0, f"expected rc=0 on last-page-writable stdout when setitimer fails, got rc={rc_ti_ok}"
                got_dr2 = 0
                got_ti_chunks = []
                fcntl.fcntl(r_ti_out, fcntl.F_SETFL, fcntl.fcntl(r_ti_out, fcntl.F_GETFL) | os.O_NONBLOCK)
                try:
                    while True:
                        b_ti = os.read(r_ti_out, 65536)
                        if not b_ti:
                            break
                        got_ti_chunks.append(b_ti)
                except BlockingIOError:
                    pass
                fcntl.fcntl(r_ti_out, fcntl.F_SETFL, fcntl.fcntl(r_ti_out, fcntl.F_GETFL) & ~os.O_NONBLOCK)
                got_ti_green = b"".join(got_ti_chunks)[pre_ti:]
                expected_ti_green = b"PRECHECK GREEN OK " + want + b" role=proof\\n"
                assert got_ti_green == expected_ti_green, f"unexpected GREEN line on last-page pipe: got={got_ti_green!r} want={expected_ti_green!r}"
                # (2) Shared-pipe TOCTOU: stdout starts EMPTY (writable), then another writer fills it right before _raw_write_once(w_ti_out, ...).
                orig_raw_r73 = g["_raw_write_once"]
                raced_once = [False]
                def toctou_fill_write(fd, buf):
                    if fd == w_ti_out and not raced_once[0]:
                        raced_once[0] = True
                        fl_x = fcntl.fcntl(w_ti_out, fcntl.F_GETFL)
                        fcntl.fcntl(w_ti_out, fcntl.F_SETFL, fl_x | os.O_NONBLOCK)
                        for blk_ti in (b"F" * 4096, b"F" * 256, b"F"):
                            try:
                                while True:
                                    orig_write_r73(w_ti_out, blk_ti)
                            except BlockingIOError:
                                pass
                        fcntl.fcntl(w_ti_out, fcntl.F_SETFL, fl_x)
                    return orig_raw_r73(fd, buf)
                g["_raw_write_once"] = toctou_fill_write
                try:
                    rc_ti = m["main"]([sys.argv[1], sys.argv[2], sys.argv[4], sys.argv[4], "proof/x"])
                finally:
                    g["_raw_write_once"] = orig_raw_r73
                assert rc_ti == 2, f"expected rc=2 OUTPUT fault on shared-pipe TOCTOU when setitimer fails, got rc={rc_ti}"
                os.close(w_ti_err); w_ti_err = None
                err_ti_chunks = []
                while True:
                    _et_b = os.read(r_ti_err, 65536)
                    if not _et_b:
                        break
                    err_ti_chunks.append(_et_b)
                got_ti_err = b"".join(err_ti_chunks)
                _sc_ti = _InnerStderrProtocolScanner()
                _sc_ti.feed(got_ti_err)
                _sc_ti.finish()
                assert _sc_ti.summary() == (len(got_ti_err), 1, "OUTPUT", False) and got_ti_err.startswith(b"PRECHECK FAULT OUTPUT stdout ") and got_ti_err.endswith(b"\\n") and got_ti_err.count(b"\\n") == 1, f"invalid FAULT diagnostic when setitimer fails: proto={_sc_ti.summary()!r} err={got_ti_err!r}"
                # Drain stdout AFTER timeout and verify no late PRECHECK GREEN line was written.
                fl_r_ti = fcntl.fcntl(r_ti_out, fcntl.F_GETFL)
                fcntl.fcntl(r_ti_out, fcntl.F_SETFL, fl_r_ti | os.O_NONBLOCK)
                drained_ti = []
                try:
                    while True:
                        blk = os.read(r_ti_out, 65536)
                        if not blk:
                            break
                        drained_ti.append(blk)
                except BlockingIOError:
                    pass
                time.sleep(0.05)
                os.close(w_ti_out); w_ti_out = None
                fcntl.fcntl(r_ti_out, fcntl.F_SETFL, fl_r_ti)
                while True:
                    blk = os.read(r_ti_out, 65536)
                    if not blk:
                        break
                    drained_ti.append(blk)
                assert b"PRECHECK GREEN" not in b"".join(drained_ti), "late GREEN line written to stdout after timeout"
            finally:
                g["signal"].setitimer = orig_setitimer_r73
                g["check"] = orig_check_r73
                g["open_std_fd"] = orig_open_std_r73
                g["STDOUT_WRITE_TIMEOUT_SEC"] = orig_out_to_r73
                g["os"].write = orig_write_r73
                os.close(r_ti_out)
                if w_ti_out is not None:
                    os.close(w_ti_out)
                os.close(r_ti_err)
                if w_ti_err is not None:
                    os.close(w_ti_err)

        _run_forked_probe('13e_setitimer_pkill_fallback', _probe_fn_13e_setitimer_pkill_fallback)
        def _probe_fn_13g_both_refused():
            # 13g) R75/R76/R77/R78: When BOTH setitimer() and pthread_kill() are refused, full pipe, shared O_NONBLOCK pipe, PTY AND blocking regular-file writes must fail fast with ETIMEDOUT (0 bytes written), while CatFileStream.query() MUST still succeed via its private O_NONBLOCK in_fd; Thread.start RuntimeError must still exit 2 cleanly.
            res_br, tok_br = _make_inner_res(pg_dir, "13g_br")
            both_refused_body = (
                "import errno, fcntl, os, pty, runpy, signal, sys, tempfile, threading, time\\n"
                "m = runpy.run_path(sys.argv[1])\\n"
                "g = m['main'].__globals__\\n"
                "itimer_cnt = [0]\\n"
                "pkill_cnt = [0]\\n"
                "def deny_it(*a, **kw):\\n"
                "    itimer_cnt[0] += 1\\n"
                "    raise PermissionError(errno.EPERM, 'denied')\\n"
                "def deny_pk(*a, **kw):\\n"
                "    pkill_cnt[0] += 1\\n"
                "    raise PermissionError(errno.EPERM, 'denied')\\n"
                "orig_setitimer = g['signal'].setitimer\\n"
                "orig_pkill = g['signal'].pthread_kill\\n"
                "g['signal'].setitimer = deny_it\\n"
                "g['signal'].pthread_kill = deny_pk\\n"
                "r_fd, w_fd = os.pipe()\\n"
                "try:\\n"
                "    fl = fcntl.fcntl(w_fd, fcntl.F_GETFL)\\n"
                "    fcntl.fcntl(w_fd, fcntl.F_SETFL, fl | os.O_NONBLOCK)\\n"
                "    try:\\n"
                "        while True: os.write(w_fd, b'B' * 4096)\\n"
                "    except BlockingIOError: pass\\n"
                "    fcntl.fcntl(w_fd, fcntl.F_SETFL, fl)\\n"
                "    t0 = time.monotonic()\\n"
                "    err = m['write_bounded_fd'](w_fd, b'PRECHECK GREEN OK x' + bytes([10]), idle_timeout=0.05)\\n"
                "    assert err is not None and err.errno == errno.ETIMEDOUT, f'expected ETIMEDOUT on pipe, got {err!r}'\\n"
                "    assert time.monotonic() - t0 < 0.5, 'both-refused pipe write took too long'\\n"
                "finally:\\n"
                "    os.close(r_fd); os.close(w_fd)\\n"
                "r_nbp, w_nbp = os.pipe()\\n"
                "try:\\n"
                "    fl_nbp = fcntl.fcntl(w_nbp, fcntl.F_GETFL)\\n"
                "    fcntl.fcntl(w_nbp, fcntl.F_SETFL, fl_nbp | os.O_NONBLOCK)\\n"
                "    err_nbp = m['write_bounded_fd'](w_nbp, b'PRECHECK GREEN OK x' + bytes([10]), idle_timeout=0.05)\\n"
                "    assert err_nbp is not None and err_nbp.errno == errno.ETIMEDOUT, f'shared O_NONBLOCK pipe bypassed timeout guard: {err_nbp!r}'\\n"
                "    os.close(w_nbp); w_nbp = None\\n"
                "    assert os.read(r_nbp, 1024) == b'', 'shared O_NONBLOCK pipe was written without interrupt primitive'\\n"
                "finally:\\n"
                "    os.close(r_nbp)\\n"
                "    if w_nbp is not None: os.close(w_nbp)\\n"
                "m_pty, s_pty = pty.openpty()\\n"
                "try:\\n"
                "    t1 = time.monotonic()\\n"
                "    err_p = m['write_bounded_fd'](s_pty, b'PRECHECK FAULT GIT x' + bytes([10]), idle_timeout=0.05)\\n"
                "    assert err_p is not None and err_p.errno == errno.ETIMEDOUT, f'expected ETIMEDOUT on PTY, got {err_p!r}'\\n"
                "    assert time.monotonic() - t1 < 0.5, 'both-refused PTY write took too long'\\n"
                "finally:\\n"
                "    os.close(m_pty); os.close(s_pty)\\n"
                "with tempfile.TemporaryFile() as reg_f:\\n"
                "    err_r = m['write_bounded_fd'](reg_f.fileno(), b'PRECHECK GREEN OK x' + bytes([10]), idle_timeout=0.05)\\n"
                "    assert err_r is not None and err_r.errno == errno.ETIMEDOUT, f'expected ETIMEDOUT on blocking regular file, got {err_r!r}'\\n"
                "    reg_f.seek(0)\\n"
                "    assert reg_f.read() == b'', 'blocking regular file was written without interrupt primitive'\\n"
                "    fl_reg = fcntl.fcntl(reg_f.fileno(), fcntl.F_GETFL)\\n"
                "    fcntl.fcntl(reg_f.fileno(), fcntl.F_SETFL, fl_reg | os.O_NONBLOCK)\\n"
                "    err_r_nb = m['write_bounded_fd'](reg_f.fileno(), b'PRECHECK GREEN OK x' + bytes([10]), idle_timeout=0.05)\\n"
                "    assert err_r_nb is not None and err_r_nb.errno == errno.ETIMEDOUT, f'expected ETIMEDOUT on O_NONBLOCK regular file, got {err_r_nb!r}'\\n"
                "    reg_f.seek(0)\\n"
                "    assert reg_f.read() == b'', 'O_NONBLOCK regular file bypassed timeout guard without interrupt primitive'\\n"
                "gd_br = m['resolve_git_dir'](os.fsencode(sys.argv[2]))\\n"
                "want_br = os.fsencode(sys.argv[3])\\n"
                "orig_spawn_br = g['spawn_process']\\n"
                "st_br_spawned = [False]\\n"
                "def track_spawn_br(*a, **kw):\\n"
                "    p = orig_spawn_br(*a, **kw)\\n"
                "    st_br_spawned[0] = True\\n"
                "    return p\\n"
                "g['spawn_process'] = track_spawn_br\\n"
                "st_br = m['CatFileStream'](gd_br, m['OBJECT_METADATA'])\\n"
                "try:\\n"
                "    try:\\n"
                "        meta_br = st_br.query([want_br])\\n"
                "        assert want_br in meta_br and meta_br[want_br][0] == b'commit', f'unexpected CatFileStream meta: {meta_br!r}'\\n"
                "        st_br.close(check_eof=True)\\n"
                "    except m['Fault'] as f_br:\\n"
                "        _bp_msg = 'cat-file ' + ''.join(map(chr, (36755, 20837, 20889, 20837, 36229, 26102)))\\n"
                "        if st_br_spawned[0] and f_br.args == ('GIT', b'cat-file', _bp_msg):\\n"
                "            raise AssertionError(f'CatFileStream failed on private O_NONBLOCK pipe: {f_br.args}')\\n"
                "        raise\\n"
                "finally:\\n"
                "    g['spawn_process'] = orig_spawn_br\\n"
                "    st_br.close(check_eof=False)\\n"
                "g['signal'].pthread_kill = orig_pkill\\n"
                "assert itimer_cnt[0] >= 1 and pkill_cnt[0] >= 1, f'both-refused hooks did not fire: itimer={itimer_cnt[0]} pkill={pkill_cnt[0]}'\\n"
                "orig_tstart = threading.Thread.start\\n"
                "tstart_cnt = [0]\\n"
                "def fail_tstart(self):\\n"
                "    tstart_cnt[0] += 1\\n"
                "    raise RuntimeError('can not start new thread')\\n"
                "threading.Thread.start = fail_tstart\\n"
                "try:\\n"
                "    g['check'] = lambda *a, **kw: (b'0' * 40, b'proof')\\n"
                "    r_rto, w_rto = os.pipe()\\n"
                "    r_rte, w_rte = os.pipe()\\n"
                "    orig_open_std = g['open_std_fd']\\n"
                "    try:\\n"
                "        g['open_std_fd'] = lambda fd: w_rto if fd == 1 else (w_rte if fd == 2 else orig_open_std(fd))\\n"
                "        try:\\n"
                "            rc_rt = m['main']([sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[3], 'proof/x'])\\n"
                "        except RuntimeError as e_rt:\\n"
                "            raise AssertionError(f'Thread.start RuntimeError escaped main(): {e_rt}')\\n"
                "        os.close(w_rto); w_rto = None; os.close(w_rte); w_rte = None\\n"
                "        out_rt = os.read(r_rto, 4096); err_rt = os.read(r_rte, 4096)\\n"
                "        assert rc_rt == 2 and out_rt == b'' and err_rt == b'', f'expected rc=2 with empty output on Thread.start RuntimeError, got rc={rc_rt} out={out_rt!r} err={err_rt!r}'\\n"
                "        assert tstart_cnt[0] >= 1, 'Thread.start hook did not fire'\\n"
                "    finally:\\n"
                "        g['open_std_fd'] = orig_open_std\\n"
                "        os.close(r_rto); os.close(r_rte)\\n"
                "        if w_rto is not None: os.close(w_rto)\\n"
                "        if w_rte is not None: os.close(w_rte)\\n"
                "finally:\\n"
                "    threading.Thread.start = orig_tstart\\n"
            )
            p_br = subprocess.Popen(
                [sys.executable, "-I", "-c", _wrap_assert_script(both_refused_body, res_br, tok_br), sys.argv[1], sys.argv[2], sys.argv[4]],
                stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            )
            try:
                br_out, br_err = _communicate_inner(
                    p_br, 3.0, "13g_both_refused",
                    "R75 blocked in os.write when both setitimer and pthread_kill were refused",
                )
                _verify_assert_res(p_br.returncode, "13g_both_refused", res_br, tok_br, br_err, out_bytes=br_out)
            finally:
                _unlink_quiet(res_br)
                p_br.stdout.close()
                p_br.stderr.close()

        _run_forked_probe('13g_both_refused', _probe_fn_13g_both_refused, limit=4.5)
        def _probe_fn_13g2_r106_cross_thread_pkill():
            # 13g2) R106: Dedicated isolated probe proving cross-thread pthread_kill EPERM (while self-signaling from main thread succeeds) is caught by worker-thread probe.
            res_106, tok_106 = _make_inner_res(pg_dir, "13g2_r106")
            r106_body = (
                "import errno, fcntl, os, runpy, signal, sys, tempfile, threading, time\\n"
                "m = runpy.run_path(sys.argv[1])\\n"
                "g = m['main'].__globals__\\n"
                "def deny(*a, **kw): raise PermissionError(errno.EPERM, 'denied')\\n"
                "orig_pkill = g['signal'].pthread_kill\\n"
                "g['signal'].setitimer = deny\\n"
                "main_tid_13g = threading.get_ident()\\n"
                "ct_denied = [0]\\n"
                "def self_only_pkill(tid, sig):\\n"
                "    if threading.get_ident() == main_tid_13g:\\n"
                "        return orig_pkill(tid, sig)\\n"
                "    ct_denied[0] += 1\\n"
                "    raise PermissionError(errno.EPERM, 'cross-thread denied')\\n"
                "g['signal'].pthread_kill = self_only_pkill\\n"
                "try:\\n"
                "    with tempfile.TemporaryFile() as reg_ct:\\n"
                "        err_ct1 = m['write_bounded_fd'](reg_ct.fileno(), b'PRECHECK GREEN OK x' + bytes([10]), idle_timeout=0.05)\\n"
                "        assert err_ct1 is not None and err_ct1.errno == errno.ETIMEDOUT, f'cross-thread pthread_kill EPERM bypassed worker probe on regular file (R106): {err_ct1!r}'\\n"
                "        reg_ct.seek(0)\\n"
                "        assert reg_ct.read() == b'', 'cross-thread pthread_kill EPERM wrote bytes after self-only probe (R106)'\\n"
                "    r_ct, w_ct = os.pipe()\\n"
                "    try:\\n"
                "        fl_ct = fcntl.fcntl(w_ct, fcntl.F_GETFL)\\n"
                "        fcntl.fcntl(w_ct, fcntl.F_SETFL, fl_ct | os.O_NONBLOCK)\\n"
                "        try:\\n"
                "            while True: os.write(w_ct, b'C' * 4096)\\n"
                "        except BlockingIOError: pass\\n"
                "        fcntl.fcntl(w_ct, fcntl.F_SETFL, fl_ct)\\n"
                "        t_ct = time.monotonic()\\n"
                "        err_ct2 = m['write_bounded_fd'](w_ct, b'PRECHECK GREEN OK x' + bytes([10]), idle_timeout=0.05)\\n"
                "        assert err_ct2 is not None and err_ct2.errno == errno.ETIMEDOUT, f'cross-thread pthread_kill EPERM did not return ETIMEDOUT on full pipe (R106): {err_ct2!r}'\\n"
                "        assert time.monotonic() - t_ct < 0.5, 'cross-thread pthread_kill EPERM hung on full pipe (R106)'\\n"
                "    finally:\\n"
                "        os.close(r_ct); os.close(w_ct)\\n"
                "    assert ct_denied[0] >= 1, 'cross-thread pthread_kill probe did not execute (R106)'\\n"
                "finally:\\n"
                "    g['signal'].pthread_kill = orig_pkill\\n"
            )
            p_106 = subprocess.Popen(
                [sys.executable, "-I", "-c", _wrap_assert_script(r106_body, res_106, tok_106), sys.argv[1]],
                stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            )
            try:
                out_106, err_106 = _communicate_inner(p_106, 2.5, "13g2_r106_cross_thread_pkill", "R106 cross-thread pthread_kill hung")
                _verify_assert_res(p_106.returncode, "13g2_r106_cross_thread_pkill", res_106, tok_106, err_106, out_bytes=out_106)
            finally:
                _unlink_quiet(res_106)
                p_106.stdout.close()
                p_106.stderr.close()

        _run_forked_probe('13g2_r106_cross_thread_pkill', _probe_fn_13g2_r106_cross_thread_pkill, limit=4.0)
        def _probe_fn_13g3a_r113_os_kill_fallback():
            # 13g3a) R113(a): Dedicated single-scenario probe proving runtime watchdog pthread_kill EPERM falls back to os.kill(pid, SIGALRM).
            res_113a, tok_113a = _make_inner_res(pg_dir, "13g3a_r113")
            r113a_body = (
                "import errno, fcntl, os, runpy, signal, sys, time\\n"
                "m = runpy.run_path(sys.argv[1])\\n"
                "g = m['main'].__globals__\\n"
                "def deny(*a, **kw): raise PermissionError(errno.EPERM, 'denied')\\n"
                "orig_pkill = g['signal'].pthread_kill\\n"
                "orig_okill = g['os'].kill\\n"
                "g['signal'].setitimer = deny\\n"
                "pk_calls_113 = [0]\\n"
                "ok_alrm_113 = [0]\\n"
                "def probe_ok_wd_fail(tid, sig):\\n"
                "    pk_calls_113[0] += 1\\n"
                "    if pk_calls_113[0] == 1:\\n"
                "        return orig_pkill(tid, sig)\\n"
                "    raise PermissionError(errno.EPERM, 'watchdog pthread_kill failed')\\n"
                "def track_os_kill(pid, sig):\\n"
                "    if pid == os.getpid() and sig == signal.SIGALRM:\\n"
                "        ok_alrm_113[0] += 1\\n"
                "    return orig_okill(pid, sig)\\n"
                "g['signal'].pthread_kill = probe_ok_wd_fail\\n"
                "g['os'].kill = track_os_kill\\n"
                "r_w1, w_w1 = os.pipe()\\n"
                "try:\\n"
                "    fl_w1 = fcntl.fcntl(w_w1, fcntl.F_GETFL)\\n"
                "    fcntl.fcntl(w_w1, fcntl.F_SETFL, fl_w1 | os.O_NONBLOCK)\\n"
                "    try:\\n"
                "        while True: os.write(w_w1, b'W' * 4096)\\n"
                "    except BlockingIOError: pass\\n"
                "    fcntl.fcntl(w_w1, fcntl.F_SETFL, fl_w1)\\n"
                "    t_w1 = time.monotonic()\\n"
                "    err_w1 = m['write_bounded_fd'](w_w1, b'PRECHECK GREEN OK x' + bytes([10]), idle_timeout=0.06)\\n"
                "    assert err_w1 is not None and err_w1.errno == errno.ETIMEDOUT, f'watchdog pthread_kill fallback did not wake via os.kill (R113): {err_w1!r}'\\n"
                "    assert time.monotonic() - t_w1 < 0.8, 'watchdog pthread_kill fallback hung (R113)'\\n"
                "    assert pk_calls_113[0] >= 2 and ok_alrm_113[0] >= 1, f'watchdog os.kill fallback hooks did not fire (R113): pk={pk_calls_113[0]} os_kill={ok_alrm_113[0]}'\\n"
                "finally:\\n"
                "    g['signal'].pthread_kill = orig_pkill\\n"
                "    g['os'].kill = orig_okill\\n"
                "    os.close(r_w1); os.close(w_w1)\\n"
            )
            p_113a = subprocess.Popen(
                [sys.executable, "-I", "-c", _wrap_assert_script(r113a_body, res_113a, tok_113a), sys.argv[1]],
                stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            )
            try:
                out_113a, err_113a = _communicate_inner(p_113a, 2.0, "13g3a_r113_os_kill_fallback", "R113(a) watchdog os.kill fallback hung")
                _verify_assert_res(p_113a.returncode, "13g3a_r113_os_kill_fallback", res_113a, tok_113a, err_113a, out_bytes=out_113a)
            finally:
                _unlink_quiet(res_113a)
                p_113a.stdout.close()
                p_113a.stderr.close()

        _run_forked_probe('13g3a_r113_os_kill_fallback', _probe_fn_13g3a_r113_os_kill_fallback, limit=3.5)
        def _probe_fn_13g3b_r113_watchdog_dual_fail():
            # 13g3b) R113(b): Dedicated single-scenario probe proving dual watchdog pthread_kill + os.kill(pid, SIGALRM) failure fails closed via direct os._exit(2).
            r_w2, w_w2 = os.pipe()
            res_w2, tok_w2 = _make_inner_res(pg_dir, "13g3b_r113")
            try:
                fl_w2 = fcntl.fcntl(w_w2, fcntl.F_GETFL)
                fcntl.fcntl(w_w2, fcntl.F_SETFL, fl_w2 | os.O_NONBLOCK)
                filled_w2 = 0
                try:
                    while True:
                        filled_w2 += os.write(w_w2, b"K" * 4096)
                except BlockingIOError:
                    pass
                fcntl.fcntl(w_w2, fcntl.F_SETFL, fl_w2)
                sub113_code = _wrap_main_runner(res_w2, tok_w2, [
                    "import errno, os, runpy, signal, sys",
                    "m = runpy.run_path(sys.argv[1])",
                    "g = m['main'].__globals__",
                    "g['STDOUT_WRITE_TIMEOUT_SEC'] = 0.06",
                    "g['check'] = lambda *a, **kw: (os.fsencode(sys.argv[3]), b'proof')",
                    "def deny_itimer_113(*a, **kw):",
                    "    _w_res('ARMED')",
                    "    raise PermissionError(errno.EPERM, 'no itimer')",
                    "g['signal'].setitimer = deny_itimer_113",
                    "orig_pk = g['signal'].pthread_kill",
                    "cnt = [0]",
                    "def pk_fail_after_probe(tid, sig):",
                    "    cnt[0] += 1",
                    "    if cnt[0] == 1: return orig_pk(tid, sig)",
                    "    _w_res('WD_PK_FAIL')",
                    "    raise PermissionError(errno.EPERM, 'wd pk fail')",
                    "g['signal'].pthread_kill = pk_fail_after_probe",
                    "orig_ok = g['os'].kill",
                    "def ok_deny_alrm(pid, sig):",
                    "    if pid == os.getpid() and sig == signal.SIGALRM:",
                    "        _w_res('WD_KILL_FAIL')",
                    "        raise PermissionError(errno.EPERM, 'wd kill fail')",
                    "    return orig_ok(pid, sig)",
                    "g['os'].kill = ok_deny_alrm",
                ])
                p_w2 = subprocess.Popen(
                    [sys.executable, "-I", "-c", sub113_code, sys.argv[1], sys.argv[2], sys.argv[4]],
                    stdout=w_w2, stderr=subprocess.PIPE,
                )
                os.close(w_w2); w_w2 = None
                try:
                    extra_w2, err_w2 = _communicate_inner_custom_out(p_w2, 1.5, "13g3b_r113_watchdog_dual_fail", "watchdog dual signal failure hung instead of failing closed with rc=2 (R113)", r_w2, b"K" * filled_w2)
                    _verify_runner_res(p_w2.returncode, "13g3b_r113_watchdog_dual_fail", res_w2, tok_w2, expected_rc=2, require_enter=True, require_armed=True, require_direct_exit_rcs=(2,), allow_empty_fault=True, err_bytes=err_w2, out_bytes=extra_w2, allowed_tags=("WD_PK_FAIL", "WD_KILL_FAIL"))
                    w2_raw = _read_inner_res(res_w2)
                    w2_lines = w2_raw[:-1].split("\\n") if w2_raw else []
                    assert f"{tok_w2}:WD_PK_FAIL" in w2_lines and f"{tok_w2}:WD_KILL_FAIL" in w2_lines, f"watchdog dual-fail hooks did not fire (R113): {w2_lines!r}"
                    assert err_w2 == b"", f"watchdog dual failure emitted unexpected stderr (R113): {err_w2[:128]!r}"
                    assert extra_w2 == b"", f"watchdog dual failure leaked stdout (R113): {extra_w2[:128]!r}"
                finally:
                    _stop_inner(p_w2)
                    p_w2.stderr.close()
            finally:
                _unlink_quiet(res_w2)
                os.close(r_w2)
                if w_w2 is not None: os.close(w_w2)

        _run_forked_probe('13g3b_r113_watchdog_dual_fail', _probe_fn_13g3b_r113_watchdog_dual_fail, limit=3.5)
        def _probe_fn_13g4_r114_active_proc_no_wd():
            # 13g4) R114: Dedicated isolated probe proving ACTIVE_PROCS non-empty refuses pthread_kill watchdog fallback immediately (ETIMEDOUT) without spawning threads.
            res_114, tok_114 = _make_inner_res(pg_dir, "13g4_r114")
            r114_body = (
                "import errno, os, runpy, sys, threading\\n"
                "m = runpy.run_path(sys.argv[1])\\n"
                "g = m['main'].__globals__\\n"
                "itimer_denied_ac = [0]\\n"
                "def deny(*a, **kw):\\n"
                "    itimer_denied_ac[0] += 1\\n"
                "    raise PermissionError(errno.EPERM, 'denied')\\n"
                "orig_setitimer = g['signal'].setitimer\\n"
                "g['signal'].setitimer = deny\\n"
                "live_p = m['spawn_process']([os.fsencode(sys.executable), b'-I', b'-c', b'import time; time.sleep(30)'])\\n"
                "r_ac, w_ac = os.pipe()\\n"
                "wd_started_ac = [0]\\n"
                "orig_ts_ac = threading.Thread.start\\n"
                "def count_ts_ac(self):\\n"
                "    wd_started_ac[0] += 1\\n"
                "    return orig_ts_ac(self)\\n"
                "threading.Thread.start = count_ts_ac\\n"
                "try:\\n"
                "    assert live_p in g['ACTIVE_PROCS']\\n"
                "    err_ac = m['write_bounded_fd'](w_ac, b'diag' + bytes([10]), idle_timeout=0.05)\\n"
                "    assert err_ac is not None and err_ac.errno == errno.ETIMEDOUT, f'active-proc setitimer EPERM did not fail fast with ETIMEDOUT (R114): {err_ac!r}'\\n"
                "    assert itimer_denied_ac[0] >= 1, 'setitimer hook did not fire (R114)'\\n"
                "    assert wd_started_ac[0] == 0, f'active-proc setitimer EPERM spawned watchdog thread (R114): {wd_started_ac[0]}'\\n"
                "finally:\\n"
                "    g['signal'].setitimer = orig_setitimer\\n"
                "    threading.Thread.start = orig_ts_ac\\n"
                "    m['cleanup_active_procs']()\\n"
                "    for st_ac in (live_p.stdin, live_p.stdout, live_p.stderr):\\n"
                "        if st_ac is not None:\\n"
                "            try: st_ac.close()\\n"
                "            except OSError: pass\\n"
                "    os.close(r_ac); os.close(w_ac)\\n"
            )
            p_114 = subprocess.Popen(
                [sys.executable, "-I", "-c", _wrap_assert_script(r114_body, res_114, tok_114), sys.argv[1]],
                stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            )
            try:
                out_114, err_114 = _communicate_inner(p_114, 2.5, "13g4_r114_active_proc_no_wd", "R114 active-proc no-watchdog hung")
                _verify_assert_res(p_114.returncode, "13g4_r114_active_proc_no_wd", res_114, tok_114, err_114, out_bytes=out_114)
            finally:
                _unlink_quiet(res_114)
                p_114.stdout.close()
                p_114.stderr.close()

        _run_forked_probe('13g4_r114_active_proc_no_wd', _probe_fn_13g4_r114_active_proc_no_wd, limit=4.0)
        def _probe_fn_13f_pack_refs_race():
            # 13f) R73/R74: Concurrent git pack-refs removing loose ref between lstat->scandir OR scandir->open must return None/cleanly (allow packed-refs resolution), NOT BAD_REV or GIT.
            with tempfile.TemporaryDirectory(prefix="r73-packrace-") as pr_dir:
                pr_gd = os.path.join(os.fsencode(pr_dir), b"repo.git")
                os.makedirs(os.path.join(pr_gd, b"refs", b"heads"))
                pr_ref = os.path.join(pr_gd, b"refs", b"heads", b"main")
                open(pr_ref, "wb").write(want + bytes([10]))
                real_lstat_pr = g["os"].lstat
                removed_pr = [False]
                def pack_remove_lstat(p):
                    st = real_lstat_pr(p)
                    if p == pr_ref and not removed_pr[0]:
                        removed_pr[0] = True
                        os.unlink(p)
                    return st
                g["os"].lstat = pack_remove_lstat
                try:
                    try:
                        res_pr = m["exact_loose_ref_in_dir"](pr_gd, b"refs/heads/main")
                    except m["Fault"] as f_pr1:
                        raise AssertionError(f"concurrent pack-refs lstat->scandir raised Fault: {f_pr1.args}")
                    assert res_pr is None, f"concurrent pack-refs lstat->scandir disappearance misclassified as {res_pr!r}"
                    assert removed_pr[0], "pack-refs lstat->scandir hook did not fire"
                finally:
                    g["os"].lstat = real_lstat_pr
                # Now test scandir->open disappearance during verify_loose_ref_case.
                open(pr_ref, "wb").write(want + bytes([10]))
                real_open_pr = builtins.open
                removed_open_pr = [False]
                def pack_remove_open(p, *a, **kw):
                    if p == pr_ref:
                        removed_open_pr[0] = True
                        os.unlink(p)
                    return real_open_pr(p, *a, **kw)
                builtins.open = pack_remove_open
                try:
                    try:
                        m["verify_loose_ref_case"](pr_gd, b"refs/heads/main", b"refs/heads/main", (2, 40, 0))
                    except m["Fault"] as f_pr2:
                        raise AssertionError(f"concurrent pack-refs scandir->open raised Fault: {f_pr2.args}")
                    assert removed_open_pr[0], "pack-refs scandir->open hook did not fire"
                finally:
                    builtins.open = real_open_pr

        _run_forked_probe('13f_pack_refs_race', _probe_fn_13f_pack_refs_race)
        def _probe_fn_11b_steady_red_lines():
            # 11b) Steady writable stdout emitting many red lines beyond STDOUT_WRITE_TIMEOUT_SEC total wall time must NOT drop trailing lines;
            # R92: Total red emission budget (RED_EMIT_TOTAL_BUDGET_SEC) must cap slow-draining bulk reds and preserve rc=1 or prompt rc=2 FAULT delivery.
            r_st, w_st = os.pipe()
            r_ste, w_ste = os.pipe()
            orig_out_timeout = g["STDOUT_WRITE_TIMEOUT_SEC"]
            orig_red_budget = g["RED_EMIT_TOTAL_BUDGET_SEC"]
            orig_check = g["check"]
            orig_raw_w11 = g["_raw_write_once"]
            orig_open_std = g["open_std_fd"]
            try:
                g["STDOUT_WRITE_TIMEOUT_SEC"] = 0.2
                g["open_std_fd"] = lambda fd: w_st if fd == 1 else (w_ste if fd == 2 else orig_open_std(fd))
                def fake_check(repo_a, base_a, head_a, br_a, app_a, red_cb):
                    for i in range(6):
                        red_cb("PATH_SCOPE", f"formal_math/Chan/Thm/F{i}.lean".encode("ascii"), "bad")
                    return want, b"proof"
                def slow_writable_write(fd, buf):
                    if fd == w_st:
                        time.sleep(0.055)
                    return orig_raw_w11(fd, buf)
                g["check"] = fake_check
                g["_raw_write_once"] = slow_writable_write
                rc_st = m["main"]([sys.argv[1], sys.argv[2], sys.argv[4], sys.argv[4], "proof/x"])
                assert rc_st == 1, f"expected rc=1 for steady reds, got {rc_st}"
                os.close(w_st); w_st = None
                os.close(w_ste); w_ste = None
                out_chunks, err_chunks = [], []
                while True:
                    ch = os.read(r_st, 65536)
                    if not ch: break
                    out_chunks.append(ch)
                while True:
                    ch = os.read(r_ste, 65536)
                    if not ch: break
                    err_chunks.append(ch)
                want_reds = b"".join(f"PRECHECK RED PATH_SCOPE formal_math/Chan/Thm/F{i}.lean bad".encode("ascii") + bytes([10]) for i in range(6))
                assert b"".join(out_chunks) == want_reds and b"".join(err_chunks) == b"", f"unexpected steady red output: out={b''.join(out_chunks)!r} err={b''.join(err_chunks)!r}"
                # R92: Slow-draining 20 reds (0.04s each << 0.5s idle timeout, 0.80s total >> 0.15s total budget) must cap promptly for both rc=1 and rc=2 FAULT.
                want_20 = [f"PRECHECK RED PATH_SCOPE formal_math/Chan/Thm/B{i:02d}.lean bad".encode("ascii") for i in range(20)]
                for raise_fault in (False, True):
                    rb_o, wb_o = os.pipe()
                    rb_e, wb_e = os.pipe()
                    try:
                        g["STDOUT_WRITE_TIMEOUT_SEC"] = 0.5
                        g["RED_EMIT_TOTAL_BUDGET_SEC"] = 0.15
                        g["open_std_fd"] = lambda fd, _wo=wb_o, _we=wb_e: _wo if fd == 1 else (_we if fd == 2 else orig_open_std(fd))
                        def fake_bulk_check(repo_a, base_a, head_a, br_a, app_a, red_cb, _rf=raise_fault):
                            for i in range(20):
                                red_cb("PATH_SCOPE", f"formal_math/Chan/Thm/B{i:02d}.lean".encode("ascii"), "bad")
                            if _rf:
                                raise m["Fault"]("GIT", b"after-reds", "boom")
                            return want, b"proof"
                        def slow_bulk_write(fd, buf, _wo=wb_o):
                            if fd == _wo:
                                time.sleep(0.04)
                            return orig_raw_w11(fd, buf)
                        g["check"] = fake_bulk_check
                        g["_raw_write_once"] = slow_bulk_write
                        t_b0 = time.monotonic()
                        rc_b = m["main"]([sys.argv[1], sys.argv[2], sys.argv[4], sys.argv[4], "proof/x"])
                        elapsed_b = time.monotonic() - t_b0
                        os.close(wb_o); wb_o = None
                        os.close(wb_e); wb_e = None
                        bo_chunks, be_chunks = [], []
                        while True:
                            ch = os.read(rb_o, 65536)
                            if not ch: break
                            bo_chunks.append(ch)
                        while True:
                            ch = os.read(rb_e, 65536)
                            if not ch: break
                            be_chunks.append(ch)
                        bo_data, be_data = b"".join(bo_chunks), b"".join(be_chunks)
                        assert elapsed_b < 0.50, f"bulk red output ignored RED_EMIT_TOTAL_BUDGET_SEC (raise_fault={raise_fault}): elapsed={elapsed_b:.3f}s"
                        assert bo_data and bo_data.endswith(bytes([10])), f"bulk red output empty or truncated: {bo_data!r}"
                        got_lines = bo_data[:-1].split(bytes([10]))
                        assert 1 <= len(got_lines) < 20 and got_lines == want_20[:len(got_lines)], f"bulk red output not bounded prefix (raise_fault={raise_fault}): n={len(got_lines)} lines={got_lines!r}"
                        if raise_fault:
                            assert rc_b == 2 and be_data == b"PRECHECK FAULT GIT after-reds boom" + bytes([10]), f"bulk red budget failed to preserve rc=2 FAULT: rc={rc_b} err={be_data!r}"
                        else:
                            assert rc_b == 1 and be_data == b"", f"bulk red budget failed to preserve rc=1: rc={rc_b} err={be_data!r}"
                    finally:
                        os.close(rb_o); os.close(rb_e)
                        if wb_o is not None:
                            os.close(wb_o)
                        if wb_e is not None:
                            os.close(wb_e)
            finally:
                g["STDOUT_WRITE_TIMEOUT_SEC"] = orig_out_timeout
                g["RED_EMIT_TOTAL_BUDGET_SEC"] = orig_red_budget
                g["check"] = orig_check
                g["_raw_write_once"] = orig_raw_w11
                g["open_std_fd"] = orig_open_std
                os.close(r_st); os.close(r_ste)
                if w_st is not None:
                    os.close(w_st)
                if w_ste is not None:
                    os.close(w_ste)
        _run_forked_probe('11b_steady_red_lines', _probe_fn_11b_steady_red_lines)
    finally:
        g["GIT_TIMEOUT_SEC"], g["git_argv"] = orig_timeout, orig_argv
        if not _finish_probe_cleanup(None):
            raise SystemExit(125)
"""
    probe_ids = ('00a_ref_case_symlink', '00b_ref_lstat_open_err', '00c_old_head_single_hop', '00d_nonstd_head_symlink', '00e_probe_supervisor', '01_git_timeout', '02_cf_query_timeout', '03_cf_stderr_trickle', '04_cf_close_wait', '05a_r64_forward_stderr_blocking', '05_full_stderr_pipe', '06_sigterm_cleanup', '07_blocking_pipe_sigalrm', '07b_r85_sigalrm_blocked_pending', '08_cli_fault_full_stderr', '09a_sigterm_popen_race', '09b_sigterm_waitpid_lock', '09c_sigterm_timeout_cleanup', '09d_dstate_wait_bound', '09e1_r101_spawn_startup_timeout', '09e2_r102_spawn_startup_sigterm', '09e_spawn_startup_bounds', '10a_nonzero_git_bg', '10b_nonzero_cf_bg', '10c_ok128_bg', '10d_cf_stdin_blk', '11a_pipe_buf_atomic', '11c_pollout_page_slot', '11d_stderr_leading_lf', '12a_prereap_killpg', '12b_repeat_itimer', '12c_nonblock_eagain', '12d_cf_close_flood', '13a_sigchld_echild', '13b_bounded_stdout_hdr', '13c_open_reg_toctou', '13d_no_sigalrm_full_stderr', '13e_setitimer_pkill_fallback', '13g_both_refused', '13g2_r106_cross_thread_pkill', '13g3a_r113_os_kill_fallback', '13g3b_r113_watchdog_dual_fail', '13g4_r114_active_proc_no_wd', '13f_pack_refs_race', '11b_steady_red_lines')
    probe_done = {}
    probe_started = set()
    cleanup_confirmed = False
    cleanup_failed_detail = None
    with tempfile.TemporaryDirectory(prefix="precheck-probe-") as _probe_dir:
        probe_log = os.path.join(_probe_dir, "probe.jsonl")
        probe_script = os.path.join(_probe_dir, "probe.py")
        with open(probe_script, "w", encoding="utf-8") as _psf:
            _psf.write(case_probe)
        got_case = run(probe_script, [script, r, repo.linked_wt, green, repo.head_nonstd_symlink, probe_log, os.path.abspath(__file__)],
                       timeout=180, grace_sec=6.0)
        probe_done, cleanup_confirmed, cleanup_failed_detail = _read_combined_probe_log(
            probe_log, probe_ids, started_out=probe_started,
        )
        if (got_case[0] != 0
                or getattr(got_case, "timed_out", False)
                or getattr(got_case, "capture_fault", None)):
            cleanup_confirmed = False
    results.append(_eval_combined_probe_runner(got_case, cleanup_confirmed, cleanup_failed_detail))
    for _pid in probe_ids:
        _cname = "探针:" + _pid
        if _pid in probe_done:
            _st, _dt = probe_done[_pid]
            results.append(_probe_result_entry(_cname, _st, _dt))
        elif _pid in probe_started:
            results.append((_cname, False, (125, b"", "子探针已开始但未记录终态".encode("utf-8")), "FAULT"))
        else:
            results.append((_cname, False, (125, b"", "子探针未执行".encode("utf-8")), "SKIP"))
    expect_green("R57 精确大小写松散引用 refs/heads/Release 正常放行",
                 run(script, [r, base, "refs/heads/Release", "proof/x"]), green)
    expect_green("R61 真实 Git：标准 refs/... 符号链接引用 refs/tags/SymValidRefs 正常放行",
                 run(script, [r, base, "refs/tags/SymValidRefs", "proof/x"]), green)
    expect_green("R61 真实 Git：commondir 末尾含连续 CR/LF 的链接工作树正常放行",
                 run(script, [repo.linked_wt_crlf, base, "refs/heads/Release", "proof/x"]), green)
    expect("R60 真实 Git：非标准相对符号链接 refs/tags/SymRelOid 直接闭环报 GIT",
           run(script, [r, base, "refs/tags/SymRelOid", "proof/x"]), 2, {"GIT"})
    expect("R60 真实 Git：以 refs/ 开头但非法引用名符号链接 refs/tags/SymLockOid 闭环报 GIT",
           run(script, [r, base, "refs/tags/SymLockOid", "proof/x"]), 2, {"GIT"})
    expect("R60 真实 Git：含双斜杠符号链接 refs/tags/SymSlash 闭环报 GIT",
           run(script, [r, base, "refs/tags/SymSlash", "proof/x"]), 2, {"GIT"})
    expect("R60 真实 Git：以 refs/ 开头但非法引用名符号链接 refs/tags/SymLockBad 闭环报 GIT",
           run(script, [r, base, "refs/tags/SymLockBad", "proof/x"]), 2, {"GIT"})
    expect("R61 真实 Git：含符号链接中间目录 refs/tags/sym-dir/Release 闭环报 GIT",
           run(script, [r, base, "refs/tags/sym-dir/Release", "proof/x"]), 2, {"GIT"})
    expect("R62 真实 Git：打包引用路径经过符号链接中间目录 refs/tags/sym-dir-packed/packed-only 闭环报 GIT",
           run(script, [repo.packed_under_sym_dir, base, "refs/tags/sym-dir-packed/packed-only", "proof/x"]), 2, {"GIT"})
    expect("R62 真实 Git：非标准符号链接 HEAD（指向本地 OID 文件）报 GIT 而非当作分离 HEAD 放行",
           run(script, [repo.head_nonstd_symlink, base, "HEAD", "proof/x"]), 2, {"GIT"})
    expect("R62 真实 Git：FIFO 松散引用在调用 Git 前即拒并报 GIT 不阻塞",
           run(script, [repo.fifo_ref_repo, base, "refs/tags/fifo-ref", "proof/x"], timeout=3), 2, {"GIT"})
    expect_green("R63 真实 Git：HEAD 指向 FIFO 引用时传入完整提交 OID 探测仓库不递归且不阻塞",
                 run(script, [repo.head_to_fifo_repo, base, green, "proof/x"], timeout=3), green)
    expect("R63 真实 Git：HEAD 指向 FIFO 引用时解析 HEAD 在核验阶段即报 GIT 不阻塞",
           run(script, [repo.head_to_fifo_repo, base, "HEAD", "proof/x"], timeout=3), 2, {"GIT"})
    expect_green("R63 旧版 Git 2.38：HEAD 指向 FIFO 引用时传入完整提交 OID 不阻塞",
                 run(script, [repo.head_to_fifo_repo, base, green, "proof/x"], env=repo.git_238, timeout=3), green)
    expect("R63 旧版 Git 2.38：HEAD 指向 FIFO 引用时解析 HEAD 不先递归 symbolic-ref 报 GIT 不阻塞",
           run(script, [repo.head_to_fifo_repo, base, "HEAD", "proof/x"], env=repo.git_238, timeout=3), 2, {"GIT"})
    expect("R62 真实 Git：FIFO commondir 在打开前即拒并报 GIT 不阻塞",
           run(script, [repo.fifo_commondir_wt, base, "refs/heads/Release", "proof/x"], timeout=3), 2, {"GIT"})
    expect("R62 真实 Git：FIFO HEAD 在调用 Git 前即拒并报 GIT 不阻塞",
           run(script, [repo.fifo_head_repo, base, "HEAD", "proof/x"], timeout=3), 2, {"GIT"})
    expect("R62 真实 Git：FIFO packed-refs 在调用 Git 前即拒并报 GIT 不阻塞",
           run(script, [repo.fifo_packed_repo, base, "refs/heads/Release", "proof/x"], timeout=3), 2, {"GIT"})
    expect("R61 真实 Git：悬空文件系统符号链接 refs/tags/dangling-symlink 报 GIT 而非 BAD_REV",
           run(script, [r, base, "refs/tags/dangling-symlink", "proof/x"]), 2, {"GIT"})
    expect("R61 真实 Git：空命名空间目录 refs/tags/empty-ns-dir 仍报 BAD_REV 而非 GIT",
           run(script, [r, base, "refs/tags/empty-ns-dir", "proof/x"]), 2, {"BAD_REV"})
    got = run(script, [repo.sha256_repo, repo.sha256_base, repo.sha256_head, "proof/x"])
    expect("R42 SHA-256 仓库接受完整 64 位提交 OID 并核验非空受管树与 blob", got, 0, set(),
           len(repo.sha256_head) == 64 and
           got[1] == b"PRECHECK GREEN OK %s role=proof\n" % repo.sha256_head.encode())
    expect("R42 SHA-256 仓库拒绝 40 位前缀缩写并报 BAD_REV 而非 GIT",
           run(script, [repo.sha256_repo, repo.sha256_base, repo.sha256_head[:40], "main"]), 2, {"BAD_REV"})
    expect("R42 40 位哈希仓库拒绝 64 位对象名并报 BAD_REV",
           run(script, [r, base, "0" * 64, "proof/x"]), 2, {"BAD_REV"})
    expect("R39 非法引用名 refs/heads/foo.lock 报 BAD_REV 而非 GIT",
           run(script, [r, base, "refs/heads/foo.lock", "proof/x"]), 2, {"BAD_REV"})
    expect("R39 非法引用名 refs/heads/foo/ 报 BAD_REV 而非 GIT",
           run(script, [r, base, "refs/heads/foo/", "proof/x"]), 2, {"BAD_REV"})
    expect("R38 分离 HEAD 指向缺失对象报 GIT 而非 BAD_REV",
           run(script, [repo.dangling_detached, base, "HEAD", "proof/x"]), 2, {"GIT"})
    got = run(script, [repo.head_tag_branch, base, "HEAD", "proof/x"])
    expect("R31 分支 HEAD 不受 refs/tags/HEAD 劫持", got, 0, set(),
           got[1] == b"PRECHECK GREEN OK %s role=proof\n" % green.encode())
    got = run(script, [repo.head_tag_detached, base, "HEAD", "proof/x"])
    expect("R31 分离 HEAD 不受 refs/tags/HEAD 劫持", got, 0, set(),
           got[1] == b"PRECHECK GREEN OK %s role=proof\n" % green.encode())
    expect("R31 未出生 HEAD 不回退到 refs/tags/HEAD",
           run(script, [repo.head_tag_unborn, base, "HEAD", "proof/x"]), 2, {"BAD_REV"})
    expect("R32 缺失完整 SHA 遇同名分支报 BAD_REV",
           run(script, [r, base, repo.missing_sha, "proof/x"]), 2, {"BAD_REV"})
    expect_green("R32 同名完整 SHA 的分支用 refs/ 完整引用可用",
                 run(script, [r, base, "refs/heads/" + repo.missing_sha, "proof/x"]), green)
    expect("R32 根树非受管目录条目指向 blob 报 TREE_FORM",
           run(script, [r, base, repo.bad_root_dir, "proof/x"]), 1, {"TREE_FORM"})
    results.append(("R30 输出协议核验拒绝残缺、混排、空红行或重复故障记录",
                    codes(1, b"PRECHECK RED PATH_SCOPE x msg\nPRECHECK BROKEN\n", b"") is None and
                    codes(1, b"PRECHECK RED PATH_SCOPE x msg\nPRECHECK GREEN OK " + green.encode() +
                          b" role=proof\n", b"") is None and
                    codes(1, b"", b"") is None and
                    codes(1, b"", b"Traceback (most recent call last):\nRuntimeError: boom\n") is None and
                    codes(0, b"PRECHECK RED PATH_SCOPE x msg\n", b"") is None and
                    codes(2, b"", b"PRECHECK FAULT\n") is None and
                    codes(2, b"", b"PRECHECK FAULT GIT a m\nPRECHECK FAULT GIT a m\n") is None and
                    codes(2, b"PRECHECK RED MODE x m\n", b"PRECHECK FAULT BASE_FORM y m\n") == ({"MODE"}, "BASE_FORM") and
                    codes(2, b"PRECHECK RED BASE_FORM x m\n", b"PRECHECK FAULT MODE y m\n") == ({"BASE_FORM"}, "MODE") and
                    codes(2, b"PRECHECK RED BASE_FORM x m\n", b"PRECHECK FAULT MODE y m\n") != _expect_codes(2, ({"MODE"}, "BASE_FORM")) and
                    codes(1, b"PRECHECK RED PATH_GRAMMAR foo\\bar msg\n", b"") is None and
                    codes(2, b"", b"PRECHECK FAULT BASE_FORM foo\\.git msg\n") is None and
                    codes(1, b"PRECHECK RED PATH_GRAMMAR \\x41 msg\n", b"") is None and
                    codes(1, b"PRECHECK RED PATH_GRAMMAR \\x5C msg\n", b"") is None and
                    codes(1, b"PRECHECK RED PATH_GRAMMAR x \xff\n", b"") is None and
                    codes(2, b"", b"PRECHECK FAULT GIT x \xff\n") is None and
                    codes(1, b"PRECHECK RED PATH_GRAMMAR x a\x00b\n", b"") is None and
                    codes(1, b"PRECHECK RED PATH_GRAMMAR A\\x20B\\x5cC msg\n", b"") == ({"PATH_GRAMMAR"}, None) and
                    codes(2, b"", b"PRECHECK FAULT BASE_FORM foo\\x5c.git msg\n") == (set(), "BASE_FORM"), None))
    wrong = heads["目录条目指向内容恰似树的 blob"]
    expect("R4 超限 blob 冒充目录：只读元数据", run(script, [r, base, wrong, "proof/x"], env=repo.blob_metadata),
           1, {"TREE_FORM", "EMPTY_TREE"})
    for label, limit, value, wrapper in (
        ("单树字节", "MAX_TREE_BYTES", repo.root_size - 1, "no-tree-body"),
        ("累计树字节", "MAX_TOTAL_TREE_BYTES", repo.root_size, "root-only"),
        ("树条目", "MAX_TREE_ENTRIES", 1, "root-only"),
        ("累计路径字节", "MAX_TOTAL_PATH_BYTES", 1, "root-only"),
    ):
        harness = ("import runpy, sys; main = runpy.run_path(sys.argv[1])['main']; "
                   "main.__globals__[%r] = %r; raise SystemExit(main(sys.argv[1:]))" % (limit, value))
        got = run(script, argv, env=repo.wrapped[wrapper], py=("-c", harness))
        expect("R4 %s超限退 2" % label, got, 2, {"TREE_LIMIT"}, label.encode() in got[2])
    budget = ("import runpy, sys; main = runpy.run_path(sys.argv[1])['main']; "
              "main.__globals__['MAX_TREE_ENTRIES'] = 200; raise SystemExit(main(sys.argv[1:]))")
    expect_green("R15 超过半额的树同时作为基线和候选：各用一份预算",
                 run(script, [r, repo.budget_base, repo.budget_head, "infra/x"], py=("-c", budget)),
                 repo.budget_head, role="infra")
    expect("仓库不存在", run(script, [r + b"/nope", base, green, "proof/x"]), 2, {"GIT"})
    rd, wr = os.pipe()
    os.close(rd)
    got = run(script, [r, base, green, "proof/x"], stdout=wr, stderr=subprocess.PIPE)
    os.close(wr)
    expect("绿例遇管道断开", _repack_run(got, stdout=b""), 2, {"OUTPUT"}, b"Broken pipe" in got[2])
    rd, wr = os.pipe()
    os.close(rd)
    got = run(script, [r, base, red, "decl/x"], stdout=wr, stderr=subprocess.PIPE)
    os.close(wr)
    expect("红例遇管道断开", _repack_run(got, stdout=b""), 1, set(), allow_empty_red=True)
    import fcntl
    for label, cli_args, want_rc, want_codes in (
        ("R66 绿例遇已满阻塞 stdout 管道超时按 OUTPUT 退 2", [r, base, green, "proof/x"], 2, {"OUTPUT"}),
        ("R66 红例遇已满阻塞 stdout 管道保留退 1 不阻塞", [r, base, red, "decl/x"], 1, set()),
        ("R66 红项加故障例遇已满阻塞 stdout 管道仍到达 FAULT 退 2",
         ["--trusted-change-approved", r, base, repo.pruned_and_missing, "infra/x"], 2, {"GIT"}),
    ):
        r_out, w_out = os.pipe()
        try:
            fl = fcntl.fcntl(w_out, fcntl.F_GETFL)
            fcntl.fcntl(w_out, fcntl.F_SETFL, fl | os.O_NONBLOCK)
            try:
                while True:
                    os.write(w_out, b"o" * 4096)
            except BlockingIOError:
                pass
            fcntl.fcntl(w_out, fcntl.F_SETFL, fl)
            got = run(script, cli_args, stdout=w_out, stderr=subprocess.PIPE, timeout=4)
            still_blocking = (fcntl.fcntl(w_out, fcntl.F_GETFL) & os.O_NONBLOCK) == 0
        finally:
            os.close(r_out)
            os.close(w_out)
        expect(label, _repack_run(got, stdout=b""), want_rc, want_codes, still_blocking, allow_empty_red=(want_rc == 1))
    rd, wr = os.pipe()
    os.close(rd)
    got = run(script, [r, base, "refs/heads/no-such-branch", "proof/x"], stdout=subprocess.PIPE, stderr=wr)
    os.close(wr)
    _record_cli_result(results, "R43 show-ref 故障遇标准错误管道断开仍保持退出码 2（不落成 120）",
                       got[0] == 2 and not got[1], got, allow_empty_fault=True, allow_rcs=(120,))
    rd, wr = os.pipe()
    os.close(rd)
    got = run(script, [repo.warn_config_repo, base, green, "proof/x"], env=repo.warn_show_ref,
              stdout=subprocess.PIPE, stderr=wr)
    os.close(wr)
    _record_cli_result(results, "R46 绿例遇标准错误管道断开且 Git 输出警告时仍返回退出码 0 与绿行",
                       got[0] == 0 and got[1] == b"PRECHECK GREEN OK %s role=proof\n" % green.encode(),
                       got, allow_empty_fault=True, allow_rcs=(120,))
    close_in_err = "import os, sys; os.close(0); os.close(2); os.execv(sys.executable, [sys.executable, '-I', *sys.argv[1:]])"
    got_closed = run(script, [repo.warn_config_repo, base, green, "proof/x"],
                     env=repo.warn_show_ref, py=("-c", close_in_err),
                     stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
    # 实测 fd 2 启动关闭后被复用为可写管道时，forward_stderr 绝不得向 fd 2 写出任何 Git 警告字节（直接验杀 R47）。
    r47_canary = (
        "import fcntl, os, runpy, sys\n"
        "mark = sys.argv[1]\n"
        "os.close(0); os.close(2)\n"
        "m = runpy.run_path(sys.argv[2])\n"
        "g = m['main'].__globals__\n"
        "orig_check = g['check']\n"
        "def _wrapped_check(*a, **kw):\n"
        "    rc_p, wc_p = os.pipe()\n"
        "    if rc_p <= 2:\n"
        "        rc_hi = fcntl.fcntl(rc_p, fcntl.F_DUPFD_CLOEXEC, 3)\n"
        "        os.close(rc_p)\n"
        "        rc_p = rc_hi\n"
        "    if wc_p != 2:\n"
        "        os.dup2(wc_p, 2)\n"
        "        os.close(wc_p)\n"
        "    try:\n"
        "        return orig_check(*a, **kw)\n"
        "    finally:\n"
        "        try:\n"
        "            os.close(2)\n"
        "            leaked = os.read(rc_p, 4096)\n"
        "            os.close(rc_p)\n"
        "            payload = b'LEAKED:' + leaked if leaked else b'CLEAN\\n'\n"
        "            fd_m = os.open(mark, os.O_WRONLY | os.O_CREAT | os.O_TRUNC | os.O_NOFOLLOW, 0o600)\n"
        "            try:\n"
        "                pos = 0\n"
        "                while pos < len(payload):\n"
        "                    pos += os.write(fd_m, payload[pos:])\n"
        "            finally:\n"
        "                os.close(fd_m)\n"
        "        except BaseException:\n"
        "            os._exit(125)\n"
        "g['check'] = _wrapped_check\n"
        "raise SystemExit(m['main'](sys.argv[2:]))\n"
    )
    with tempfile.TemporaryDirectory(prefix="precheck-r47-") as _r47_dir:
        r47_mark = os.path.join(_r47_dir, "r47.mark")
        got_r47_c = run(r47_mark, [script, repo.warn_config_repo, base, green, "proof/x"],
                        env=repo.warn_show_ref, py=("-c", r47_canary),
                        stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
        r47_status = _read_private_marker(r47_mark)
    r47_green = b"PRECHECK GREEN OK %s role=proof\n" % green.encode()
    results.append(_combine_r47_results(
        "R47 标准输入与标准错误均关闭时 Git 警告不写入复用的 fd 2 管道（绿例仍退 0）",
        got_closed, got_r47_c, r47_status, r47_green,
    ))
    close_stdout = "import os, sys; os.close(1); os.execv(sys.executable, [sys.executable, '-I', *sys.argv[1:]])"
    got = run(script, [r, base, green, "proof/x"], env=RUN_ENV, py=("-c", close_stdout),
              stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
    expect("绿例遇标准输出关闭", _repack_run(got, stdout=b""), 2, {"OUTPUT"},
           b"Bad file descriptor" in got[2])
    ascii_env = {"PATH": RUN_ENV["PATH"], "LC_ALL": "C"}
    got = run(script, [r, base, green, "proof/x"], env=ascii_env, py=("-X", "utf8=0"))
    expect("ASCII locale 绿行", got, 0, set(),
           got[1] == b"PRECHECK GREEN OK %s role=proof\n" % green.encode("ascii"))
    got = run(script, [r, base, red, "decl/x"], env=ascii_env, py=("-X", "utf8=0"))
    expect("ASCII locale 红行", got, 1, {"PATH_SCOPE"}, "decl 角色不得改此路径".encode("utf-8") in got[1])
    got = run(script, [r, base, heads["含换行路径"], "proof/x"])
    expect("红行里换行被转义", got, 1, {"PATH_GRAMMAR"}, got[1].count(b"\n") == 1 and b"A\\x0aB" in got[1],
           allow_unescaped_red_obj=F + b"Chan/Thm/A\nB.lean")
    return results


_SKIP_SENTINEL = "子探针未执行".encode("utf-8")


def _classify_results(results):
    """将用例结果四分：有效协议或断言不符 failed_names、超时 timeout_names（rc=124）、进程崩溃/无有效协议记录/信号终止/运行器故障 fault_names、未执行 skipped_names。"""
    failed_names, timeout_names, fault_names, skipped_names = [], [], [], []
    for entry in results:
        name, ok, got = entry[0], entry[1], entry[2]
        kind = entry[3] if len(entry) >= 4 else None
        if ok:
            continue
        if kind == "TIMEOUT":
            timeout_names.append(name)
            failed_names.append(name)
            continue
        if kind == "SKIP":
            skipped_names.append(name)
            continue
        if kind == "FAULT":
            fault_names.append(name)
            continue
        if kind == "FAIL":
            failed_names.append(name)
            continue
        if kind is not None:
            fault_names.append(name)
            continue
        rc_val = got[0] if got is not None else None
        if getattr(got, "timed_out", False):
            timeout_names.append(name)
            failed_names.append(name)
        elif rc_val is not None and rc_val < 0:
            fault_names.append(name)
        elif rc_val == 125:
            if name.startswith("探针:") and got[2] == _SKIP_SENTINEL:
                skipped_names.append(name)
            else:
                fault_names.append(name)
        elif got is not None and not name.startswith("探针:") and not _is_valid_cli_protocol(got):
            fault_names.append(name)
        else:
            failed_names.append(name)
    return failed_names, timeout_names, fault_names, skipped_names


def evaluate_mutant_result(expected_cases, allowed_timeouts, failed_names, timeout_names,
                           fault_names=(), skipped_names=()):
    """按预期目标用例、允许超时、进程故障与未执行集合裁定弱化结果：任何信号终止、异常退出、无协议崩溃、未执行或无关超时均单列为自测故障，绝不计为已检出。"""
    failed_set = set(failed_names)
    allowed_set = set(allowed_timeouts)
    if fault_names:
        return "FAULT", "测试进程异常终止或故障：%s" % "、".join(fault_names)
    if skipped_names:
        return "FAULT", "存在未执行探针：%s" % "、".join(skipped_names)
    unexpected_timeouts = [t for t in timeout_names if t not in allowed_set]
    if unexpected_timeouts:
        return "FAULT", "无关或未声明用例超时：%s" % "、".join(unexpected_timeouts)
    missed = [c for c in expected_cases if c not in failed_set]
    if missed:
        return "SURVIVED", "预期目标用例未失败：%s" % "、".join(missed)
    return "KILLED", "目标用例 %d/%d 已检出" % (len(expected_cases), len(expected_cases))


def _verify_mutant_evaluator():
    mutant_names = [m[0] for m in MUTANTS]
    if len(set(mutant_names)) != len(mutant_names) or set(MUTANT_TARGETS) != set(mutant_names):
        return False
    for exp, allowed_to in MUTANT_TARGETS.values():
        if not exp or not all(isinstance(c, str) and c for c in exp):
            return False
        if not all(isinstance(c, str) and c for c in allowed_to):
            return False
    sigkill_cls = _classify_results([("c1", False, (-9, b"", b""))])
    probe_fault_cls = _classify_results([("探针:13a_sigchld_echild", False, (125, b"", b"_ProbeFault: killed by unexpected signal -9"))])
    skip_cls = _classify_results([("探针:c1", False, (125, b"", _SKIP_SENTINEL))])
    runner_cls = _classify_results([("探针:runner", False, (125, b"", b"runner timeout"))])
    # 普通 CLI 用例回归：无 PRECHECK 记录的退出 1、带 Traceback 的退出 1、未声明的异常退出 120 均判 FAULT；有效协议输出不符与显式例外退出码才判 FAIL/KILLED。
    cli_norec_cls = _classify_results([("c1", False, (1, b"", b""))])
    cli_tb_cls = _classify_results([("c1", False, (1, b"", b"Traceback (most recent call last):\nRuntimeError: boom\n"))])
    cli_120_cls = _classify_results([("c1", False, (120, b"", b""))])
    cli_red_cls = _classify_results([("c1", False, (1, b"PRECHECK RED PATH_SCOPE x bad\n", b""))])
    cli_green_cls = _classify_results([("c1", False, (0, b"PRECHECK GREEN OK " + b"0" * 40 + b" role=proof\n", b""))])
    cli_fault_cls = _classify_results([("c1", False, (2, b"", b"PRECHECK FAULT GIT x boom\n"))])
    rec_norec, rec_120_ok, rec_red, rec_red_tb, rec_fake124, rec_real_to, rec_internal = [], [], [], [], [], [], []
    _record_cli_result(rec_norec, "c1", False, (1, b"", b""))
    _record_cli_result(rec_120_ok, "c1", False, (120, b"", b""), allow_rcs=(120,))
    _record_cli_result(rec_red, "c1", False, (1, b"PRECHECK RED PATH_SCOPE x bad\n", b""))
    # 非预期 PRECHECK FAULT INTERNAL（未捕获 Python 异常被 main() 兜底转换）必须归为 FAULT，绝不得在弱化测试中计为 KILLED。
    _record_cli_result(rec_internal, "c1", False, (2, b"", b"PRECHECK FAULT INTERNAL - RuntimeError\n"))
    # 正确红行后因未捕获异常崩溃退 1（stderr 含 Traceback）：即使 ok=True 也必须记为 FAULT，绝不判 PASS 或 KILLED。
    _record_cli_result(rec_red_tb, "c1", True, (1, b"PRECHECK RED PATH_SCOPE x bad\n",
                                                b"Traceback (most recent call last):\nRuntimeError: boom\n"))
    # 子进程自行退出 124（未触发监督器 TimeoutExpired）必须判 FAULT，即使在允许超时名单里也不得判 KILLED；真实超时才判 TIMEOUT。
    _record_cli_result(rec_fake124, "c1", False, _RunResult(124, b"", b"", timed_out=False))
    _record_cli_result(rec_real_to, "c1", False, _RunResult(124, b"", b"", timed_out=True))
    # 组合探针未知终态与未知结果类别一律归为 FAULT，仅显式 FAIL 归为断言失败；allow_rcs 不得绕过退出码 0/1/2 的协议校验。
    probe_unk = [_probe_result_entry("探针:c1", "UNKNOWN_STATE", "corrupt")]
    probe_fail = [_probe_result_entry("探针:c1", "FAIL", "assertion failed")]
    probe_weird_kind = [("探针:c1", False, (1, b"", b"corrupt"), "WEIRD_KIND")]
    rec_rc0_empty, rec_rc2_closed, rec_rc2_badout = [], [], []
    _record_cli_result(rec_rc0_empty, "c1", False, (0, b"", b""), allow_empty_fault=True, allow_rcs=(0,))
    _record_cli_result(rec_rc2_closed, "c1", False, (2, b"", b""), allow_empty_fault=True)
    _record_cli_result(rec_rc2_badout, "c1", False, (2, b"garbage\n", b""), allow_empty_fault=True)
    # R47 两次运行分别分类后按 FAULT > TIMEOUT > FAIL > PASS 汇总：首次退 2 + 二次被信号终止/超时绝不被首次 FAIL 掩盖。
    r47_gline = b"PRECHECK GREEN OK " + b"0" * 40 + b" role=proof\n"
    r47_fail_then_sig = [_combine_r47_results("c1", _RunResult(2, b"", b""), _RunResult(-9, b"", b""), b"", r47_gline)]
    r47_fail_then_to = [_combine_r47_results("c1", _RunResult(2, b"", b""), _RunResult(124, b"", b"", timed_out=True), b"", r47_gline)]
    r47_pass_then_leak = [_combine_r47_results("c1", _RunResult(0, r47_gline, b""), _RunResult(0, r47_gline, b""), b"LEAKED:warn\n", r47_gline)]
    r47_both_ok = [_combine_r47_results("c1", _RunResult(0, r47_gline, b""), _RunResult(0, r47_gline, b""), b"CLEAN\n", r47_gline)]
    r47_cap_err = [_combine_r47_results("c1", _RunResult(0, r47_gline, b"", capture_fault="io"), _RunResult(0, r47_gline, b""), b"CLEAN\n", r47_gline)]
    # 组合探针日志重复终态（如先 FAULT 再 PASS）或未知 ID 均须判日志与该探针 FAULT，绝不静默覆盖为 PASS。
    dup_done, dup_cl, dup_err = _parse_combined_probe_log([
        json.dumps(["START", "p1", ""]),
        json.dumps(["FAULT", "p1", "boom"]),
        json.dumps(["PASS", "p1", ""]),
        json.dumps(["CLEANUP_DONE", "", ""]),
    ], ("p1",))
    dup_runner = _eval_combined_probe_runner(_RunResult(0, b"", b""), dup_cl, dup_err)
    unk_done, unk_cl, unk_err = _parse_combined_probe_log([
        json.dumps(["PASS", "rogue", ""]),
        json.dumps(["CLEANUP_DONE", "", ""]),
    ], ("p1",))
    unk_runner = _eval_combined_probe_runner(_RunResult(0, b"", b""), unk_cl, unk_err)
    ok_done, ok_cl, ok_err = _parse_combined_probe_log([
        json.dumps(["START", "p1", ""]),
        json.dumps(["PASS", "p1", ""]),
        json.dumps(["CLEANUP_DONE", "", ""]),
    ], ("p1",))
    ok_runner = _eval_combined_probe_runner(_RunResult(0, b"", b""), ok_cl, ok_err)
    # 组合探针运行器必须核验完整 stderr 协议摘要（含超出 64 KiB 上限的 PRECHECK FAULT/畸形行）与意外 stdout。
    runner_past64_fault = _eval_combined_probe_runner(_RunResult(0, b"", b"", err_proto=(70000, 1, "GIT", False)), ok_cl, ok_err)
    runner_past64_bad = _eval_combined_probe_runner(_RunResult(0, b"", b"", err_proto=(70000, 0, None, True)), ok_cl, ok_err)
    runner_err_fault = _eval_combined_probe_runner(_RunResult(0, b"", b"PRECHECK FAULT GIT x late\n"), ok_cl, ok_err)
    runner_out_leak = _eval_combined_probe_runner(_RunResult(0, b"unexpected\n", b""), ok_cl, ok_err)
    # 裸反斜杠对象名与非法 UTF-8 说明必须归 FAULT。
    bad_bs_rec, bad_utf8_rec = [], []
    _record_cli_result(bad_bs_rec, "c1", False, (1, b"PRECHECK RED PATH_GRAMMAR foo\\bar msg\n", b""))
    _record_cli_result(bad_utf8_rec, "c1", False, (1, b"PRECHECK RED PATH_GRAMMAR x \xff\n", b""))
    # 提前出现的 CLEANUP_DONE、CLEANUP_DONE 后置记录以及 CLEANUP_FAILED 后追写 CLEANUP_DONE 一律判 FAULT。
    early_done, early_cl, early_err = _parse_combined_probe_log([
        json.dumps(["START", "p1", ""]),
        json.dumps(["PASS", "p1", ""]),
        json.dumps(["CLEANUP_DONE", "", ""]),
        json.dumps(["START", "p2", ""]),
        json.dumps(["PASS", "p2", ""]),
    ], ("p1", "p2"))
    early_runner = _eval_combined_probe_runner(_RunResult(0, b"", b""), early_cl, early_err)
    after_done, after_cl, after_err = _parse_combined_probe_log([
        json.dumps(["START", "p1", ""]),
        json.dumps(["PASS", "p1", ""]),
        json.dumps(["CLEANUP_DONE", "", ""]),
        json.dumps(["START", "p1", ""]),
    ], ("p1",))
    after_runner = _eval_combined_probe_runner(_RunResult(0, b"", b""), after_cl, after_err)
    ftd_done, ftd_cl, ftd_err = _parse_combined_probe_log([
        json.dumps(["START", "p1", ""]),
        json.dumps(["PASS", "p1", ""]),
        json.dumps(["CLEANUP_FAILED", "", "leaked"]),
        json.dumps(["CLEANUP_DONE", "", ""]),
    ], ("p1",))
    ftd_runner = _eval_combined_probe_runner(_RunResult(0, b"", b""), ftd_cl, ftd_err)
    # 组合探针日志字段契约：非字符串 detail、未知终态 kind、CLEANUP_DONE/CLEANUP_FAILED/START 附带非法字段一律判 FAULT。
    nonstr_done, nonstr_cl, nonstr_err = _parse_combined_probe_log([
        json.dumps(["START", "p1", ""]),
        json.dumps(["FAIL", "p1", None]),
        json.dumps(["CLEANUP_DONE", "", ""]),
    ], ("p1",))
    nonstr_runner = _eval_combined_probe_runner(_RunResult(0, b"", b""), nonstr_cl, nonstr_err)
    intdet_done, intdet_cl, intdet_err = _parse_combined_probe_log([
        json.dumps(["START", "p1", ""]),
        json.dumps(["PASS", "p1", 123]),
        json.dumps(["CLEANUP_DONE", "", ""]),
    ], ("p1",))
    intdet_runner = _eval_combined_probe_runner(_RunResult(0, b"", b""), intdet_cl, intdet_err)
    badcd_done, badcd_cl, badcd_err = _parse_combined_probe_log([
        json.dumps(["START", "p1", ""]),
        json.dumps(["PASS", "p1", ""]),
        json.dumps(["CLEANUP_DONE", "p1", "extra"]),
    ], ("p1",))
    badcd_runner = _eval_combined_probe_runner(_RunResult(0, b"", b""), badcd_cl, badcd_err)
    badcf_done, badcf_cl, badcf_err = _parse_combined_probe_log([
        json.dumps(["START", "p1", ""]),
        json.dumps(["PASS", "p1", ""]),
        json.dumps(["CLEANUP_FAILED", "p1", "leaked"]),
    ], ("p1",))
    badcf_runner = _eval_combined_probe_runner(_RunResult(0, b"", b""), badcf_cl, badcf_err)
    badst_done, badst_cl, badst_err = _parse_combined_probe_log([
        json.dumps(["START", "p1", "extra"]),
        json.dumps(["PASS", "p1", ""]),
        json.dumps(["CLEANUP_DONE", "", ""]),
    ], ("p1",))
    badst_runner = _eval_combined_probe_runner(_RunResult(0, b"", b""), badst_cl, badst_err)
    badkd_done, badkd_cl, badkd_err = _parse_combined_probe_log([
        json.dumps(["START", "p1", ""]),
        json.dumps(["WEIRD", "p1", ""]),
        json.dumps(["CLEANUP_DONE", "", ""]),
    ], ("p1",))
    badkd_runner = _eval_combined_probe_runner(_RunResult(0, b"", b""), badkd_cl, badkd_err)
    # 缺失 START、重复 START、先终态后 START 均须判日志与该探针 FAULT，绝不判整组通过。
    nost_done, nost_cl, nost_err = _parse_combined_probe_log([
        json.dumps(["PASS", "p1", ""]),
        json.dumps(["CLEANUP_DONE", "", ""]),
    ], ("p1",))
    nost_runner = _eval_combined_probe_runner(_RunResult(0, b"", b""), nost_cl, nost_err)
    dupst_done, dupst_cl, dupst_err = _parse_combined_probe_log([
        json.dumps(["START", "p1", ""]),
        json.dumps(["START", "p1", ""]),
        json.dumps(["PASS", "p1", ""]),
        json.dumps(["CLEANUP_DONE", "", ""]),
    ], ("p1",))
    dupst_runner = _eval_combined_probe_runner(_RunResult(0, b"", b""), dupst_cl, dupst_err)
    ordst_done, ordst_cl, ordst_err = _parse_combined_probe_log([
        json.dumps(["START", "p1", ""]),
        json.dumps(["PASS", "p1", ""]),
        json.dumps(["START", "p1", ""]),
        json.dumps(["CLEANUP_DONE", "", ""]),
    ], ("p1",))
    ordst_runner = _eval_combined_probe_runner(_RunResult(0, b"", b""), ordst_cl, ordst_err)
    # 外层断言脚本 SELFTEST_PASS 与 SELFTEST_FAIL: 必须完整且严格互斥，任何矛盾或多余输出均归 FAULT。
    as_recs = []
    _record_assert_script_result(as_recs, "p_ok", (0, b"SELFTEST_PASS\n", b""))
    _record_assert_script_result(as_recs, "p_fail_err", (0, b"SELFTEST_PASS\n", b"SELFTEST_FAIL: boom\n"))
    _record_assert_script_result(as_recs, "p_stray_err", (0, b"SELFTEST_PASS\n", b"stray\n"))
    _record_assert_script_result(as_recs, "f_ok", (10, b"", b"SELFTEST_FAIL: boom\n"))
    _record_assert_script_result(as_recs, "f_pass_out", (10, b"SELFTEST_PASS\n", b"SELFTEST_FAIL: boom\n"))
    _record_assert_script_result(as_recs, "f_stray_out", (10, b"extra\n", b"SELFTEST_FAIL: boom\n"))
    _record_assert_script_result(as_recs, "f_mixed_err", (10, b"", b"noise\nSELFTEST_FAIL: boom\n"))
    _record_assert_script_result(as_recs, "f_bad_utf8", (10, b"", b"SELFTEST_FAIL: \xff\n"))
    _record_assert_script_result(as_recs, "f_trunc_err", _RunResult(10, b"", b"SELFTEST_FAIL: boom\n", err_proto=(70000, 0, None, False)))
    _record_assert_script_result(as_recs, "p_trunc_err", _RunResult(0, b"SELFTEST_PASS\n", b"", err_proto=(70000, 0, None, False)))
    as_map = {e[0]: (e[1], e[3]) for e in as_recs}
    # allow_unescaped_red_obj 仅放行已知单个对象名内部的未转义换行且拒绝额外记录、其他对象与不良 stderr。
    _nl_obj = F + b"Chan/Thm/A\nB.lean"
    nl_valid, nl_extra, nl_other, nl_trunc, nl_bad_err = [], [], [], [], []
    _record_cli_result(nl_valid, "c1", False, (1, b"PRECHECK RED PATH_GRAMMAR " + _nl_obj + b" bad\n", b""), allow_unescaped_red_obj=_nl_obj)
    _record_cli_result(nl_extra, "c1", False, (1, b"PRECHECK RED PATH_GRAMMAR " + _nl_obj + b" bad\nEXTRA\n", b""), allow_unescaped_red_obj=_nl_obj)
    _record_cli_result(nl_other, "c1", False, (1, b"PRECHECK RED PATH_GRAMMAR formal_math/X\nY.lean bad\n", b""), allow_unescaped_red_obj=_nl_obj)
    _record_cli_result(nl_trunc, "c1", False, (1, b"PRECHECK ", b""), allow_unescaped_red_obj=_nl_obj)
    _record_cli_result(nl_bad_err, "c1", False, (1, b"PRECHECK RED PATH_GRAMMAR " + _nl_obj + b" bad\n", b"PRECHECK FAULT GIT x wrong\n"), allow_unescaped_red_obj=_nl_obj)
    # TIMEOUT 结果同样先核验已捕获 stdout/stderr 协议：错位 PRECHECK FAULT、终端 GREEN 或 stderr PRECHECK FAULT 挂起必须归 FAULT，仅合法 RED 挂起保留 TIMEOUT。
    to_fault_out, to_fault_err, to_valid_red = [], [], []
    _record_cli_result(to_fault_out, "c1", False, _RunResult(124, b"PRECHECK FAULT GIT x wrong\n", b"", timed_out=True))
    _record_cli_result(to_fault_err, "c1", False, _RunResult(124, b"", b"PRECHECK FAULT GIT x wrong\n", timed_out=True))
    _record_cli_result(to_valid_red, "c1", False, _RunResult(124, b"PRECHECK RED PATH_SCOPE x bad\n", b"", timed_out=True))
    checks = [
        runner_past64_fault[3] == "FAULT" and runner_past64_fault[1] is False,
        runner_past64_bad[3] == "FAULT" and runner_past64_bad[1] is False,
        runner_err_fault[3] == "FAULT" and runner_err_fault[1] is False,
        runner_out_leak[3] == "FAULT" and runner_out_leak[1] is False,
        _classify_results(bad_bs_rec) == ([], [], ["c1"], []),
        _classify_results(bad_utf8_rec) == ([], [], ["c1"], []),
        early_cl is False and early_err is not None and early_runner[3] == "FAULT",
        after_cl is False and after_err is not None and after_runner[3] == "FAULT",
        ftd_cl is False and ftd_err is not None and ftd_runner[3] == "FAULT",
        nonstr_err is not None and nonstr_done.get("p1", (None,))[0] != "FAIL" and nonstr_runner[3] == "FAULT",
        intdet_err is not None and intdet_done.get("p1", (None,))[0] != "PASS" and intdet_runner[3] == "FAULT",
        badcd_cl is False and badcd_err is not None and badcd_runner[3] == "FAULT",
        badcf_cl is False and badcf_err is not None and badcf_runner[3] == "FAULT",
        badst_err is not None and badst_runner[3] == "FAULT",
        badkd_err is not None and badkd_done.get("p1", (None,))[0] == "FAULT" and badkd_runner[3] == "FAULT",
        nost_cl is False and nost_err is not None and nost_done.get("p1", (None,))[0] == "FAULT" and nost_runner[3] == "FAULT",
        dupst_cl is False and dupst_err is not None and dupst_done.get("p1", (None,))[0] == "FAULT" and dupst_runner[3] == "FAULT",
        ordst_cl is False and ordst_err is not None and ordst_done.get("p1", (None,))[0] == "FAULT" and ordst_runner[3] == "FAULT",
        as_map == {
            "p_ok": (True, "PASS"),
            "p_fail_err": (False, "FAULT"),
            "p_stray_err": (False, "FAULT"),
            "f_ok": (False, "FAIL"),
            "f_pass_out": (False, "FAULT"),
            "f_stray_out": (False, "FAULT"),
            "f_mixed_err": (False, "FAULT"),
            "f_bad_utf8": (False, "FAULT"),
            "f_trunc_err": (False, "FAULT"),
            "p_trunc_err": (False, "FAULT"),
        },
        _classify_results(to_fault_out) == ([], [], ["c1"], []),
        evaluate_mutant_result(("c1",), ("c1",), *_classify_results(to_fault_out))[0] == "FAULT",
        _classify_results(to_fault_err) == ([], [], ["c1"], []),
        evaluate_mutant_result(("c1",), ("c1",), *_classify_results(to_fault_err))[0] == "FAULT",
        _classify_results(to_valid_red) == (["c1"], ["c1"], [], []),
        evaluate_mutant_result(("c1",), ("c1",), *_classify_results(to_valid_red))[0] == "KILLED",
        _classify_results(nl_valid) == (["c1"], [], [], []),
        _classify_results(nl_extra) == ([], [], ["c1"], []),
        _classify_results(nl_other) == ([], [], ["c1"], []),
        _classify_results(nl_trunc) == ([], [], ["c1"], []),
        _classify_results(nl_bad_err) == ([], [], ["c1"], []),
        dup_err is not None and dup_done.get("p1", (None,))[0] == "FAULT" and dup_runner[3] == "FAULT",
        unk_err is not None and not unk_done and unk_runner[3] == "FAULT",
        ok_err is None and ok_done == {"p1": ("PASS", "")} and ok_runner[3] == "PASS",
        _classify_results(r47_fail_then_sig) == ([], [], ["c1"], []),
        evaluate_mutant_result(("c1",), (), *_classify_results(r47_fail_then_sig))[0] == "FAULT",
        _classify_results(r47_fail_then_to) == (["c1"], ["c1"], [], []),
        evaluate_mutant_result(("c1",), (), *_classify_results(r47_fail_then_to))[0] == "FAULT",
        _classify_results(r47_pass_then_leak) == (["c1"], [], [], []),
        evaluate_mutant_result(("c1",), (), *_classify_results(r47_pass_then_leak))[0] == "KILLED",
        _classify_results(r47_both_ok) == ([], [], [], []),
        _classify_results(r47_cap_err) == ([], [], ["c1"], []),
        _classify_results(rec_rc0_empty) == ([], [], ["c1"], []),
        evaluate_mutant_result(("c1",), (), *_classify_results(rec_rc0_empty))[0] == "FAULT",
        _classify_results(rec_rc2_closed) == (["c1"], [], [], []),
        evaluate_mutant_result(("c1",), (), *_classify_results(rec_rc2_closed))[0] == "KILLED",
        _classify_results(rec_rc2_badout) == ([], [], ["c1"], []),
        evaluate_mutant_result(("c1",), (), *_classify_results(rec_rc2_badout))[0] == "FAULT",
        _classify_results(probe_unk) == ([], [], ["探针:c1"], []),
        evaluate_mutant_result(("探针:c1",), (), *_classify_results(probe_unk))[0] == "FAULT",
        _classify_results(probe_fail) == (["探针:c1"], [], [], []),
        evaluate_mutant_result(("探针:c1",), (), *_classify_results(probe_fail))[0] == "KILLED",
        _classify_results(probe_weird_kind) == ([], [], ["探针:c1"], []),
        evaluate_mutant_result(("探针:c1",), (), *_classify_results(probe_weird_kind))[0] == "FAULT",
        sigkill_cls == ([], [], ["c1"], []),
        evaluate_mutant_result(("c1",), (), *sigkill_cls)[0] == "FAULT",
        probe_fault_cls == ([], [], ["探针:13a_sigchld_echild"], []),
        evaluate_mutant_result(("探针:13a_sigchld_echild",), (), *probe_fault_cls)[0] == "FAULT",
        skip_cls == ([], [], [], ["探针:c1"]),
        evaluate_mutant_result(("探针:c1",), (), *skip_cls)[0] == "FAULT",
        runner_cls == ([], [], ["探针:runner"], []),
        evaluate_mutant_result(("c1",), (), *runner_cls)[0] == "FAULT",
        cli_norec_cls == ([], [], ["c1"], []),
        evaluate_mutant_result(("c1",), (), *cli_norec_cls)[0] == "FAULT",
        cli_tb_cls == ([], [], ["c1"], []),
        evaluate_mutant_result(("c1",), (), *cli_tb_cls)[0] == "FAULT",
        cli_120_cls == ([], [], ["c1"], []),
        evaluate_mutant_result(("c1",), (), *cli_120_cls)[0] == "FAULT",
        cli_red_cls == (["c1"], [], [], []),
        evaluate_mutant_result(("c1",), (), *cli_red_cls)[0] == "KILLED",
        cli_green_cls == (["c1"], [], [], []),
        evaluate_mutant_result(("c1",), (), *cli_green_cls)[0] == "KILLED",
        cli_fault_cls == (["c1"], [], [], []),
        evaluate_mutant_result(("c1",), (), *cli_fault_cls)[0] == "KILLED",
        codes(1, b"PRECHECK RED PATH_SCOPE x bad\n",
              b"Traceback (most recent call last):\nRuntimeError: boom\n") is None,
        rec_red_tb[0][1] is False and rec_red_tb[0][3] == "FAULT",
        _classify_results(rec_red_tb) == ([], [], ["c1"], []),
        evaluate_mutant_result(("c1",), (), *_classify_results(rec_red_tb))[0] == "FAULT",
        _classify_results(rec_fake124) == ([], [], ["c1"], []),
        evaluate_mutant_result(("c1",), ("c1",), *_classify_results(rec_fake124))[0] == "FAULT",
        _classify_results([("c1", False, (124, b"", b""))]) == ([], [], ["c1"], []),
        _classify_results(rec_real_to) == (["c1"], ["c1"], [], []),
        evaluate_mutant_result(("c1",), ("c1",), *_classify_results(rec_real_to))[0] == "KILLED",
        evaluate_mutant_result(("c1",), ("c1",), *_classify_results([("c1", False, (125, b"", b"outer cleanup failed"), "FAULT")]))[0] == "FAULT",
        _classify_results(rec_norec) == ([], [], ["c1"], []),
        evaluate_mutant_result(("c1",), (), *_classify_results(rec_norec))[0] == "FAULT",
        _classify_results(rec_120_ok) == (["c1"], [], [], []),
        evaluate_mutant_result(("c1",), (), *_classify_results(rec_120_ok))[0] == "KILLED",
        _classify_results(rec_red) == (["c1"], [], [], []),
        evaluate_mutant_result(("c1",), (), *_classify_results(rec_red))[0] == "KILLED",
        _classify_results(rec_internal) == ([], [], ["c1"], []),
        evaluate_mutant_result(("c1",), (), *_classify_results(rec_internal))[0] == "FAULT",
        evaluate_mutant_result(("c1",), (), ["c2"], ["c2"])[0] == "FAULT",
        evaluate_mutant_result(("c1",), (), ["c1", "c2"], ["c2"])[0] == "FAULT",
        evaluate_mutant_result(("c1",), (), ["c1"], ["c1"])[0] == "FAULT",
        evaluate_mutant_result(("c1",), ("c1",), ["c1"], ["c1"])[0] == "KILLED",
        evaluate_mutant_result(("c1",), (), ["c2"], [])[0] == "SURVIVED",
        evaluate_mutant_result(("c1",), (), ["c1"], [])[0] == "KILLED",
        evaluate_mutant_result(("c1",), ("c1",), ["c1"], ["c1"], skipped_names=["c2"])[0] == "FAULT",
    ]
    return all(checks)


def tables(script):
    """规则 5 的结构断言与弱化裁定器自检：内容角色的表不碰受信面，infra 的表只有受信面加说明文档。"""
    m = load(script)
    ok = True
    for role, rules in m.ROLES.items():
        for rule in rules:
            if role == b"infra":
                ok &= rule in m.TRUSTED_SURFACE or rule == m.FM + b"README.md"
            else:
                probe = m.FM + b"ChanTest/Probe.lean"
                ok &= not any((t.startswith(rule) or rule.startswith(t)) and
                              not (t == probe and rule == m.FM + b"ChanTest/") for t in m.TRUSTED)
                ok &= not rule.startswith(m.GATE_DIR)
    return [
        ("角色表互斥", bool(ok), None),
        ("弱化目标映射与无关超时单列自测故障裁定器", _verify_mutant_evaluator(), None),
    ]


@functools.lru_cache(maxsize=None)
def load(script):
    sys.dont_write_bytecode = True  # 不在源码目录留下 __pycache__
    spec = importlib.util.spec_from_file_location("precheck_under_test", script)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def expected_role(branch):
    """绿行里的角色按未改弱的 precheck.py 的分支文法算，不另写近似正则。"""
    m = load(PRECHECK).BRANCH.fullmatch(b(branch))
    return m.group(1) if m else b"-"


_EXACT_CASE_OBJ_PREFIX = {
    "非 ASCII 路径": b"PRECHECK RED PATH_GRAMMAR formal_math/Chan/Thm/\\xc3\\x84.lean ",
    "含空格路径": b"PRECHECK RED PATH_GRAMMAR formal_math/Chan/Thm/A\\x20B.lean ",
    "含换行路径": b"PRECHECK RED PATH_GRAMMAR formal_math/Chan/Thm/A\\x0aB.lean ",
}


def suite_detail(script, tmp, verbose, fixture=None):
    """fixture 是 build() 的结果；返回 (用例总数, 实际失败用例名列表, 超时用例名列表, 异常进程故障列表, 未执行探针列表, 全部用例名集合)。"""
    repo, base, heads, parents = fixture or build(tmp)
    results = []
    for name, _, branch, approved, rc, want, *_ in CASES:
        argv = [repo.path, parents[name], heads[name], b(branch)]
        got = run(script, (["--trusted-change-approved"] if approved else []) + argv)
        green_line = got[0] != 0 or got[1] == b"PRECHECK GREEN OK %s role=%s\n" % (heads[name].encode(),
                                                                                     expected_role(branch))
        obj_want = _EXACT_CASE_OBJ_PREFIX.get(name)
        obj_ok = obj_want is None or obj_want in got[1]
        ok = got[0] == rc and codes(got[0], got[1], got[2], err_proto=getattr(got, "err_proto", None)) == _expect_codes(rc, want) and bool(green_line) and obj_ok
        _record_cli_result(results, name, ok, got)
    results += special(script, repo, base, heads) + tables(script)
    all_names = {entry[0] for entry in results}
    missing_refs = sorted({c for exp, ato in MUTANT_TARGETS.values() for c in (*exp, *ato) if c not in all_names})
    results.append(("弱化目标用例名在基线套件中全部存在", not missing_refs,
                    None if not missing_refs else (1, b"", ("缺失目标用例：" + ", ".join(missing_refs)).encode("utf-8")),
                    "PASS" if not missing_refs else "FAIL"))
    all_names.add("弱化目标用例名在基线套件中全部存在")
    failed_names, timeout_names, fault_names, skipped_names = _classify_results(results)
    if verbose:
        for entry in results:
            name, ok, got = entry[0], entry[1], entry[2]
            kind = entry[3] if len(entry) >= 4 else None
            if not ok:
                rc_val = got and got[0]
                tag = kind or ("TIMEOUT" if rc_val == 124 else ("SKIP" if (rc_val == 125 and got[2] == _SKIP_SENTINEL) else ("FAULT" if (rc_val is not None and (rc_val < 0 or rc_val == 125)) else "FAIL")))
                out("%s %s: rc=%s\n%s%s" % (tag, name, rc_val, got and got[1].decode("utf-8", "replace") or "",
                                             got and got[2].decode("utf-8", "replace") or ""))
    return len(results), failed_names, timeout_names, fault_names, skipped_names, all_names


def suite(script, tmp, verbose, fixture=None):
    """fixture 是 build() 的结果；夹具仓库对预检只读，--mutants 各轮复用同一份。"""
    total, failed_names, _, fault_names, skipped_names, _ = suite_detail(script, tmp, verbose, fixture=fixture)
    return total, len(failed_names) + len(fault_names) + len(skipped_names)


HEAD_PART = "    new = normative(repo, head, red, TreeBudget(), with_shape=True, root=head_tree)\n"
BASE_PART = ('    base_form = []\n    old = normative(repo, base, base_red, TreeBudget(), root=base_tree)\n'
             '    if base_form:\n        raise Fault("BASE_FORM", base_form[0][1], "基线树不规范：" + base_form[0][2])\n')
MUTANTS = [
    ('R15 不查单段 255 字节上限',
     'or any(len(seg) > MAX_SEGMENT_BYTES for seg in parts)',
     '',
     ('R15 受管路径 单段 256 字节',),
     ()),
    ('R15 不查全长 1024 字节上限',
     'len(path) > MAX_REL_PATH_BYTES or ',
     '',
     ('R15 受管路径 全长 1025 字节',),
     ()),
    ('R15 基线与候选共用预算',
     '    new = normative(repo, head, red, TreeBudget(), with_shape=True, root=head_tree)\n    base_form = []\n    old = normative(repo, base, base_red, TreeBudget(), root=base_tree)\n    if base_form:\n        raise Fault("BASE_FORM", base_form[0][1], "基线树不规范：" + base_form[0][2])\n',
     '    budget = TreeBudget()\n    new = normative(repo, head, red, budget, with_shape=True, root=head_tree)\n    base_form = []\n    old = normative(repo, base, base_red, budget, root=base_tree)\n    if base_form:\n        raise Fault("BASE_FORM", base_form[0][1], "基线树不规范：" + base_form[0][2])\n',
     ('R15 超过半额的树同时作为基线和候选：各用一份预算',),
     ()),
    ('去掉第 7 步',
     'if old.get(path) != new.get(path):\n                red("TRUSTED_DRIFT"',
     'if False:\n                red("TRUSTED_DRIFT"',
     ('proof 改门禁文件',),
     ()),
    ('去掉模式判断',
     'if mode != want and (want or mode not in (FILE_MODE, TREE_MODE)):',
     'if False:',
     ('R49 非规范模式超长目录剪枝时同时报告 MODE 与 PATH_GRAMMAR',),
     ()),
    ('去掉目录节点核对（空目录）',
     'for path in sorted(dirs - nonempty):',
     'for path in ():',
     ('R4 超限 blob 冒充目录：只读元数据',),
     ()),
    ('目录节点的改动不过路径权限',
     'return within(path + b"/", rules) or any(',
     'return True or any(',
     ('R1-B3a proof 删门禁目录里的空子树',),
     ()),
    ('角色表前缀放宽一项：infra 的门禁目录放宽为 formal_math/',
     'TRUSTED_SURFACE = TRUSTED_FILES + (GATE_DIR + b"/",)',
     'TRUSTED_SURFACE = TRUSTED_FILES + (FM,)',
     ('infra 带内容文件',),
     ()),
    ('角色表前缀放宽一项：proof 的 Chan/Thm/ 放宽为 Chan/',
     'b"Chan/Thm/", b"Chan/Proofs/"',
     'b"Chan/", b"Chan/Proofs/"',
     ('proof 改 decl 的路径',),
     ()),
    ('第 7 步漏比 lean-toolchain（审阅 M2）',
     'TRUSTED = TRUSTED_FILES + (GATE_DIR,)',
     'TRUSTED = TRUSTED_FILES[:2] + TRUSTED_FILES[3:] + (GATE_DIR,)',
     ('内容角色带放行开关改 lean-toolchain',),
     ()),
    ('放行开关让内容角色跳过第 7 步（审阅 M7）',
     'if role != b"infra":\n        for path in TRUSTED:',
     'if role != b"infra" and not approved:\n        for path in TRUSTED:',
     ('内容角色带放行开关改 lakefile.toml',),
     ()),
    ('去掉树条目重名检查',
     'if name in names or key <= last:',
     'if key <= last:',
     ('R1-B1a 子模块与同名目录',),
     ()),
    ('去掉树条目次序检查',
     'if name in names or key <= last:',
     'if name in names:',
     ('树条目乱序',),
     ()),
    ('Lake 配置名只查顶层',
     'if parts[-1].lower() in LAKE_NAMES',
     'if len(parts) == 1 and parts[-1].lower() in LAKE_NAMES',
     ('Lake 配置名：大小写变体',),
     ()),
    ('去掉大小写冲突判断（审阅 M1）',
     'if twin != rel:\n        red("PATH_GRAMMAR"',
     'if False:\n        red("PATH_GRAMMAR"',
     ('只差大小写',),
     ()),
    ('祖先检查恒真（审阅 M3）',
     'if not is_ancestor(repo, base, head, head_size=endpoint_sizes[head], head_parents=head_parents):',
     'if False:',
     ('规则 1：基线是后代',),
     ()),
    ('分支名文法放宽（审阅 M4）',
     'WORD = rb"[A-Za-z0-9]+(?:[._-][A-Za-z0-9]+)*"',
     'WORD = rb"[A-Za-z0-9._-]+"',
     ("分支名畸形 'proof/.x'",),
     ()),
    ('目录条目不核对对象类型',
     'if kind != TREE:\n                if not path:',
     'if False:\n                if not path:',
     ('R4 超限 blob 冒充目录：只读元数据',),
     ()),
    ('去掉对象名截断检查（审阅 R2-M2）',
     'if not m or m.end() + hash_len > len(body):',
     'if not m:',
     ('R2-M2 树对象里对象名截断',),
     ()),
    ('去掉 cat-file 输出多余字节检查（审阅 R2-M4）',
     'if tail:',
     'if False:',
     ('R2-M4 cat-file --batch 输出尾随多余字节',),
     ()),
    ('TRUST_UNAPPROVED 漏掉门禁目录节点自身（审阅 R2-M10）',
     'any(p == GATE_DIR or within(p, TRUSTED_SURFACE)',
     'any(within(p, TRUSTED_SURFACE)',
     ('R2-M10 门禁目录节点自身模式改成 040000 infra 无放行',),
     ()),
    ('形状检查只在清单有变化时做（审阅 R2-B1）',
     '    new = normative(repo, head, red, TreeBudget(), with_shape=True, root=head_tree)\n    base_form = []\n    old = normative(repo, base, base_red, TreeBudget(), root=base_tree)\n',
     '    new = normative(repo, head, red, TreeBudget(), root=head_tree)\n    base_form = []\n    old = normative(repo, base, base_red, TreeBudget(), root=base_tree)\n    shape(new, red) if old != new else None\n',
     ('R35 候选超长单段目录在入队前剪枝且不读子树正文',),
     ()),
    ('对象类型核对先于形状检查（审阅 R3 探针 FILE-OBJ）',
     '    if with_shape:\n        shape(tree, red, pruned, entries_checked=True)\n    file_objects(repo, tree, extra_dirs, red)\n',
     '    file_objects(repo, tree, extra_dirs, red)\n    if with_shape:\n        shape(tree, red, pruned, entries_checked=True)\n',
     ('R3 空子树与缺失文件并存：先报 EMPTY_TREE 再退 2',),
     ()),
    ('祖先目录的出现与消失进改动集合（审阅 R3-B2）',
     'if p not in ANCESTORS and old.get(p) != new.get(p)',
     'if old.get(p) != new.get(p)',
     ('R3-B2 无 formal_math：新增第一个 ci.yml（main）',),
     ()),
    ('基线不核文件条目的对象类型（审阅 R3-B1）',
     'old = normative(repo, base, base_red, TreeBudget(), root=base_tree)',
     'old = inventory(repo, base, base_red, TreeBudget(), root=base_tree)[0]',
     ('R3-B1 基线 文件条目指向树，被审原样',),
     ()),
    ('基线不规范先于被审红项退 2（审阅 R3-M7）',
     '    new = normative(repo, head, red, TreeBudget(), with_shape=True, root=head_tree)\n    base_form = []\n    old = normative(repo, base, base_red, TreeBudget(), root=base_tree)\n    if base_form:\n        raise Fault("BASE_FORM", base_form[0][1], "基线树不规范：" + base_form[0][2])\n',
     '    base_form = []\n    old = normative(repo, base, base_red, TreeBudget(), root=base_tree)\n    if base_form:\n        raise Fault("BASE_FORM", base_form[0][1], "基线树不规范：" + base_form[0][2])\n    new = normative(repo, head, red, TreeBudget(), with_shape=True, root=head_tree)\n',
     ('R3-M7 基线树不规范时被审红项先报出',),
     ()),
    ('--batch-check 不核尾随多余字节（审阅 R3-M8）',
     'if tail:',
     'if self.mode == b"--batch" and tail:',
     ('R3-M8 cat-file --batch-check 输出尾随多余字节',),
     ()),
    ('去掉文件条目的 blob 类型核对',
     'if kinds[oid][0] != BLOB:',
     'if False:',
     ('文件条目指向树对象（内容根）',),
     ()),
    ('Lake 配置名例外不分文件与目录',
     '(mode != FILE_MODE or path not in LAKE_ALLOWED)',
     '(path not in LAKE_ALLOWED)',
     ('Lake 配置名：例外路径是目录',),
     ()),
    ('R4 类型不符也请求正文',
     'red("TREE_FORM", path, "目录条目指向的不是树对象")',
     'objects(repo, [oid], sizes={oid: size})',
     ('R4 超限 blob 冒充目录：只读元数据',),
     ()),
    ('R4 解析根树对象名时提前读取正文',
     '    head_tree, head_parents = parse_commit_headers(head, endpoint_bodies[head][1].tobytes())',
     '    _, head_parents = parse_commit_headers(head, endpoint_bodies[head][1].tobytes())\n    head_tree = git(repo, b"rev-parse", head + b"^{tree}")[1].strip()',
     ('R4 树条目超限退 2',),
     ()),
    ('R4 去掉单树字节上限',
     'if size > MAX_TREE_BYTES:',
     'if False:',
     ('R4 单树字节超限退 2',),
     ()),
    ('R4 去掉累计树字节上限',
     'if self.tree_bytes > MAX_TOTAL_TREE_BYTES:',
     'if False:',
     ('R4 累计树字节超限退 2',),
     ()),
    ('R4 去掉树条目上限',
     'if self.entries > MAX_TREE_ENTRIES:',
     'if False:',
     ('R4 树条目超限退 2',),
     ()),
    ('R4 去掉累计路径字节上限',
     'if self.path_bytes > MAX_TOTAL_PATH_BYTES:',
     'if False:',
     ('R4 累计路径字节超限退 2',),
     ()),
    ('R4 不检查 Git 版本',
     '    git_ver = require_git()\n',
     '    git_ver = (2, 39, 0)\n',
     ('R5 Git 2.29.9 被拒且不读取对象',),
     ()),
    ('R5 放行低于 Git 2.30.0 的版本',
     'if ver < (2, 30, 0):',
     'if ver < (2, 29, 9):',
     ('R5 Git 2.29.9 被拒且不读取对象',),
     ()),
    ('R4 去掉 Git 传输协议环境白名单',
     ',\n           "GIT_ALLOW_PROTOCOL": ""',
     '',
     ('Git 2.30.0、离线策略与宿主 Git 内存限额',),
     ()),
    ('R4 去掉 Git 协议配置封锁',
     ', b"-c", b"protocol.allow=never"',
     '',
     ('Git 2.30.0、离线策略与宿主 Git 内存限额',),
     ()),
    ('R8 先遍历历史、后检查提交大小',
     '    endpoint_sizes = check_commits(repo, [base, head], bad_kind="BAD_REV")\n    endpoint_bodies = objects(repo, list(dict.fromkeys([base, head])), sizes=endpoint_sizes, want_kind=b"commit")\n    base_tree, _ = parse_commit_headers(base, endpoint_bodies[base][1].tobytes())\n    head_tree, head_parents = parse_commit_headers(head, endpoint_bodies[head][1].tobytes())\n',
     '    base_tree = head_tree = head_parents = None\n    endpoint_sizes = {head: None}\n',
     ('R8 不解引用附注标签（完整引用）',),
     ()),
    ('R8 读提交正文前不检查提交大小',
     '    sizes = check_commits(repo, [commit])\n',
     '    sizes = {commit: objects(repo, [commit])[commit][1]}\n',
     ('R8 单独读取根树前仍拒绝超大提交',),
     ()),
    ('R8 去掉提交大小上限',
     'if size > MAX_COMMIT_BYTES:',
     'if False:',
     ('R8 单独读取根树前仍拒绝超大提交',),
     ()),
    ('R19 祖先 tree 不查 OID 长度',
     'if len(tree_oid) != len(oid) or not FULL_OID.fullmatch(tree_oid):',
     'if not re.fullmatch(rb"[0-9a-fA-F]+", tree_oid):',
     ('R19 祖先头：tree OID 太短',),
     ()),
    ('R19 祖先 tree 不查十六进制',
     'if len(tree_oid) != len(oid) or not FULL_OID.fullmatch(tree_oid):',
     'if len(tree_oid) != len(oid):',
     ('R19 祖先头：tree OID 不是十六进制',),
     ()),
    ('R19 遇到基线父提交立即放行',
     '                _, parents = parse_commit_headers(oid, body.tobytes())\n',
     '                raw = body.tobytes()\n                first = raw.find(b"\\n")\n                parents, pos = [], first + 1\n                while raw.startswith(b"parent ", pos):\n                    end = raw.find(b"\\n", pos)\n                    parent = raw[pos + 7:end].lower()\n                    if parent == base:\n                        return True\n                    parents.append(parent)\n                    pos = end + 1\n',
     ('R19 祖先头：身份行缺少邮箱',),
     ()),
    ('R29 同批命中基线即提前返回，跳过后续提交校验',
     '                if base in parents:\n                    found = True\n',
     '                if base in parents:\n                    return True\n',
     ('R19 祖先头：同批命中基线后仍有畸形提交',),
     ()),
    ('R29 允许非 infra 改动 ChanTest/Probe.lean',
     '            if not allowed(path, old.get(path), new.get(path), ROLES[role]) or (\n                    role != b"infra" and path in TRUSTED_FILES):',
     '            if not allowed(path, old.get(path), new.get(path), ROLES[role]):',
     ('内容角色改受信文件 formal_math/ChanTest/Probe.lean',),
     ()),
    ('R31 HEAD 回退到 rev-parse 短名解析',
     '    if rev == b"HEAD":\n        target = direct_head_target(repo, git_ver)',
     '    if rev == b"HEAD":\n        rc, out = git(repo, b"rev-parse", b"--verify", b"--quiet", b"--end-of-options", rev, ok=(0, 1))\n        if rc or not OID.fullmatch(out.strip()):\n            raise Fault("BAD_REV", rev, "解析不出提交")\n        return out.strip()\n        target = direct_head_target(repo, git_ver)',
     ('R31 未出生 HEAD 不回退到 refs/tags/HEAD',),
     ('R63 真实 Git：HEAD 指向 FIFO 引用时解析 HEAD 在核验阶段即报 GIT 不阻塞', 'R63 旧版 Git 2.38：HEAD 指向 FIFO 引用时解析 HEAD 不先递归 symbolic-ref 报 GIT 不阻塞')),
    ('R35 接受短引用名与缩写对象名（回退 rev-parse）',
     '    if FULL_OID.fullmatch(rev):\n        if oid_len is not None and len(rev) != oid_len:\n            raise Fault("BAD_REV", rev, "只接受与仓库哈希格式一致的完整提交对象名")\n        return rev.lower()\n    raise Fault("BAD_REV", rev, "只接受 HEAD、refs/ 完整引用名或完整提交对象名")',
     '    if FULL_OID.fullmatch(rev):\n        return rev.lower()\n    rc, out = git(repo, b"rev-parse", b"--verify", b"--quiet", b"--end-of-options", rev, ok=(0, 1))\n    if rc == 0 and OID.fullmatch(out.strip()):\n        return out.strip()\n    raise Fault("BAD_REV", rev, "只接受 HEAD、refs/ 完整引用名或完整提交对象名")',
     ('R35 拒绝普通分支短名',),
     ()),
    ('R35 缺失完整 SHA 未按 BAD_REV 报告',
     '                if head == [oid, b"missing"]:\n                    raise Fault(missing_kind, oid, "解析不出提交" if missing_kind == "BAD_REV" else "对象缺失")',
     '                if False:\n                    pass',
     ('R32 缺失完整 SHA 遇同名分支报 BAD_REV',),
     ()),
    ('R35 候选超长全路径目录未在入队前剪枝',
     '                            elif prune_long and sub.startswith(FM) and (\n                                    len(name) > MAX_SEGMENT_BYTES or len(sub) > MAX_REL_PATH_BYTES):',
     '                            elif False:',
     ('R35 候选超长单段目录在入队前剪枝且不读子树正文',),
     ()),
    ('R35 候选超长单段目录未在入队前剪枝',
     'len(name) > MAX_SEGMENT_BYTES or len(sub) > MAX_REL_PATH_BYTES',
     'len(sub) > MAX_REL_PATH_BYTES',
     ('R35 候选超长单段目录在入队前剪枝且不读子树正文',),
     ()),
    ('R35 提交头拒绝大写十六进制 parent OID',
     'if len(parent) != len(oid) or not FULL_OID.fullmatch(parent):',
     'if len(parent) != len(oid) or not OID.fullmatch(parent):',
     ('R35 接受提交头中的大写十六进制 tree 与 parent OID',),
     ()),
    ('R35 根树头拒绝大写十六进制 tree OID',
     'if len(tree_oid) != len(oid) or not FULL_OID.fullmatch(tree_oid):',
     'if len(tree_oid) != len(oid) or not OID.fullmatch(tree_oid):',
     ('R35 接受提交头中的大写十六进制 tree 与 parent OID',),
     ()),
    ('R32 不检查已读树里的非受管目录对象类型',
     '                elif is_tree(mode):\n                    extra_dirs.append((sub, child))',
     '                elif False:\n                    extra_dirs.append((sub, child))',
     ('R32 根树非受管目录条目指向 blob 报 TREE_FORM',),
     ()),
    ('R18 中间提交没有单对象大小预检',
     'sizes = check_commits(repo, batch, reader=meta)',
     'sizes = {oid: size for oid, (_, size) in meta.query(batch).items()}',
     ('R18 超大中间提交只读元数据',),
     ()),
    ('R33 祖先遍历退化为每批新建 cat-file 进程',
     '            sizes = check_commits(repo, batch, reader=meta)',
     '            sizes = check_commits(repo, batch)',
     ('R33 线性祖先链复用常驻 cat-file 进程',),
     ()),
    ('R34 批量 cat-file 先写完再读导致管道背压死锁',
     '            for oid in oids:\n                deadline = time.monotonic() + GIT_TIMEOUT_SEC\n                # 逐条写入单条 OID 并立即排空对应响应，避免小管道缓冲下与子进程互相阻塞；写入同样受同一截止时间约束。\n                self._drain_stderr(deadline)\n                werr = write_bounded_fd(self.in_fd, oid + b"\\n", deadline=deadline, private_nonblock=self.in_nonblock)\n                if werr is not None:\n                    if werr.errno == errno.ETIMEDOUT:\n                        raise Fault("GIT", b"cat-file", "cat-file 输入写入超时")\n                    raise Fault("GIT", b"cat-file", "%s: %s" % (type(werr).__name__, werr.strerror))',
     '            werr = write_bounded_fd(self.in_fd, b"".join(o + b"\\n" for o in oids), deadline=time.monotonic() + GIT_TIMEOUT_SEC, private_nonblock=self.in_nonblock)\n            if werr is not None:\n                if werr.errno == errno.ETIMEDOUT:\n                    raise Fault("GIT", b"cat-file", "cat-file 输入写入超时")\n                raise Fault("GIT", b"cat-file", "%s: %s" % (type(werr).__name__, werr.strerror))\n            for oid in oids:\n                deadline = time.monotonic() + GIT_TIMEOUT_SEC',
     ('R34 小容量管道下批量 cat-file 交替读写不死锁',),
     ('R34 小容量管道下批量 cat-file 交替读写不死锁',)),
    ('R18 去掉累计祖先提交数上限',
     'if len(seen) >= MAX_ANCESTOR_COMMITS:',
     'if False:',
     ('R18 累计提交数超限，整批父提交不读正文',),
     ()),
    ('R18 去掉累计祖先提交字节上限',
     'if total_bytes > MAX_ANCESTOR_BYTES:',
     'if False:',
     ('R18 累计提交字节超限，整批父提交不读正文',),
     ()),
    ('R37 允许已读树含 Git 保留名 . / .. / .git',
     'reserved = is_reserved_git_name(name)',
     'reserved = False',
     ('R37 候选根树含 Git 保留名 .',),
     ()),
    ('R50 保留名条目直接 continue 跳过形状与对象核验',
     '                if reserved:\n                    red("TREE_FORM", sub, "树条目使用了 Git 保留名字")\n',
     '                if reserved:\n                    red("TREE_FORM", sub, "树条目使用了 Git 保留名字")\n                    continue\n',
     ('R50 受管保留名目录指向合法树：不展开且不误报 EMPTY_TREE',),
     ()),
    ('R51 扩展头格式或非法字段名被忽略',
     '        if not sep or not HEADER_KEY.fullmatch(key):\n            raise Fault("GIT", oid, "提交头行格式无法解读")',
     '        if False:\n            pass',
     ('R19 祖先头：扩展头字段名含非法控制字符',),
     ()),
    ('R51 固定字段在 committer 后重复或乱序未拒绝',
     '        if key in (b"tree", b"parent", b"author", b"committer"):\n            raise Fault("GIT", oid, "提交头出现重复或乱序的固定字段")',
     '        if False:\n            pass',
     ('R19 祖先头：author 头后再次出现 parent 头',),
     ()),
    ('R53 提交头忽略 NUL 字节（nulInHeader）',
     '        if b"\\x00" in line:\n            raise Fault("GIT", oid, "提交头包含 NUL 字节")',
     '        if False:\n            pass',
     ('R53 候选提交头畸形报 GIT 且无绿行：普通附加头字段值含 NUL',),
     ()),
    ('R53 提交头不核对 author 存在性',
     '    if idx >= len(lines) or not lines[idx].startswith(b"author "):\n        raise Fault("GIT", oid, "提交缺少合法的 author 行")\n    check_ident(oid, lines[idx][7:])\n    idx += 1',
     '    if idx < len(lines) and lines[idx].startswith(b"author "):\n        check_ident(oid, lines[idx][7:])\n        idx += 1',
     ('R53 候选提交头畸形报 GIT 且无绿行：缺少 author 头',),
     ()),
    ('R53 提交头不核对 committer 存在性',
     '    if idx >= len(lines) or not lines[idx].startswith(b"committer "):\n        raise Fault("GIT", oid, "提交缺少合法的 committer 行")\n    check_ident(oid, lines[idx][10:])\n    idx += 1',
     '    if idx < len(lines) and lines[idx].startswith(b"committer "):\n        check_ident(oid, lines[idx][10:])\n        idx += 1',
     ('R53 候选提交头畸形报 GIT 且无绿行：缺少 committer 头',),
     ()),
    ('R53 提交身份行跳过邮箱与时间戳校验',
     '    check_ident(oid, lines[idx][7:])',
     '    pass',
     ('R53 候选提交头畸形报 GIT 且无绿行：身份行缺少邮箱',),
     ()),
    ('R53 committer 后无附加头的意外续行未拒绝',
     '        if line.startswith(b" "):\n            raise Fault("GIT", oid, "提交头出现意外续行")',
     '        if line.startswith(b" "):\n            idx += 1\n            continue',
     ('R53 候选提交头畸形报 GIT 且无绿行：committer 后紧跟无头续行',),
     ()),
    ('R54 放行缺少值的扩展提交头',
     '        if not has_val:\n            raise Fault("GIT", oid, "提交附加头缺少值")',
     '        if False:\n            pass',
     ('R19 祖先头：扩展头续行仅为换页符',),
     ()),
    ('R55 扩展头首行仅剥离部分 ASCII 空白漏掉垂直制表符',
     '        has_val = bool(val.strip())',
     '        has_val = bool(val.strip(b" \\t\\r"))',
     ('R19 祖先头：扩展头值仅为垂直制表符且无续行',),
     ()),
    ('R55 扩展头续行仅剥离部分 ASCII 空白漏掉换页符',
     '            has_val = has_val or bool(lines[idx][1:].strip())',
     '            has_val = has_val or bool(lines[idx][1:].strip(b" \\t\\r"))',
     ('R19 祖先头：扩展头续行仅为换页符',),
     ()),
    ('R55 模式违规时跳过 LAKE_FILE 检查',
     '    if parts[-1].lower() in LAKE_NAMES and (mode != FILE_MODE or path not in LAKE_ALLOWED):\n        red("LAKE_FILE", path, "formal_math 下此位置不许出现 Lake 配置名")\n    too_long = len(path) > MAX_REL_PATH_BYTES or any(len(seg) > MAX_SEGMENT_BYTES for seg in parts)\n    if too_long:\n        red("PATH_GRAMMAR", path, "路径超过 %d 字节或路径段超过 %d 字节" %\n            (MAX_REL_PATH_BYTES, MAX_SEGMENT_BYTES))\n        return\n    if not all(SEGMENT.fullmatch(s) for s in parts):\n        red("PATH_GRAMMAR", path, "路径段不合 ASCII 白名单文法")\n        return\n    twin = seen.setdefault(rel.lower(), rel)\n    if twin != rel:\n        red("PATH_GRAMMAR", path, "与 %s 只差大小写" % twin.decode())\n    if bad_mode:\n        return\n',
     '    too_long = len(path) > MAX_REL_PATH_BYTES or any(len(seg) > MAX_SEGMENT_BYTES for seg in parts)\n    if too_long:\n        red("PATH_GRAMMAR", path, "路径超过 %d 字节或路径段超过 %d 字节" %\n            (MAX_REL_PATH_BYTES, MAX_SEGMENT_BYTES))\n        return\n    if not all(SEGMENT.fullmatch(s) for s in parts):\n        red("PATH_GRAMMAR", path, "路径段不合 ASCII 白名单文法")\n        return\n    twin = seen.setdefault(rel.lower(), rel)\n    if twin != rel:\n        red("PATH_GRAMMAR", path, "与 %s 只差大小写" % twin.decode())\n    if bad_mode:\n        return\n    if parts[-1].lower() in LAKE_NAMES and (mode != FILE_MODE or path not in LAKE_ALLOWED):\n        red("LAKE_FILE", path, "formal_math 下此位置不许出现 Lake 配置名")\n',
     ('R55 sources 下可执行 lakefile.toml 同时报 MODE 与 LAKE_FILE',),
     ()),
    ('R54 扩展头名过窄拒绝 HG:extra',
     'HEADER_KEY = re.compile(rb"[\\x21-\\x7e]+")',
     'HEADER_KEY = re.compile(rb"[A-Za-z0-9_-]+")',
     ('R54 合法扩展头 HG:extra 与首行空值但续行非空的 gpgsig 不误拒',),
     ()),
    ('R56 身份行时间戳拒绝显式正号',
     'IDENT_TS = re.compile(rb"([+-])?([0-9]+)")',
     'IDENT_TS = re.compile(rb"()([0-9]+)")',
     ('R56 候选端点身份行含 Git 接受的显式正号时间戳正常放行',),
     ()),
    ('R38 只查字面 .git 漏掉 .git. 等变体',
     '        colon = name.find(b":", start, end)\n        hi = end if colon < 0 else colon\n        while hi > start and name[hi - 1] in (46, 32):\n            hi -= 1\n        if hi - start in (4, 5) and name[start:hi].lower() in (b".git", b"git~1"):\n            return True\n        if end == n:\n            break\n        start = end + 1\n    pos, matched = 0, 0\n    while pos < n:\n        byte = name[pos]\n        if byte < 0x80:\n            low = byte | 0x20 if 0x41 <= byte <= 0x5A else byte\n            if matched < 4 and low == b".git"[matched]:\n                matched += 1\n                pos += 1\n                continue\n            return False\n        if pos + 3 <= n and name[pos:pos + 3] in HFS_IGNORABLE_BYTES:\n            pos += 3\n            continue\n        return False\n    return matched == 4',
     '        if seg_len == 4 and name[start:end].lower() == b".git":\n            return True\n        if end == n:\n            break\n        start = end + 1\n    return False',
     ('R38 基线根树含 Git 保留名变体 .git. 报 BASE_FORM',),
     ()),
    ('R39 不拆分反斜杠漏掉 foo\\.git',
     '        end = name.find(b"\\\\", start)',
     '        end = -1',
     ('R39 基线根树含反斜杠保留名 foo\\.git 报 BASE_FORM',),
     ()),
    ('R39 误拒合法根树名 git~2',
     '        if hi - start in (4, 5) and name[start:hi].lower() in (b".git", b"git~1"):',
     '        seg = name[start:hi].lower()\n        if seg == b".git" or (seg.startswith(b"git~") and seg[4:].isdigit()):',
     ('R39 根树合法文件名 git~2 不得误拒',),
     ()),
    ('R41 叠加 HFS 忽略与 NTFS 尾点规则误拒 .g\\u200cit.',
     '            if matched < 4 and low == b".git"[matched]:\n                matched += 1\n                pos += 1\n                continue\n            return False',
     '            if matched < 4 and low == b".git"[matched]:\n                matched += 1\n                pos += 1\n                continue\n            if matched == 4 and low in (46, 32):\n                pos += 1\n                continue\n            return False',
     ('R41 根树含 HFS 字符且带尾点的合法文件名 .g\\u200cit. 不得误拒（NTFS 与 HFS 规则不叠加）',),
     ()),
    ('R44 保留名检查整串 decode/join 在百万字节输入上分配过大内存',
     '    pos, matched = 0, 0\n    while pos < n:\n        byte = name[pos]\n        if byte < 0x80:\n            low = byte | 0x20 if 0x41 <= byte <= 0x5A else byte\n            if matched < 4 and low == b".git"[matched]:\n                matched += 1\n                pos += 1\n                continue\n            return False\n        if pos + 3 <= n and name[pos:pos + 3] in HFS_IGNORABLE_BYTES:\n            pos += 3\n            continue\n        return False\n    return matched == 4',
     '    try:\n        return "".join(c for c in name.decode("utf-8") if ord(c) not in HFS_IGNORABLE).lower() == ".git"\n    except UnicodeDecodeError:\n        return False',
     ('R44 保留名检查对百万字节输入保持常数额外内存（不整串 decode/join/split）',),
     ()),
    ('R44 禁止 gitfile 路径内部换行误拒合法链接工作树',
     '        if not target or b"\\x00" in target:',
     '        if not target or b"\\n" in target or b"\\r" in target or b"\\x00" in target:',
     ('R44 含内部换行的 gitfile 目标（主仓库上级目录名含换行）正常可用',),
     ()),
    ('R39 退化为 -C 而不绑定 --git-dir 允许含冒号伪仓库向上发现',
     '        argv.extend((b"--git-dir", gitdir))',
     '        argv.extend((b"-C", os.path.dirname(gitdir) if os.path.basename(gitdir) == b".git" else gitdir))',
     ('R39 含冒号路径且含仅带 HEAD 伪 .git 的外层仓库子目录不得向上发现外层仓库',),
     ()),
    ('R39 不支持链接工作树 .git gitfile',
     '    elif os.path.isfile(dotgit):',
     '    elif False:',
     ('R39 链接工作树（.git gitfile）正常可用',),
     ()),
    ('R40 词法 abspath 折叠符号链接加 .. 与相对 gitfile',
     '    repo_real = os.path.realpath(repo)',
     '    repo_real = os.path.abspath(repo)',
     ('R40 符号链接加 .. 路径按文件系统语义绑定真实仓库（HEAD=绿例而非误折叠的红例仓库）',),
     ()),
    ('R41 先 realpath 再判目录把无效 gitfile 折叠成现存仓库',
     '    if not os.path.isdir(gitdir):\n        raise Fault("GIT", gitdir, "Git 目录不存在或不是目录")\n    gitdir = os.path.realpath(gitdir)',
     '    gitdir = os.path.realpath(gitdir)',
     ('R41 无效 gitfile 目标（不存在中间目录加 ..）报 GIT 而非折叠到现存仓库',),
     ()),
    ('R42 把 symbolic-ref --no-recurse 阈值错写成 2.38.0',
     '    if git_ver >= (2, 39, 0):',
     '    if git_ver >= (2, 38, 0):',
     ('R42 Git 2.38.5 不传 --no-recurse 正常解析 HEAD',),
     ()),
    ('R42 旧版 HEAD 回退不检查符号链接直接 open',
     '    if is_link:\n        return link\n',
     '',
     ('R42 Git 2.38.5 回退路径下符号链接 HEAD 指向 packed-refs 分支正常放行',),
     ()),
    ('R42 未按仓库哈希宽度拒绝 40 位 SHA-256 缩写',
     '        if oid_len is not None and len(rev) != oid_len:\n            raise Fault("BAD_REV", rev, "只接受与仓库哈希格式一致的完整提交对象名")\n',
     '',
     ('R42 SHA-256 仓库拒绝 40 位前缀缩写并报 BAD_REV 而非 GIT',),
     ()),
    ('R43 裸仓库 HEAD 识别漏掉符号链接（packed-refs 场景误拒）',
     '    elif (os.path.isfile(os.path.join(repo_real, b"HEAD")) or os.path.islink(os.path.join(repo_real, b"HEAD"))) and \\\n            os.path.isdir(os.path.join(repo_real, b"objects")):',
     '    elif os.path.isfile(os.path.join(repo_real, b"HEAD")) and os.path.isdir(os.path.join(repo_real, b"objects")):',
     ('R43 裸仓库 HEAD 为指向 packed-refs 分支的符号链接正常可用',),
     ()),
    ('R43 转发 Git 标准错误改用 sys.stderr.buffer 导致断管退 120',
     '    t0 = time.monotonic()\n    cap = t0 + min(STDERR_FORWARD_TIMEOUT_SEC, rem_budget)\n    limit = cap if deadline is None else min(deadline, cap)\n    written, err = _write_bounded(ERR_FD, data, deadline=limit)\n    elapsed = max(0.0, time.monotonic() - t0)\n    if written > 0:\n        STDERR_NEEDS_LF = data[written - 1:written] != b"\\n"\n    if err is not None and err.errno in (errno.EPIPE, errno.EBADF):\n        STDERR_FORWARD_MUTED = True\n    else:\n        STDERR_FORWARD_WAIT_SPENT += max(elapsed, 0.005) if err is not None else elapsed\n        if STDERR_FORWARD_WAIT_SPENT >= STDERR_FORWARD_TOTAL_BUDGET_SEC:\n            STDERR_FORWARD_MUTED = True',
     '    try:\n        sys.stderr.buffer.write(data)\n        sys.stderr.buffer.flush()\n    except OSError:\n        pass',
     ('R43 show-ref 故障遇标准错误管道断开仍保持退出码 2（不落成 120）',),
     ('探针:08_cli_fault_full_stderr',)),
    ('R47 原始标准错误关闭时仍直接写 fd 2 污染复用管道',
     '    global STDERR_NEEDS_LF, STDERR_FORWARD_WAIT_SPENT, STDERR_FORWARD_MUTED\n    if not data or ERR_FD is None or STDERR_FORWARD_MUTED:\n        return\n    rem_budget = STDERR_FORWARD_TOTAL_BUDGET_SEC - STDERR_FORWARD_WAIT_SPENT\n    if rem_budget <= 0:\n        STDERR_FORWARD_MUTED = True\n        return\n    t0 = time.monotonic()\n    cap = t0 + min(STDERR_FORWARD_TIMEOUT_SEC, rem_budget)\n    limit = cap if deadline is None else min(deadline, cap)\n    written, err = _write_bounded(ERR_FD, data, deadline=limit)\n    elapsed = max(0.0, time.monotonic() - t0)\n    if written > 0:\n        STDERR_NEEDS_LF = data[written - 1:written] != b"\\n"\n    if err is not None and err.errno in (errno.EPIPE, errno.EBADF):\n        STDERR_FORWARD_MUTED = True\n    else:\n        STDERR_FORWARD_WAIT_SPENT += max(elapsed, 0.005) if err is not None else elapsed\n        if STDERR_FORWARD_WAIT_SPENT >= STDERR_FORWARD_TOTAL_BUDGET_SEC:\n            STDERR_FORWARD_MUTED = True',
     '    if not data:\n        return\n    try:\n        while data:\n            data = data[os.write(2, data):]\n    except OSError:\n        pass',
     ('R47 标准输入与标准错误均关闭时 Git 警告不写入复用的 fd 2 管道（绿例仍退 0）',),
     ('探针:08_cli_fault_full_stderr',)),
    ('R46 Git 子进程直接继承标准错误导致断管时普通警告误退 2',
     '    try:\n        proc = spawn_process(argv, deadline=deadline)\n    except subprocess.TimeoutExpired:\n        raise Fault("GIT", args[0], "git 启动超时")\n    try:\n        out, err = _communicate_unreaped(proc, data, deadline, capture_err=capture_err)\n        wait_and_cleanup_group(proc, deadline)\n',
     '    try:\n        proc = spawn_process(argv, stderr=subprocess.PIPE if capture_err else None, deadline=deadline)\n    except subprocess.TimeoutExpired:\n        raise Fault("GIT", args[0], "git 启动超时")\n    try:\n        out, err = _communicate_unreaped(proc, data, deadline, capture_err=capture_err)\n        wait_and_cleanup_group(proc, deadline)\n',
     ('R46 绿例遇标准错误管道断开且 Git 输出警告时仍返回退出码 0 与绿行',),
     ()),
    ('R43 旧版 HEAD 回退只认带空格的 ref: 漏掉无空格与制表符',
     '    if raw.startswith(b"ref:"):\n        target = raw[4:].strip()',
     '    if raw.startswith(b"ref: "):\n        target = raw[5:].strip()',
     ('探针:00c_old_head_single_hop',),
     ()),
    ('R41 HEAD 递归解析把链式失效符号引用误报为 BAD_REV',
     '        rc, out = git(gitdir, b"symbolic-ref", b"--no-recurse", b"--quiet", b"HEAD", ok=(0, 1))',
     '        rc, out = git(gitdir, b"symbolic-ref", b"--quiet", b"HEAD", ok=(0, 1))',
     ('R41 HEAD 经链式符号引用指向已删除分支报 GIT（单跳保留直接目标）',),
     ('R63 真实 Git：HEAD 指向 FIFO 引用时解析 HEAD 在核验阶段即报 GIT 不阻塞',)),
    ('R40 HFS 忽略集多收 U+00AD 误拒合法根树名',
     '        if pos + 3 <= n and name[pos:pos + 3] in HFS_IGNORABLE_BYTES:\n            pos += 3\n            continue\n',
     '        if pos + 3 <= n and name[pos:pos + 3] in HFS_IGNORABLE_BYTES:\n            pos += 3\n            continue\n        if pos + 2 <= n and name[pos:pos + 2] == b"\\xc2\\xad":\n            pos += 2\n            continue\n',
     ('R40 根树含 U+00AD 软连字符的合法文件名 .g\\u00adit 不得误拒',),
     ()),
    ('R39 损坏松散引用误报为 BAD_REV',
     '        sym_rc, _ = git(gitdir, b"symbolic-ref", b"--quiet", ref, ok=(0, 1))\n',
     '        sym_rc = 1\n',
     ('R40 符号引用指向已删除分支报 GIT 而非 BAD_REV',),
     ()),
    ('R39 非法引用名 foo.lock 误报为 GIT',
     '    cf_rc, _ = git(None, b"check-ref-format", ref, ok=(0, 1))\n    if cf_rc:\n        raise Fault("BAD_REV", orig, "解析不出提交")\n',
     '',
     ('R39 非法引用名 refs/heads/foo.lock 报 BAD_REV 而非 GIT',),
     ()),
    ('R40 失效符号引用误报为 BAD_REV',
     '        if sym_rc == 0 or not missing_ref:',
     '        if not missing_ref:',
     ('R40 符号引用指向已删除分支报 GIT 而非 BAD_REV',),
     ()),
    ('R45 带警告前缀的缺失引用误报为 GIT',
     '        err_lines = [line for line in err.splitlines() if line]\n        missing_ref = bool(err_lines) and err_lines[-1] == b"fatal: \'%s\' - not a valid ref" % ref and all(\n            line.startswith((b"warning:", b"hint:")) for line in err_lines[:-1])',
     '        missing_ref = err.strip() == b"fatal: \'%s\' - not a valid ref" % ref',
     ('R45 健康仓库带配置弃用警告时不存在的引用仍报 BAD_REV 而非 GIT',),
     ()),
    ('R38 悬空引用（引用存在但目标对象缺失）误报为 BAD_REV',
     '        if sym_rc == 0 or not missing_ref:\n            raise Fault("GIT", ref, "引用指向缺失对象、符号引用失效或仓库损坏")\n',
     '',
     ('R38 引用存在但目标对象缺失报 GIT 而非 BAD_REV',),
     ()),
    ('R8 Git 不设 packedGitLimit',
     'b"-c", b"core.packedGitLimit=256m", ',
     '',
     ('R8 直接引用可用',),
     ()),
    ('R8 完整引用解引用附注标签',
     'b"show-ref", b"--verify", b"--hash", b"--", ref',
     'b"show-ref", b"--verify", b"--hash", b"--dereference", b"--", ref',
     ('R8 不解引用附注标签（完整引用）',),
     ()),
    ('R36 单引用查询退化为前缀匹配 for-each-ref',
     '    rc, out, err = git(gitdir, b"show-ref", b"--verify", b"--hash", b"--", ref, ok=(0, 128), capture_err=True)\n    if rc:\n        # 仅凭 O(1) 单引用接口区分缺失与损坏，不调用 rev-parse 或 for-each-ref：\n        # 1) symbolic-ref --quiet 退 128 表示引用文件损坏，退 0 表示符号引用存在但目标分支缺失或损坏；\n        # 2) show-ref 在引用存在但对象缺失时报 bad ref；只有精确报 "\'<ref>\' - not a valid ref" 且非符号引用才判 BAD_REV。\n        sym_rc, _ = git(gitdir, b"symbolic-ref", b"--quiet", ref, ok=(0, 1))\n        err_lines = [line for line in err.splitlines() if line]\n        missing_ref = bool(err_lines) and err_lines[-1] == b"fatal: \'%s\' - not a valid ref" % ref and all(\n            line.startswith((b"warning:", b"hint:")) for line in err_lines[:-1])\n        if sym_rc == 0 or not missing_ref:\n            raise Fault("GIT", ref, "引用指向缺失对象、符号引用失效或仓库损坏")\n        raise Fault("BAD_REV", orig, "解析不出提交")',
     '    _, out = git(gitdir, b"for-each-ref", b"--format=%(objectname)", b"--", ref)\n    if not out:\n        raise Fault("BAD_REV", orig, "解析不出提交")',
     ('R36 单引用查询不用 for-each-ref 且拒绝仅有下级引用的前缀',),
     ()),
    ('R48 受管条目形状检查推迟到子树展开之后',
     '                        if check_shape:\n                            shape_entry(sub, mode, shape_seen, red)\n',
     '',
     ('R48 非规范目录模式指向缺失子树：先报 MODE 再退 2',),
     ()),
    ('R49 端点根树跳过 parent 头校验',
     '    base_tree, _ = parse_commit_headers(base, endpoint_bodies[base][1].tobytes())\n',
     '    raw_b = endpoint_bodies[base][1].tobytes()\n    first_b = raw_b.find(b"\\n")\n    base_tree = raw_b[5:first_b].lower()\n',
     ('R49 base 的 parent 头畸形且 head 为正常子提交时报 GIT',),
     ()),
    ('R49 模式违规时跳过超长路径检查',
     '    if too_long:\n        red("PATH_GRAMMAR", path, "路径超过 %d 字节或路径段超过 %d 字节" %\n            (MAX_REL_PATH_BYTES, MAX_SEGMENT_BYTES))\n        return\n    if not all(SEGMENT.fullmatch(s) for s in parts):\n        red("PATH_GRAMMAR", path, "路径段不合 ASCII 白名单文法")\n        return\n    twin = seen.setdefault(rel.lower(), rel)\n    if twin != rel:\n        red("PATH_GRAMMAR", path, "与 %s 只差大小写" % twin.decode())\n    if bad_mode:\n        return\n',
     '    if bad_mode:\n        return\n    if too_long:\n        red("PATH_GRAMMAR", path, "路径超过 %d 字节或路径段超过 %d 字节" %\n            (MAX_REL_PATH_BYTES, MAX_SEGMENT_BYTES))\n        return\n    if not all(SEGMENT.fullmatch(s) for s in parts):\n        red("PATH_GRAMMAR", path, "路径段不合 ASCII 白名单文法")\n        return\n    twin = seen.setdefault(rel.lower(), rel)\n    if twin != rel:\n        red("PATH_GRAMMAR", path, "与 %s 只差大小写" % twin.decode())\n',
     ('R49 非规范模式超长目录剪枝时同时报告 MODE 与 PATH_GRAMMAR',),
     ()),
    ('R89 模式违规时跳过路径文法与大小写冲突检查',
     '    if not all(SEGMENT.fullmatch(s) for s in parts):\n        red("PATH_GRAMMAR", path, "路径段不合 ASCII 白名单文法")\n        return\n    twin = seen.setdefault(rel.lower(), rel)\n    if twin != rel:\n        red("PATH_GRAMMAR", path, "与 %s 只差大小写" % twin.decode())\n    if bad_mode:\n        return\n',
     '    if bad_mode:\n        return\n    if not all(SEGMENT.fullmatch(s) for s in parts):\n        red("PATH_GRAMMAR", path, "路径段不合 ASCII 白名单文法")\n        return\n    twin = seen.setdefault(rel.lower(), rel)\n    if twin != rel:\n        red("PATH_GRAMMAR", path, "与 %s 只差大小写" % twin.decode())\n',
     ('R89 可执行文件含空格路径同时报 MODE 与 PATH_GRAMMAR', 'R89 可执行文件与既有文件仅差大小写同时报 MODE 与 PATH_GRAMMAR'),
     ()),
    ('R8 Git 不经 prlimit',
     '    argv = [PRLIMIT, b"--as=%d:%d" % (eff_soft, eff_hard), b"--", *argv]\n    return argv, True',
     '    return argv, False',
     ('R8 Git 限额 failed：中止，不降级',),
     ()),
    ('R9 Git 软限额抬高到硬限额',
     '(eff_soft, eff_hard)',
     '(eff_hard, eff_hard)',
     ('R9 预检 Git 继承 512 MiB 地址空间软限额',),
     ()),
    ('R57 非 Linux 平台未拒绝运行预检',
     '    if sys.platform != "linux":\n        raise Fault("GIT", b"prlimit", "预检仅支持在具备 /usr/bin/prlimit 内存硬限额的 Linux 环境运行")\n',
     '    if False:\n        pass\n',
     ('R57 非 Linux 平台（模拟 darwin 含 SIGALRM）输出 prlimit GIT 故障并退 2 且不启动 Git',),
     ()),
    ('R58 模块顶层无条件导入 resource 导致 Windows 启动失败退 1',
     'import errno\nimport os\nimport re\n',
     'import errno\nimport os\nimport re\nimport resource\n',
     ('R57/R66 非 Linux 平台（模拟无 resource/poll/SIGALRM 的 Windows）阻塞 stderr 直接退 2 且不启动 Git', '探针:13d_no_sigalrm_full_stderr'),
     ()),
    ('R57 未核对松散引用真实大小写',
     '    verify_loose_ref_case(gitdir, ref, orig, git_ver)\n',
     '    pass\n',
     ('R60 真实 Git：含双斜杠符号链接 refs/tags/SymSlash 闭环报 GIT',),
     ('R62 真实 Git：FIFO 松散引用在调用 Git 前即拒并报 GIT 不阻塞', 'R63 真实 Git：HEAD 指向 FIFO 引用时解析 HEAD 在核验阶段即报 GIT 不阻塞', 'R63 旧版 Git 2.38：HEAD 指向 FIFO 引用时解析 HEAD 不先递归 symbolic-ref 报 GIT 不阻塞')),
    ('R58 非标准符号链接引用直接放行未报 GIT',
     '            # 仅接受 Git 标准的 refs/... 符号链接引用；非标准文件系统符号链接不跟随打开，直接闭环报 GIT 退 2。\n            if is_symlink_symref(target):\n                cur_ref = target\n                continue\n            raise Fault("GIT", cur_ref, "松散引用为非标准文件系统符号链接，无法核验")\n',
     '            if is_symlink_symref(target):\n                cur_ref = target\n                continue\n            return\n',
     ('R60 真实 Git：含双斜杠符号链接 refs/tags/SymSlash 闭环报 GIT',),
     ()),
    ('R59 符号链接相对目标 HEAD 或 ./refs/ 误按仓库符号引用解析',
     '            # 仅接受 Git 标准的 refs/... 符号链接引用；非标准文件系统符号链接不跟随打开，直接闭环报 GIT 退 2。\n            if is_symlink_symref(target):\n                cur_ref = target\n                continue\n            raise Fault("GIT", cur_ref, "松散引用为非标准文件系统符号链接，无法核验")\n',
     '            if target.startswith(b"./"):\n                target = target[2:]\n            if target == b"HEAD":\n                head_target = direct_head_target(gitdir, git_ver)\n                if head_target is None:\n                    return\n                cur_ref = head_target\n                continue\n            if is_symlink_symref(target):\n                cur_ref = target\n                continue\n            raise Fault("GIT", cur_ref, "松散引用为非标准文件系统符号链接，无法核验")\n',
     ('探针:00a_ref_case_symlink',),
     ()),
    ('R60 符号链接仅看 refs/ 前缀而不验 check-ref-format',
     '    rc, _ = git(None, b"check-ref-format", target, ok=(0, 1))\n    return rc == 0\n',
     '    return True\n',
     ('R60 真实 Git：以 refs/ 开头但非法引用名符号链接 refs/tags/SymLockOid 闭环报 GIT',),
     ()),
    ('R61 commondir 只剥离单个换行导致多换行链接工作树误报 GIT',
     '    # Git 读取 commondir 时剥离末尾所有连续 CR/LF（不剥离空格或制表符）。\n    rel = raw.rstrip(b"\\r\\n")\n',
     '    rel = raw[:-1] if raw.endswith(b"\\n") else raw\n    if rel.endswith(b"\\r"):\n        rel = rel[:-1]\n',
     ('R61 真实 Git：commondir 末尾含连续 CR/LF 的链接工作树正常放行',),
     ()),
    ('R61 引用目录路径含符号链接未拦截',
     '            if stat.S_ISLNK(st.st_mode):\n                raise Fault("GIT", ref, "引用目录路径含符号链接或非真实目录，无法核验")\n',
     '            if False:\n                pass\n',
     ('R61 真实 Git：含符号链接中间目录 refs/tags/sym-dir/Release 闭环报 GIT',),
     ()),
    ('R62 仅查完整松散路径导致打包引用绕过父目录符号链接拦截',
     '    cur = base_dir\n    case_mismatch = False\n',
     '    if not os.path.lexists(os.path.join(base_dir, *parts)):\n        return None\n    cur = base_dir\n    case_mismatch = False\n',
     ('R62 真实 Git：打包引用路径经过符号链接中间目录 refs/tags/sym-dir-packed/packed-only 闭环报 GIT',),
     ()),
    ('R62 分离 HEAD 分支前未先核验 HEAD 文件类型',
     '    is_link, link = check_head_entry(gitdir)\n    if git_ver >= (2, 39, 0):\n',
     '    if git_ver >= (2, 39, 0):\n        rc, out = git(gitdir, b"symbolic-ref", b"--no-recurse", b"--quiet", b"HEAD", ok=(0, 1))\n        return out.strip() if rc == 0 else None\n    is_link, link = check_head_entry(gitdir)\n    if False:\n',
     ('探针:00d_nonstd_head_symlink',),
     ()),
    ('R62 松散引用核验放在 show-ref 之后导致 FIFO 阻塞',
     '    verify_loose_ref_case(gitdir, ref, orig, git_ver)\n    rc, out, err = git(gitdir, b"show-ref", b"--verify", b"--hash", b"--", ref, ok=(0, 128), capture_err=True)\n',
     '    rc, out, err = git(gitdir, b"show-ref", b"--verify", b"--hash", b"--", ref, ok=(0, 128), capture_err=True)\n    verify_loose_ref_case(gitdir, ref, orig, git_ver)\n',
     ('R62 真实 Git：FIFO 松散引用在调用 Git 前即拒并报 GIT 不阻塞',),
     ('R62 真实 Git：FIFO 松散引用在调用 Git 前即拒并报 GIT 不阻塞', 'R63 真实 Git：HEAD 指向 FIFO 引用时解析 HEAD 在核验阶段即报 GIT 不阻塞', 'R63 旧版 Git 2.38：HEAD 指向 FIFO 引用时解析 HEAD 不先递归 symbolic-ref 报 GIT 不阻塞')),
    ('R62 commondir 未先核验普通文件类型',
     '    if not stat.S_ISREG(st.st_mode):\n        raise Fault("GIT", common_file, "commondir 不是普通文件，无法核验")\n    try:\n        with open(common_file, "rb",\n                  opener=lambda p, f: _open_reg(p, f, nofollow=True, fault_obj=common_file, fault_msg="commondir 不是普通文件，无法核验")) as f:\n',
     '    try:\n        with open(common_file, "rb") as f:\n',
     ('R62 真实 Git：FIFO commondir 在打开前即拒并报 GIT 不阻塞',),
     ('R62 真实 Git：FIFO commondir 在打开前即拒并报 GIT 不阻塞', '探针:13c_open_reg_toctou')),
    ('R62 git 子进程调用未设超时上限',
     '        out, err = _communicate_unreaped(proc, data, deadline, capture_err=capture_err)\n        wait_and_cleanup_group(proc, deadline)\n',
     '        out, err = _communicate_unreaped(proc, data, time.monotonic() + 3600, capture_err=capture_err)\n        wait_and_cleanup_group(proc, time.monotonic() + 3600)\n',
     ('探针:01_git_timeout',),
     ('探针:01_git_timeout', '探针:09b_sigterm_waitpid_lock', '探针:09c_sigterm_timeout_cleanup', '探针:13a_sigchld_echild')),
    ('R63 超时或中止时只杀外层壳进程不清理进程组导致孙子进程残留',
     '            reaped = False\n            pg_cleared = False\n            if owned:\n                try:\n                    os.killpg(proc.pid, signal.SIGKILL)\n                    pg_cleared = True\n                except OSError as e:\n',
     '            reaped = False\n            pg_cleared = False\n            if owned:\n                try:\n                    proc.kill()\n                    pg_cleared = True\n                except OSError as e:\n',
     ('探针:01_git_timeout',),
     ()),
    ('R63 CatFileStream 读取等待未设超时上限',
     '        events = self.sel.select(rem)\n        if not events:\n            raise Fault("GIT", b"cat-file", "cat-file 执行超时")\n',
     '        events = self.sel.select()\n',
     ('探针:02_cf_query_timeout',),
     ('探针:02_cf_query_timeout',)),
    ('R63 CatFileStream 关闭等待 proc.wait 未设超时上限',
     '                try:\n                    rc = wait_and_cleanup_group(proc, deadline)\n                except subprocess.TimeoutExpired:\n                    raise Fault("GIT", b"cat-file", "cat-file 退出等待超时")\n',
     '                rc = proc.wait()\n',
     ('探针:04_cf_close_wait',),
     ('探针:04_cf_close_wait',)),
    ('R64 forward_stderr 阻塞写入满管道导致超时失效',
     '    written, err = _write_bounded(ERR_FD, data, deadline=limit)\n    elapsed = max(0.0, time.monotonic() - t0)\n    if written > 0:\n        STDERR_NEEDS_LF = data[written - 1:written] != b"\\n"\n    if err is not None and err.errno in (errno.EPIPE, errno.EBADF):\n        STDERR_FORWARD_MUTED = True\n    else:\n        STDERR_FORWARD_WAIT_SPENT += max(elapsed, 0.005) if err is not None else elapsed\n        if STDERR_FORWARD_WAIT_SPENT >= STDERR_FORWARD_TOTAL_BUDGET_SEC:\n            STDERR_FORWARD_MUTED = True\n',
     '    try:\n        while data:\n            data = data[os.write(ERR_FD, data):]\n    except OSError:\n        pass\n',
     ('探针:05a_r64_forward_stderr_blocking',),
     ('探针:05a_r64_forward_stderr_blocking', '探针:05_full_stderr_pipe', '探针:08_cli_fault_full_stderr')),
    ('R119 forward_stderr 未限制全进程累计转发等待预算导致满管道多块诊断耗尽 Git 超时',
     '    rem_budget = STDERR_FORWARD_TOTAL_BUDGET_SEC - STDERR_FORWARD_WAIT_SPENT\n    if rem_budget <= 0:\n        STDERR_FORWARD_MUTED = True\n        return\n    t0 = time.monotonic()\n    cap = t0 + min(STDERR_FORWARD_TIMEOUT_SEC, rem_budget)\n    limit = cap if deadline is None else min(deadline, cap)\n    written, err = _write_bounded(ERR_FD, data, deadline=limit)\n    elapsed = max(0.0, time.monotonic() - t0)\n    if written > 0:\n        STDERR_NEEDS_LF = data[written - 1:written] != b"\\n"\n    if err is not None and err.errno in (errno.EPIPE, errno.EBADF):\n        STDERR_FORWARD_MUTED = True\n    else:\n        STDERR_FORWARD_WAIT_SPENT += max(elapsed, 0.005) if err is not None else elapsed\n        if STDERR_FORWARD_WAIT_SPENT >= STDERR_FORWARD_TOTAL_BUDGET_SEC:\n            STDERR_FORWARD_MUTED = True\n',
     '    cap = time.monotonic() + STDERR_FORWARD_TIMEOUT_SEC\n    limit = cap if deadline is None else min(deadline, cap)\n    written, _ = _write_bounded(ERR_FD, data, deadline=limit)\n    if written > 0:\n        STDERR_NEEDS_LF = data[written - 1:written] != b"\\n"\n',
     ('探针:05_full_stderr_pipe',),
     ()),
    ('R120 forward_stderr 仅在写失败时扣减累计预算导致慢速间歇读取耗尽 Git 超时',
     '    if err is not None and err.errno in (errno.EPIPE, errno.EBADF):\n        STDERR_FORWARD_MUTED = True\n    else:\n        STDERR_FORWARD_WAIT_SPENT += max(elapsed, 0.005) if err is not None else elapsed\n        if STDERR_FORWARD_WAIT_SPENT >= STDERR_FORWARD_TOTAL_BUDGET_SEC:\n            STDERR_FORWARD_MUTED = True\n',
     '    if err is not None:\n        if err.errno in (errno.EPIPE, errno.EBADF):\n            STDERR_FORWARD_MUTED = True\n        else:\n            STDERR_FORWARD_WAIT_SPENT += max(elapsed, 0.005)\n            if STDERR_FORWARD_WAIT_SPENT >= STDERR_FORWARD_TOTAL_BUDGET_SEC:\n                STDERR_FORWARD_MUTED = True\n',
     ('探针:05_full_stderr_pipe',),
     ()),
    ('R121 resolve(HEAD) 解析目标分支后未复核 HEAD 快照一致性导致并发切分支审错提交',
     '            oid = lookup_ref(repo, target, rev, oid_len, git_ver)\n            # 尽最大努力复核符号 HEAD：先后核对直接目标与当前 show-ref --verify --hash HEAD 一致，\n            # 捕获可观测的并发切分支或目标前移；文件引用后端无锁跨文件读无法提供全原子快照，\n            # 严格快照隔离须由调用方传入不可变完整提交对象名（见 README）。\n            if direct_head_target(repo, git_ver) != target:\n                raise Fault("GIT", b"HEAD", "解析期间 HEAD 目标发生变更，拒绝采信不一致快照")\n            rc_h, out_h = git(repo, b"show-ref", b"--verify", b"--hash", b"--", b"HEAD", ok=(0, 128))\n            if rc_h or not out_h.endswith(b"\\n") or out_h.count(b"\\n") != 1 or out_h[:-1] != oid:\n                raise Fault("GIT", b"HEAD", "解析期间 HEAD 指向的提交发生变更，拒绝采信不一致快照")\n            return oid\n',
     '            return lookup_ref(repo, target, rev, oid_len, git_ver)\n',
     ('探针:00c_old_head_single_hop',),
     ()),
    ('R122 resolve(HEAD) 解析分离 HEAD 未单次原子读取 .git/HEAD 导致并发切分支绕过引用核验',
     '        # 分离 HEAD 以 O_NOFOLLOW 单次读取 .git/HEAD 在同一快照内同时核验分离形态与完整对象名，\n        # 随后仅对不可变对象名执行 cat-file -e 核验存在性，不再二次读取 HEAD。\n        oid = _read_detached_head_oid(repo, oid_len)\n        rc_e, _ = git(repo, b"cat-file", b"-e", oid, ok=(0, 1))\n        if rc_e:\n            raise Fault("GIT", b"HEAD", "分离 HEAD 指向缺失对象或仓库损坏")\n        return oid\n',
     '        rc, out = git(repo, b"show-ref", b"--verify", b"--hash", b"--", b"HEAD", ok=(0, 128))\n        if rc:\n            raise Fault("GIT", b"HEAD", "分离 HEAD 指向缺失对象或仓库损坏")\n        return out[:-1]\n',
     ('探针:00c_old_head_single_hop',),
     ()),
    ('R64 main 未注册 SIGTERM 清理处理器导致外部取消时残留 Git 进程组',
     '            for sig in CANCEL_SIGNALS:\n                try:\n                    signal.signal(sig, _raise_cancel)\n                    if hasattr(signal, "siginterrupt"):\n                        signal.siginterrupt(sig, True)\n                except (OSError, ValueError) as e:\n                    raise Fault("GIT", b"cancel", "无法注册取消信号处理器（%s），拒绝启动 Git 子进程" % (getattr(e, "strerror", None) or e))\n',
     '            pass\n',
     ('探针:06_sigterm_cleanup',),
     ()),
    ('R95 main 遇到继承 SIG_IGN 时跳过取消信号处理器注册导致 SIGTERM 失效',
     '                    signal.signal(sig, _raise_cancel)\n                    if hasattr(signal, "siginterrupt"):\n                        signal.siginterrupt(sig, True)\n',
     '                    if signal.getsignal(sig) != signal.SIG_IGN:\n                        signal.signal(sig, _raise_cancel)\n                        if hasattr(signal, "siginterrupt"):\n                            signal.siginterrupt(sig, True)\n',
     ('探针:06_sigterm_cleanup',),
     ()),
    ('R96 main 启动前未解除继承的取消信号屏蔽导致被屏蔽 SIGTERM 无法送达',
     '            if CANCEL_SIGNALS:\n                if not hasattr(signal, "pthread_sigmask"):\n                    raise Fault("GIT", b"cancel", "运行环境缺少 pthread_sigmask，无法确保取消信号可送达，拒绝启动 Git 子进程")\n                try:\n                    signal.pthread_sigmask(signal.SIG_UNBLOCK, CANCEL_SIGNALS)\n                except OSError as e:\n                    raise Fault("GIT", b"cancel", "无法解除取消信号屏蔽（%s），拒绝启动 Git 子进程" % (e.strerror or e))\n',
     '            pass\n',
     ('探针:06_sigterm_cleanup',),
     ()),
    ('R97 main 最终清理期未检查待决取消信号且恢复 SIG_IGN 导致清理期 SIGTERM 被吞并报绿',
     '            if not hasattr(signal, "sigpending"):\n                if cleanup_fault is None:\n                    cleanup_fault = Fault("GIT", b"cancel", "运行环境缺少 sigpending，无法核验清理期取消信号")\n            else:\n                try:\n                    pending = signal.sigpending() & set(CANCEL_SIGNALS)\n                except OSError as e:\n                    if cleanup_fault is None:\n                        cleanup_fault = Fault("GIT", b"cancel", "核验清理期取消信号失败（%s）" % (e.strerror or e))\n                else:\n                    for sig in CANCEL_SIGNALS:\n                        if sig in pending:\n                            _IN_CANCEL_CLEANUP = True\n                            raise CancelledBySignal(sig)\n',
     '            for _s in CANCEL_SIGNALS:\n                try:\n                    signal.signal(_s, signal.SIG_IGN)\n                except (OSError, ValueError):\n                    pass\n',
     ('探针:06_sigterm_cleanup',),
     ()),
    ('R112 _raise_cancel 未在首个取消信号时锁存取消态导致二次信号打断清理与退栈',
     'def _raise_cancel(signum, _frame):\n    global _IN_CANCEL_CLEANUP\n    if not _IN_CANCEL_CLEANUP:\n        _IN_CANCEL_CLEANUP = True\n        raise CancelledBySignal(signum)\n',
     'def _raise_cancel(signum, _frame):\n    if not _IN_CANCEL_CLEANUP:\n        raise CancelledBySignal(signum)\n',
     ('探针:06_sigterm_cleanup',),
     ()),
    ('R98 main 输出前将取消信号恢复为 SIG_IGN 导致 stdout 背压期间 SIGTERM 被吞并报绿',
     '        if reds:\n            red_deadline = time.monotonic() + RED_EMIT_TOTAL_BUDGET_SEC\n            for code, obj, msg in sorted(reds):\n                if time.monotonic() >= red_deadline:\n                    break\n                if emit(OUT_FD, b"RED", code, obj, msg, idle_timeout=STDOUT_WRITE_TIMEOUT_SEC,\n                        deadline=red_deadline) is not None:\n                    break\n        if fault is None and not reds:\n            err = emit(OUT_FD, b"GREEN", "OK", head, "role=" + (role.decode() if role else "-"),\n                       idle_timeout=STDOUT_WRITE_TIMEOUT_SEC, commit_on_full_write=True)\n',
     '        for _s in CANCEL_SIGNALS:\n            try:\n                signal.signal(_s, signal.SIG_IGN)\n            except (OSError, ValueError):\n                pass\n        if reds:\n            red_deadline = time.monotonic() + RED_EMIT_TOTAL_BUDGET_SEC\n            for code, obj, msg in sorted(reds):\n                if time.monotonic() >= red_deadline:\n                    break\n                if emit(OUT_FD, b"RED", code, obj, msg, idle_timeout=STDOUT_WRITE_TIMEOUT_SEC,\n                        deadline=red_deadline) is not None:\n                    break\n        if fault is None and not reds:\n            err = emit(OUT_FD, b"GREEN", "OK", head, "role=" + (role.decode() if role else "-"),\n                       idle_timeout=STDOUT_WRITE_TIMEOUT_SEC, commit_on_full_write=True)\n',
     ('探针:06_sigterm_cleanup',),
     ()),
    ('R105 main 绿行完整写出后遇写后恢复失败仍矛盾追加 FAULT 并退 2',
     '            err = emit(OUT_FD, b"GREEN", "OK", head, "role=" + (role.decode() if role else "-"),\n                       idle_timeout=STDOUT_WRITE_TIMEOUT_SEC, commit_on_full_write=True)\n',
     '            err = emit(OUT_FD, b"GREEN", "OK", head, "role=" + (role.decode() if role else "-"),\n                       idle_timeout=STDOUT_WRITE_TIMEOUT_SEC, commit_on_full_write=False)\n',
     ('探针:07_blocking_pipe_sigalrm',),
     ()),
    ('R109 main 写出绿行期间屏蔽并忽略取消信号导致写后或背压排空期 SIGTERM 被吞并报绿',
     '        if fault is None and not reds:\n            err = emit(OUT_FD, b"GREEN", "OK", head, "role=" + (role.decode() if role else "-"),\n                       idle_timeout=STDOUT_WRITE_TIMEOUT_SEC, commit_on_full_write=True)\n            if err is None:\n                return 0\n',
     '        if fault is None and not reds:\n            if CANCEL_SIGNALS:\n                signal.pthread_sigmask(signal.SIG_BLOCK, CANCEL_SIGNALS)\n            err = emit(OUT_FD, b"GREEN", "OK", head, "role=" + (role.decode() if role else "-"),\n                       idle_timeout=STDOUT_WRITE_TIMEOUT_SEC, commit_on_full_write=True)\n            if err is None:\n                for _s in CANCEL_SIGNALS:\n                    signal.signal(_s, signal.SIG_IGN)\n                return 0\n            if CANCEL_SIGNALS:\n                signal.pthread_sigmask(signal.SIG_UNBLOCK, CANCEL_SIGNALS)\n',
     ('探针:07_blocking_pipe_sigalrm',),
     ()),
    ('R115 main 清理后未将取消信号交回 SIG_DFL 导致 atexit 期间 SIGTERM 被吞成退 0',
     '            if block_ok and not ACTIVE_PROCS:\n                for sig in CANCEL_SIGNALS:\n                    try:\n                        signal.signal(sig, signal.SIG_DFL)\n                    except (OSError, ValueError) as e:\n                        if cleanup_fault is None:\n                            cleanup_fault = Fault("GIT", b"cancel", "交回取消信号默认处置失败（%s）" % (getattr(e, "strerror", None) or e))\n',
     '            pass\n',
     ('探针:07_blocking_pipe_sigalrm',),
     ()),
    ('R116 main 在解除屏蔽后才切回 SIG_DFL 且吞掉切换失败引入竞态与误退 0',
     '            if block_ok and not ACTIVE_PROCS:\n                for sig in CANCEL_SIGNALS:\n                    try:\n                        signal.signal(sig, signal.SIG_DFL)\n                    except (OSError, ValueError) as e:\n                        if cleanup_fault is None:\n                            cleanup_fault = Fault("GIT", b"cancel", "交回取消信号默认处置失败（%s）" % (getattr(e, "strerror", None) or e))\n            try:\n                signal.pthread_sigmask(signal.SIG_UNBLOCK, CANCEL_SIGNALS)\n            except (AttributeError, OSError) as e:\n                if cleanup_fault is None:\n                    cleanup_fault = Fault("GIT", b"sigmask", "恢复取消信号可送达状态失败（%s）" % (getattr(e, "strerror", None) or e))\n',
     '            try:\n                signal.pthread_sigmask(signal.SIG_UNBLOCK, CANCEL_SIGNALS)\n            except (AttributeError, OSError) as e:\n                if cleanup_fault is None:\n                    cleanup_fault = Fault("GIT", b"sigmask", "恢复取消信号可送达状态失败（%s）" % (getattr(e, "strerror", None) or e))\n            for sig in CANCEL_SIGNALS:\n                try:\n                    signal.signal(sig, signal.SIG_DFL)\n                except (OSError, ValueError):\n                    pass\n',
     ('探针:07_blocking_pipe_sigalrm',),
     ()),
    ('R91 清理失败残留活跃进程组时仍将取消信号交回 SIG_DFL 导致跳过取消清理重试',
     '            if block_ok and not ACTIVE_PROCS:\n                for sig in CANCEL_SIGNALS:\n',
     '            if block_ok:\n                for sig in CANCEL_SIGNALS:\n',
     ('探针:07_blocking_pipe_sigalrm',),
     ()),
    ('R94 main 吞掉取消信号处理器注册失败仍继续启动 Git 子进程',
     '                except (OSError, ValueError) as e:\n                    raise Fault("GIT", b"cancel", "无法注册取消信号处理器（%s），拒绝启动 Git 子进程" % (getattr(e, "strerror", None) or e))\n',
     '                except (OSError, ValueError):\n                    pass\n',
     ('探针:06_sigterm_cleanup',),
     ()),
    ('R118 main 允许在 Linux PID 1 下运行导致交回 SIG_DFL 后取消信号被忽略并报绿',
     '            if sys.platform == "linux" and os.getpid() == 1:\n                raise Fault("GIT", b"pid1", "拒绝以 Linux PID 1 运行预检（PID 1 内核忽略 SIG_DFL 取消信号），请经 init 或外壳启动")\n',
     '            pass\n',
     ('探针:06_sigterm_cleanup',),
     ()),
    ('R90 main 取消处理器安装在 outer try 之前导致初始化阶段 SIGTERM 落成未捕获异常退 1',
     '    reds, fault, head, role = set(), None, b"", None\n    try:\n        try:\n            if sys.platform == "linux" and os.getpid() == 1:\n                raise Fault("GIT", b"pid1", "拒绝以 Linux PID 1 运行预检（PID 1 内核忽略 SIG_DFL 取消信号），请经 init 或外壳启动")\n            chld = getattr(signal, "SIGCHLD", None)\n            if chld is not None:\n                try:\n                    if signal.getsignal(chld) == signal.SIG_IGN:\n                        signal.signal(chld, signal.SIG_DFL)\n                except (OSError, ValueError):\n                    pass\n            for sig in CANCEL_SIGNALS:\n                try:\n                    signal.signal(sig, _raise_cancel)\n                    if hasattr(signal, "siginterrupt"):\n                        signal.siginterrupt(sig, True)\n                except (OSError, ValueError) as e:\n                    raise Fault("GIT", b"cancel", "无法注册取消信号处理器（%s），拒绝启动 Git 子进程" % (getattr(e, "strerror", None) or e))\n            if CANCEL_SIGNALS:\n                if not hasattr(signal, "pthread_sigmask"):\n                    raise Fault("GIT", b"cancel", "运行环境缺少 pthread_sigmask，无法确保取消信号可送达，拒绝启动 Git 子进程")\n                try:\n                    signal.pthread_sigmask(signal.SIG_UNBLOCK, CANCEL_SIGNALS)\n                except OSError as e:\n                    raise Fault("GIT", b"cancel", "无法解除取消信号屏蔽（%s），拒绝启动 Git 子进程" % (e.strerror or e))\n            args = [os.fsencode(a) for a in argv[1:]]\n            approved, args = (True, args[1:]) if args[:1] == [FLAG] else (False, args)\n',
     '    for sig in CANCEL_SIGNALS:\n        try:\n            signal.signal(sig, _raise_cancel)\n        except (OSError, ValueError):\n            pass\n    args = [os.fsencode(a) for a in argv[1:]]\n    approved, args = (True, args[1:]) if args[:1] == [FLAG] else (False, args)\n    reds, fault, head, role = set(), None, b"", None\n    try:\n        try:\n',
     ('探针:06_sigterm_cleanup',),
     ()),
    ('R89 main 清理阶段未捕获 SIG_SETMASK EPERM 导致基础设施故障覆盖退 2 并落成退 1',
     '        if old_mask is not None:\n            try:\n                signal.pthread_sigmask(signal.SIG_SETMASK, old_mask)\n            except (AttributeError, OSError) as e:\n                if first_err is None:\n                    first_err = Fault("GIT", b"sigmask", "恢复取消信号掩码失败（%s）" % (getattr(e, "strerror", None) or e))\n',
     '        if old_mask is not None:\n            signal.pthread_sigmask(signal.SIG_SETMASK, old_mask)\n',
     ('探针:13a_sigchld_echild',),
     ()),
    ('R91 main 取消路径解除屏蔽失败时缺少非零退 2 兜底导致隐式返回 None 退 0',
     '    # 若解除屏蔽或重新发信号失败导致进程未按原信号终止，按故障退 2，绝不隐式返回 None 退 0。\n    emit(ERR_FD, b"FAULT", "GIT", b"cancel", "取消信号无法按原信号终止，按故障中止",\n         idle_timeout=STDERR_FORWARD_TIMEOUT_SEC, leading_lf=STDERR_NEEDS_LF)\n    return 2\n',
     '    return None\n',
     ('探针:06_sigterm_cleanup',),
     ()),
    ('R92 main 在最终清理与信号掩码恢复之前写出绿行导致退 2 与绿行矛盾',
     '            try:\n                signal.pthread_sigmask(signal.SIG_UNBLOCK, CANCEL_SIGNALS)\n            except (AttributeError, OSError) as e:\n                if cleanup_fault is None:\n                    cleanup_fault = Fault("GIT", b"sigmask", "恢复取消信号可送达状态失败（%s）" % (getattr(e, "strerror", None) or e))\n        if cleanup_fault is not None and fault is None:\n            fault = cleanup_fault.args\n        if reds:\n            red_deadline = time.monotonic() + RED_EMIT_TOTAL_BUDGET_SEC\n            for code, obj, msg in sorted(reds):\n                if time.monotonic() >= red_deadline:\n                    break\n                if emit(OUT_FD, b"RED", code, obj, msg, idle_timeout=STDOUT_WRITE_TIMEOUT_SEC,\n                        deadline=red_deadline) is not None:\n                    break\n        if fault is None and not reds:\n            err = emit(OUT_FD, b"GREEN", "OK", head, "role=" + (role.decode() if role else "-"),\n                       idle_timeout=STDOUT_WRITE_TIMEOUT_SEC, commit_on_full_write=True)\n            if err is None:\n                return 0\n            fault = ("OUTPUT", b"stdout", "绿行写不出：%s" % (err.strerror or type(err).__name__))\n',
     '        if cleanup_fault is not None and fault is None:\n            fault = cleanup_fault.args\n        if reds:\n            red_deadline = time.monotonic() + RED_EMIT_TOTAL_BUDGET_SEC\n            for code, obj, msg in sorted(reds):\n                if time.monotonic() >= red_deadline:\n                    break\n                if emit(OUT_FD, b"RED", code, obj, msg, idle_timeout=STDOUT_WRITE_TIMEOUT_SEC,\n                        deadline=red_deadline) is not None:\n                    break\n        if fault is None and not reds:\n            err = emit(OUT_FD, b"GREEN", "OK", head, "role=" + (role.decode() if role else "-"),\n                       idle_timeout=STDOUT_WRITE_TIMEOUT_SEC, commit_on_full_write=True)\n            if err is None:\n                try:\n                    if CANCEL_SIGNALS:\n                        signal.pthread_sigmask(signal.SIG_UNBLOCK, CANCEL_SIGNALS)\n                except (AttributeError, OSError) as e:\n                    emit(ERR_FD, b"FAULT", "GIT", b"sigmask", "恢复取消信号可送达状态失败（%s）" % (getattr(e, "strerror", None) or e),\n                         idle_timeout=STDERR_FORWARD_TIMEOUT_SEC, leading_lf=STDERR_NEEDS_LF)\n                    return 2\n                return 0\n            fault = ("OUTPUT", b"stdout", "绿行写不出：%s" % (err.strerror or type(err).__name__))\n',
     ('探针:13a_sigchld_echild',),
     ()),
    ('R65 main 写最终 FAULT 行未使用有界写导致满 stderr 管道阻塞',
     '        if fault:\n            emit(ERR_FD, b"FAULT", *fault, idle_timeout=STDERR_FORWARD_TIMEOUT_SEC, leading_lf=STDERR_NEEDS_LF)\n',
     '        if fault:\n            emit(ERR_FD, b"FAULT", *fault)\n',
     ('R57/R66 非 Linux 平台（模拟无 resource/poll/SIGALRM 的 Windows）阻塞 stderr 直接退 2 且不启动 Git', '探针:08_cli_fault_full_stderr'),
     ('探针:08_cli_fault_full_stderr', '探针:13d_no_sigalrm_full_stderr')),
    ('R84 _write_bounded 未拒自定义 SIGALRM 处理器覆盖调用方处理器',
     'cur_handler in (signal.SIG_DFL, signal.SIG_IGN) and alrm not in cur_mask and alrm not in pending and not (cur_timer and cur_timer[0] > 0)',
     'alrm not in cur_mask and alrm not in pending and not (cur_timer and cur_timer[0] > 0)',
     ('探针:07_blocking_pipe_sigalrm',),
     ()),
    ('R85 _write_bounded 忽略已屏蔽或待处理 SIGALRM 吞掉调用方信号',
     'cur_handler in (signal.SIG_DFL, signal.SIG_IGN) and alrm not in cur_mask and alrm not in pending and not (cur_timer and cur_timer[0] > 0)',
     'cur_handler in (signal.SIG_DFL, signal.SIG_IGN) and not (cur_timer and cur_timer[0] > 0)',
     ('探针:07b_r85_sigalrm_blocked_pending',),
     ('探针:07b_r85_sigalrm_blocked_pending',)),
    ('R86 _write_bounded 覆盖调用方已启用的 ITIMER_REAL 导致定时器被篡改',
     'cur_handler in (signal.SIG_DFL, signal.SIG_IGN) and alrm not in cur_mask and alrm not in pending and not (cur_timer and cur_timer[0] > 0)',
     'cur_handler in (signal.SIG_DFL, signal.SIG_IGN) and alrm not in cur_mask and alrm not in pending',
     ('探针:07_blocking_pipe_sigalrm',),
     ()),
    ('R88 _write_bounded 缺少 setitimer 或 getitimer 时伪造空闲定时器仍借用 SIGALRM',
     '        can_itimer = itimer is not None and hasattr(signal, "setitimer")\n        can_pkill = hasattr(signal, "pthread_kill")\n        if can_itimer or can_pkill:\n            # 仅在调用方未占用 SIGALRM/ITIMER_REAL（无自定义处理器、无活动定时器、未被屏蔽且无待处理信号）\n            # 且具备单次内核 write(2) 与 siginterrupt 能力时才借用 SIGALRM；\n            # 定时器占用核验独立于能否启表，全部核验为只读且先于任何信号变更，无法确认空闲时拒绝借用。\n            try:\n                cur_handler = signal.getsignal(alrm)\n                if not (_get_libc_write() is not None and hasattr(signal, "siginterrupt") and itimer is not None and hasattr(signal, "getitimer") and hasattr(signal, "pthread_sigmask") and hasattr(signal, "sigpending")):\n                    sigalrm_free = False\n                else:\n                    cur_mask = signal.pthread_sigmask(signal.SIG_BLOCK, set())\n                    pending = signal.sigpending()\n                    cur_timer = signal.getitimer(itimer)\n',
     '        can_itimer = itimer is not None and hasattr(signal, "setitimer") and hasattr(signal, "getitimer")\n        can_pkill = hasattr(signal, "pthread_kill")\n        if can_itimer or can_pkill:\n            try:\n                cur_handler = signal.getsignal(alrm)\n                if not (_get_libc_write() is not None and hasattr(signal, "siginterrupt") and hasattr(signal, "pthread_sigmask") and hasattr(signal, "sigpending")):\n                    sigalrm_free = False\n                else:\n                    cur_mask = signal.pthread_sigmask(signal.SIG_BLOCK, set())\n                    pending = signal.sigpending()\n                    cur_timer = signal.getitimer(itimer) if can_itimer else (0.0, 0.0)\n',
     ('探针:07_blocking_pipe_sigalrm',),
     ()),
    ('R93 _write_bounded 用抛异常 SIGALRM 处理器导致写出后赋值前收到信号误判超时',
     '                written = _raw_write_once(fd, chunk)\n            except OSError as e:\n',
     '                class _MutWT(Exception):\n                    pass\n                signal.signal(alrm, lambda _s, _f: (_ for _ in ()).throw(_MutWT()))\n                try:\n                    written = _raw_write_once(fd, chunk)\n                finally:\n                    signal.signal(alrm, _noop_write_alarm)\n            except _MutWT:\n                if written <= 0:\n                    return total, OSError(errno.ETIMEDOUT, os.strerror(errno.ETIMEDOUT))\n            except OSError as e:\n',
     ('探针:07_blocking_pipe_sigalrm',),
     ()),
    ('R87 spawn_process 存在自定义 SIGCHLD 处理器时仍启动 Git 子进程',
     '        cur_chld = signal.getsignal(chld)\n        if cur_chld == signal.SIG_IGN:\n            signal.signal(chld, signal.SIG_DFL)\n        elif cur_chld != signal.SIG_DFL:\n            raise Fault("GIT", b"sigchld", "检测到非默认 SIGCHLD 处理器，无法保证子进程归属，拒绝启动 Git 子进程")\n',
     '        cur_chld = signal.getsignal(chld)\n        if cur_chld == signal.SIG_IGN:\n            signal.signal(chld, signal.SIG_DFL)\n',
     ('探针:13a_sigchld_echild',),
     ()),
    ('R65 write_bounded_fd 去掉 SIGALRM 定时中断导致阻塞写满挂起',
     '                        signal.setitimer(itimer, max(0.001, rem), _WRITE_ALARM_REPEAT_SEC)\n',
     '                        pass\n',
     ('R66 绿例遇已满阻塞 stdout 管道超时按 OUTPUT 退 2',),
     ('R66 绿例遇已满阻塞 stdout 管道超时按 OUTPUT 退 2', 'R66 红例遇已满阻塞 stdout 管道保留退 1 不阻塞', 'R66 红项加故障例遇已满阻塞 stdout 管道仍到达 FAULT 退 2', '探针:05a_r64_forward_stderr_blocking', '探针:05_full_stderr_pipe', '探针:07_blocking_pipe_sigalrm', '探针:08_cli_fault_full_stderr', '探针:11a_pipe_buf_atomic', '探针:12b_repeat_itimer', '探针:13e_setitimer_pkill_fallback', '探针:13g_both_refused', '探针:13g3a_r113_os_kill_fallback', '探针:13g3b_r113_watchdog_dual_fail')),
    ('R65 spawn_process 启动与登记期间未屏蔽取消信号导致刚启动进程组残留',
     '        if CANCEL_SIGNALS:\n            try:\n                old_mask = signal.pthread_sigmask(signal.SIG_BLOCK, CANCEL_SIGNALS)\n            except OSError as e:\n                raise Fault("GIT", b"sigmask", "运行环境拒绝屏蔽取消信号（%s），拒绝启动 Git 子进程" % (e.strerror or e))\n',
     '        old_mask = None\n',
     ('探针:09a_sigterm_popen_race',),
     ()),
    ('R82 spawn_process 吞掉 pthread_sigmask 的 EPERM 仍启动 Git 子进程',
     '            except OSError as e:\n                raise Fault("GIT", b"sigmask", "运行环境拒绝屏蔽取消信号（%s），拒绝启动 Git 子进程" % (e.strerror or e))\n',
     '            except OSError:\n                old_mask = None\n',
     ('探针:13a_sigchld_echild',),
     ()),
    ('R101 spawn_process 启动握手未受截止时间约束导致 exec 前停住挂死',
     '                if deadline is not None:\n                    rem = deadline - time.monotonic()\n                    if rem <= 0:\n                        raise subprocess.TimeoutExpired(argv, GIT_TIMEOUT_SEC)\n                    events = sel.select(rem)\n                    if not events:\n                        raise subprocess.TimeoutExpired(argv, GIT_TIMEOUT_SEC)\n                else:\n                    sel.select()\n',
     '                sel.select()\n',
     ('探针:09e1_r101_spawn_startup_timeout',),
     ('探针:09e1_r101_spawn_startup_timeout',)),
    ('R102 spawn_process 等待 exec 握手期间保持屏蔽取消信号导致启动卡住时无法响应 SIGTERM',
     '        sel = selectors.DefaultSelector()\n        try:\n            sel.register(ep_r, selectors.EVENT_READ)\n            while sel.get_map():\n                if deadline is not None:\n                    rem = deadline - time.monotonic()\n                    if rem <= 0:\n                        raise subprocess.TimeoutExpired(argv, GIT_TIMEOUT_SEC)\n                    events = sel.select(rem)\n                    if not events:\n                        raise subprocess.TimeoutExpired(argv, GIT_TIMEOUT_SEC)\n                else:\n                    sel.select()\n                chunk = os.read(ep_r, 4096)\n                if not chunk:\n                    sel.unregister(ep_r)\n                else:\n                    err_chunks.append(chunk)\n                    err_bytes += len(chunk)\n                    if err_bytes >= 4096:\n                        sel.unregister(ep_r)\n        finally:\n            sel.close()\n            _close_fd_quiet(ep_r); ep_r = None\n',
     '        _m102_mask = signal.pthread_sigmask(signal.SIG_BLOCK, CANCEL_SIGNALS) if CANCEL_SIGNALS else None\n        sel = selectors.DefaultSelector()\n        try:\n            sel.register(ep_r, selectors.EVENT_READ)\n            while sel.get_map():\n                if deadline is not None:\n                    rem = deadline - time.monotonic()\n                    if rem <= 0:\n                        raise subprocess.TimeoutExpired(argv, GIT_TIMEOUT_SEC)\n                    events = sel.select(rem)\n                    if not events:\n                        raise subprocess.TimeoutExpired(argv, GIT_TIMEOUT_SEC)\n                else:\n                    sel.select()\n                chunk = os.read(ep_r, 4096)\n                if not chunk:\n                    sel.unregister(ep_r)\n                else:\n                    err_chunks.append(chunk)\n                    err_bytes += len(chunk)\n                    if err_bytes >= 4096:\n                        sel.unregister(ep_r)\n        finally:\n            sel.close()\n            _close_fd_quiet(ep_r); ep_r = None\n            if _m102_mask is not None:\n                signal.pthread_sigmask(signal.SIG_SETMASK, _m102_mask)\n',
     ('探针:09e2_r102_spawn_startup_sigterm',),
     ('探针:09e2_r102_spawn_startup_sigterm',)),
    ('R66 git 超时清理被 SIGTERM 打断时 finally 无条件注销导致进程组残留',
     '    except BaseException as exc:\n        try:\n            kill_process_group(proc)\n        except Fault:\n            if not isinstance(exc, (CancelledBySignal, KeyboardInterrupt, SystemExit)):\n                raise\n        raise\n    if limited and proc.returncode == 1:',
     '    except BaseException as exc:\n        try:\n            kill_process_group(proc)\n        except Fault:\n            if not isinstance(exc, (CancelledBySignal, KeyboardInterrupt, SystemExit)):\n                raise\n        raise\n    finally:\n        ACTIVE_PROCS.discard(proc)\n    if limited and proc.returncode == 1:',
     ('探针:09c_sigterm_timeout_cleanup',),
     ()),
    ('R66 Windows 缺少 signal.SIGALRM 时写 FAULT 抛 AttributeError 误退 1',
     '    alrm = getattr(signal, "SIGALRM", None)\n',
     '    alrm = signal.SIGALRM\n',
     ('探针:13d_no_sigalrm_full_stderr',),
     ()),
    ('R66 stdout 输出未设无进展有界时限导致满管道阻塞',
     '        if reds:\n            red_deadline = time.monotonic() + RED_EMIT_TOTAL_BUDGET_SEC\n            for code, obj, msg in sorted(reds):\n                if time.monotonic() >= red_deadline:\n                    break\n                if emit(OUT_FD, b"RED", code, obj, msg, idle_timeout=STDOUT_WRITE_TIMEOUT_SEC,\n                        deadline=red_deadline) is not None:\n                    break\n        if fault is None and not reds:\n            err = emit(OUT_FD, b"GREEN", "OK", head, "role=" + (role.decode() if role else "-"),\n                       idle_timeout=STDOUT_WRITE_TIMEOUT_SEC, commit_on_full_write=True)\n',
     '        for code, obj, msg in sorted(reds):\n            emit(OUT_FD, b"RED", code, obj, msg)\n        if fault is None and not reds:\n            err = emit(OUT_FD, b"GREEN", "OK", head, "role=" + (role.decode() if role else "-"))\n',
     ('R66 绿例遇已满阻塞 stdout 管道超时按 OUTPUT 退 2',),
     ('R66 绿例遇已满阻塞 stdout 管道超时按 OUTPUT 退 2', 'R66 红例遇已满阻塞 stdout 管道保留退 1 不阻塞', 'R66 红项加故障例遇已满阻塞 stdout 管道仍到达 FAULT 退 2', '探针:13e_setitimer_pkill_fallback', '探针:13g3b_r113_watchdog_dual_fail')),
    ('R117 _close_nonstd_fds 优先采信可能不完整的 /proc/self/fd 而跳过内核 close_range',
     '    fn = _get_libc_close_range()\n    if fn is None:\n        raise OSError(errno.ENOSYS, "运行环境缺少内核 close_range(2)，无法保证完整关闭子进程非标准描述符，拒绝继续启动子进程")\n',
     '    try:\n        cand0 = os.listdir("/proc/self/fd")\n        if str(keep_fd) in cand0:\n            for n0 in cand0:\n                try:\n                    fd0 = int(n0)\n                except ValueError:\n                    continue\n                if fd0 >= 3 and fd0 != keep_fd:\n                    try:\n                        os.close(fd0)\n                    except OSError as e0:\n                        if e0.errno != errno.EBADF:\n                            raise\n            return\n    except OSError:\n        pass\n    fn = _get_libc_close_range()\n    if fn is None:\n        raise OSError(errno.ENOSYS, "运行环境缺少内核 close_range(2)，无法保证完整关闭子进程非标准描述符，拒绝继续启动子进程")\n',
     ('探针:09e_spawn_startup_bounds',),
     ()),
    ('R111 _close_nonstd_fds 在 close_range 不可用时回退不完整的 /proc/self/fd 或 /dev/fd 视图',
     '    if fn is None:\n        raise OSError(errno.ENOSYS, "运行环境缺少内核 close_range(2)，无法保证完整关闭子进程非标准描述符，拒绝继续启动子进程")\n',
     '    if fn is None:\n        for fd_dir in ("/proc/self/fd", "/dev/fd"):\n            try:\n                cand1 = os.listdir(fd_dir)\n                for n1 in cand1:\n                    try:\n                        fd1 = int(n1)\n                    except ValueError:\n                        continue\n                    if fd1 >= 3 and fd1 != keep_fd:\n                        try:\n                            os.close(fd1)\n                        except OSError:\n                            pass\n                return\n            except OSError:\n                continue\n        raise OSError(errno.ENOSYS, "运行环境缺少内核 close_range(2)，无法保证完整关闭子进程非标准描述符，拒绝继续启动子进程")\n',
     ('探针:09e_spawn_startup_bounds',),
     ()),
    ('R103 _close_nonstd_fds 跳过内核 close_range 直接按 2^31 上界调用 closerange',
     '    fn = _get_libc_close_range()\n    if fn is None:\n        raise OSError(errno.ENOSYS, "运行环境缺少内核 close_range(2)，无法保证完整关闭子进程非标准描述符，拒绝继续启动子进程")\n    import ctypes\n    if keep_fd > 3:\n        ctypes.set_errno(0)\n        if fn(3, keep_fd - 1, 0) != 0:\n            err = ctypes.get_errno() or errno.ENOSYS\n            raise OSError(err, "内核 close_range(2) 关闭子进程非标准描述符失败：%s" % os.strerror(err))\n    start_hi = max(3, keep_fd + 1)\n    if start_hi <= 0xFFFFFFFF:\n        ctypes.set_errno(0)\n        if fn(start_hi, 0xFFFFFFFF, 0) != 0:\n            err = ctypes.get_errno() or errno.ENOSYS\n            raise OSError(err, "内核 close_range(2) 关闭子进程非标准描述符失败：%s" % os.strerror(err))\n',
     '    os.closerange(keep_fd + 1, 2147483647)\n    return\n',
     ('探针:09e_spawn_startup_bounds',),
     ()),
    ('R107 _close_nonstd_fds 按 RLIMIT_NOFILE 封顶 closerange 漏关高号描述符',
     '    fn = _get_libc_close_range()\n    if fn is None:\n        raise OSError(errno.ENOSYS, "运行环境缺少内核 close_range(2)，无法保证完整关闭子进程非标准描述符，拒绝继续启动子进程")\n    import ctypes\n    if keep_fd > 3:\n        ctypes.set_errno(0)\n        if fn(3, keep_fd - 1, 0) != 0:\n            err = ctypes.get_errno() or errno.ENOSYS\n            raise OSError(err, "内核 close_range(2) 关闭子进程非标准描述符失败：%s" % os.strerror(err))\n    start_hi = max(3, keep_fd + 1)\n    if start_hi <= 0xFFFFFFFF:\n        ctypes.set_errno(0)\n        if fn(start_hi, 0xFFFFFFFF, 0) != 0:\n            err = ctypes.get_errno() or errno.ENOSYS\n            raise OSError(err, "内核 close_range(2) 关闭子进程非标准描述符失败：%s" % os.strerror(err))\n',
     '    max_fd = 4096\n    try:\n        import resource\n        soft, _ = resource.getrlimit(resource.RLIMIT_NOFILE)\n        if soft > 0 and soft != resource.RLIM_INFINITY:\n            max_fd = min(soft, 131072)\n    except Exception:\n        pass\n    if keep_fd > 3:\n        os.closerange(3, keep_fd)\n    if keep_fd + 1 < max_fd:\n        os.closerange(keep_fd + 1, max_fd)\n    return\n',
     ('探针:09e_spawn_startup_bounds',),
     ()),
    ('R108 _close_nonstd_fds 吞掉内核 close_range 不可用或失败继续 execve',
     '    if start_hi <= 0xFFFFFFFF:\n        ctypes.set_errno(0)\n        if fn(start_hi, 0xFFFFFFFF, 0) != 0:\n            err = ctypes.get_errno() or errno.ENOSYS\n            raise OSError(err, "内核 close_range(2) 关闭子进程非标准描述符失败：%s" % os.strerror(err))\n',
     '    if start_hi <= 0xFFFFFFFF:\n        ctypes.set_errno(0)\n        fn(start_hi, 0xFFFFFFFF, 0)\n',
     ('探针:09e_spawn_startup_bounds',),
     ()),
    ('R67 kill_process_group 回收等待 proc.wait 未设超时上限导致不可中断 I/O 挂起',
     '                if pg_cleared:\n                    try:\n                        proc.wait(timeout=KILL_WAIT_TIMEOUT_SEC)\n                        reaped = True\n                    except subprocess.TimeoutExpired:\n                        if cleanup_err is None:\n                            cleanup_err = Fault("GIT", b"git", "回收 Git 子进程超时")\n                    except OSError as e:\n                        if e.errno == errno.ECHILD:\n                            reaped = True\n                        elif cleanup_err is None:\n                            cleanup_err = Fault("GIT", b"git", "回收 Git 子进程失败：%s" % (e.strerror or e))\n',
     '                if pg_cleared:\n                    try:\n                        proc.wait()\n                        reaped = True\n                    except OSError:\n                        pass\n',
     ('探针:09d_dstate_wait_bound',),
     ()),
    ('R99 kill_process_group 吞掉回收超时且未确认回收即注销活跃进程',
     '                if pg_cleared:\n                    try:\n                        proc.wait(timeout=KILL_WAIT_TIMEOUT_SEC)\n                        reaped = True\n                    except subprocess.TimeoutExpired:\n                        if cleanup_err is None:\n                            cleanup_err = Fault("GIT", b"git", "回收 Git 子进程超时")\n                    except OSError as e:\n                        if e.errno == errno.ECHILD:\n                            reaped = True\n                        elif cleanup_err is None:\n                            cleanup_err = Fault("GIT", b"git", "回收 Git 子进程失败：%s" % (e.strerror or e))\n            if (pg_cleared and (proc.returncode is not None or reaped)) or (not owned and cleanup_err is None):\n                ACTIVE_PROCS.discard(proc)\n',
     '                if pg_cleared:\n                    try:\n                        proc.wait(timeout=KILL_WAIT_TIMEOUT_SEC)\n                    except (OSError, subprocess.TimeoutExpired):\n                        pass\n            ACTIVE_PROCS.discard(proc)\n',
     ('探针:09d_dstate_wait_bound',),
     ()),
    ('R67/R68 wait_and_cleanup_group 跳过未回收前进程组清理导致脱离管道的后台后代残留',
     '        if proc.returncode is None:\n            try:\n                os.killpg(proc.pid, signal.SIGKILL)\n            except ProcessLookupError:\n                pass\n            except OSError as e:\n                if e.errno != errno.ESRCH:\n                    kill_err = e\n            if kill_err is not None:\n                # 进程组清扫失败时不提前回收组长、不注销登记，保留未回收组长供上层异常路径与最终清理安全重试。\n                raise Fault("GIT", b"git", "清理 Git 进程组失败：%s" % (kill_err.strerror or kill_err))\n            rc = proc.wait(timeout=KILL_WAIT_TIMEOUT_SEC)\n',
     '        if proc.returncode is None:\n            rc = proc.wait(timeout=KILL_WAIT_TIMEOUT_SEC)\n',
     ('探针:10a_nonzero_git_bg',),
     ()),
    ('R67 emit 拆成多段写入导致管道中途背压留下半截残行',
     '    record = format_record(kind, code, obj, msg, leading_lf=leading_lf)\n    if idle_timeout is not None or deadline is not None:\n        if commit_on_full_write:\n            try:\n                written, err = _write_bounded(fd, record, idle_timeout=idle_timeout, deadline=deadline, single_write=True)\n            except Exception as e:\n                return OSError(errno.EIO, "%s: %s" % (type(e).__name__, e))\n            if written == len(record):\n                return None\n            return err or OSError(errno.EIO, os.strerror(errno.EIO))\n        return write_bounded_fd(fd, record, idle_timeout=idle_timeout, deadline=deadline)\n',
     '    record = format_record(kind, code, obj, msg, leading_lf=leading_lf)\n    if idle_timeout is not None or deadline is not None:\n        for pos in range(0, len(record), 200):\n            err = write_bounded_fd(fd, record[pos:pos + 200], idle_timeout=idle_timeout, deadline=deadline)\n            if err is not None:\n                return err\n        return None\n',
     ('探针:11a_pipe_buf_atomic',),
     ()),
    ('R90 绿行短写后续写补齐误按完整单次写退 0',
     '                written, err = _write_bounded(fd, record, idle_timeout=idle_timeout, deadline=deadline, single_write=True)\n',
     '                written, err = _write_bounded(fd, record, idle_timeout=idle_timeout, deadline=deadline, single_write=False)\n',
     ('探针:11a_pipe_buf_atomic',),
     ()),
    ('R67 stdout 红行共用固定墙钟上限导致持续可写时静默丢弃余下红行',
     '        if reds:\n            red_deadline = time.monotonic() + RED_EMIT_TOTAL_BUDGET_SEC\n            for code, obj, msg in sorted(reds):\n                if time.monotonic() >= red_deadline:\n                    break\n                if emit(OUT_FD, b"RED", code, obj, msg, idle_timeout=STDOUT_WRITE_TIMEOUT_SEC,\n                        deadline=red_deadline) is not None:\n                    break\n',
     '        out_lim = time.monotonic() + STDOUT_WRITE_TIMEOUT_SEC\n        for code, obj, msg in sorted(reds):\n            if write_bounded_fd(OUT_FD, format_record(b"RED", code, obj, msg), deadline=out_lim) is not None:\n                break\n',
     ('探针:11b_steady_red_lines',),
     ()),
    ('R92 main 红行输出缺少总墙钟预算导致慢读管道长时间阻塞延迟退出与 FAULT 输出',
     '        if reds:\n            red_deadline = time.monotonic() + RED_EMIT_TOTAL_BUDGET_SEC\n            for code, obj, msg in sorted(reds):\n                if time.monotonic() >= red_deadline:\n                    break\n                if emit(OUT_FD, b"RED", code, obj, msg, idle_timeout=STDOUT_WRITE_TIMEOUT_SEC,\n                        deadline=red_deadline) is not None:\n                    break\n',
     '        for code, obj, msg in sorted(reds):\n            if emit(OUT_FD, b"RED", code, obj, msg, idle_timeout=STDOUT_WRITE_TIMEOUT_SEC) is not None:\n                break\n',
     ('探针:11b_steady_red_lines',),
     ()),
    ('R92 spawn_process 启动 Git 前未预验 killpg(SIGKILL) 能力导致沙箱 EPERM 时仍启动工作负载',
     '    _require_killpg(deadline=deadline)\n',
     '    pass\n',
     ('探针:13a_sigchld_echild',),
     ()),
    ('R92 spawn_process 子进程 execve 前未绑定 PR_SET_PDEATHSIG(SIGKILL) 导致运行期持续 killpg EPERM 退出后子进程存活',
     '                        _set_pdeathsig_sigkill(parent_pid)\n',
     '                        pass\n',
     ('探针:13a_sigchld_echild',),
     ()),
    ('R68 write_bounded_fd 以 poll(POLLOUT) 门禁导致管道末页可容绿行时误退 2',
     '                if can_itimer:\n                    # 先登记 timer_started 与 timer_armed 再启表，确保任何异常路径都尝试停表。\n                    timer_started = True\n                    timer_armed = True\n                    try:\n                        # 周期重复间隔消除一次性 SIGALRM 在进入内核 write(2) 前送达导致的阻塞挂起窗口。\n                        signal.setitimer(itimer, max(0.001, rem), _WRITE_ALARM_REPEAT_SEC)\n                    except OSError:\n                        timer_started = False\n                        timer_armed = False\n                        can_itimer = False\n',
     '                import select as _sel\n                _p = _sel.poll(); _p.register(fd, _sel.POLLOUT)\n                if not _p.poll(max(1, int(rem * 1000))):\n                    result_err = OSError(errno.ETIMEDOUT, os.strerror(errno.ETIMEDOUT))\n                    break\n                if can_itimer:\n                    timer_started = True\n                    timer_armed = True\n                    try:\n                        signal.setitimer(itimer, max(0.001, rem), _WRITE_ALARM_REPEAT_SEC)\n                    except OSError:\n                        timer_started = False\n                        timer_armed = False\n                        can_itimer = False\n',
     ('探针:11c_pollout_page_slot',),
     ()),
    ('R68 forward_stderr 写出半行后 PRECHECK FAULT 未补前置换行导致诊断粘连',
     '    prefix = (b"\\n" if leading_lf else b"") + (b"PRECHECK %s %s " % (kind, code.encode()))\n',
     '    prefix = b"PRECHECK %s %s " % (kind, code.encode())\n',
     ('探针:11d_stderr_leading_lf',),
     ()),
    ('R68 CatFileStream.query 阻塞写 stdin 未接入 deadline 超时',
     '                werr = write_bounded_fd(self.in_fd, oid + b"\\n", deadline=deadline, private_nonblock=self.in_nonblock)\n',
     '                werr = None\n                try:\n                    proc.stdin.write(oid + b"\\n"); proc.stdin.flush()\n                except OSError as _e:\n                    werr = _e\n',
     ('探针:10d_cf_stdin_blk',),
     ()),
    ('R69 wait_and_cleanup_group 先 wait 回收组长再 killpg 引入 PID 复用误杀窗口',
     '        if proc.returncode is None:\n            try:\n                os.killpg(proc.pid, signal.SIGKILL)\n            except ProcessLookupError:\n                pass\n            except OSError as e:\n                if e.errno != errno.ESRCH:\n                    kill_err = e\n            if kill_err is not None:\n                # 进程组清扫失败时不提前回收组长、不注销登记，保留未回收组长供上层异常路径与最终清理安全重试。\n                raise Fault("GIT", b"git", "清理 Git 进程组失败：%s" % (kill_err.strerror or kill_err))\n            rc = proc.wait(timeout=KILL_WAIT_TIMEOUT_SEC)\n        else:\n',
     '        if proc.returncode is None:\n            rc = proc.wait(timeout=KILL_WAIT_TIMEOUT_SEC)\n            try:\n                os.killpg(proc.pid, signal.SIGKILL)\n            except ProcessLookupError:\n                pass\n            except OSError as e:\n                if e.errno != errno.ESRCH:\n                    kill_err = e\n            if kill_err is not None:\n                raise Fault("GIT", b"git", "清理 Git 进程组失败：%s" % (kill_err.strerror or kill_err))\n        else:\n',
     ('探针:12a_prereap_killpg',),
     ()),
    ('R70 wait_and_cleanup_group 遇 ECHILD 继续 proc.wait 把未知退出码误判为 0',
     '        except ChildProcessError:\n            ACTIVE_PROCS.discard(proc)\n            raise Fault("GIT", b"git", "无法取得 Git 子进程真实退出状态（ECHILD）")\n',
     '        except ChildProcessError:\n            break\n',
     ('探针:13a_sigchld_echild',),
     ()),
    ('R70 _communicate_unreaped 去掉 stdout 字节上限导致异常输出耗尽内存',
     '                        out_bytes += len(chunk)\n                        if out_bytes > MAX_GIT_STDOUT_BYTES:\n                            raise Fault("GIT", b"git", "git 标准输出超过上限")\n',
     '                        out_bytes += len(chunk)\n',
     ('探针:13b_bounded_stdout_hdr',),
     ()),
    ('R70 CatFileStream._readline 去掉响应头长度上限导致无换行输出耗尽内存',
     '            if len(self.buf) > MAX_CAT_HEADER_BYTES:\n                raise Fault("GIT", b"cat-file", "cat-file 响应头超长")\n',
     '            pass\n',
     ('探针:13b_bounded_stdout_hdr',),
     ()),
    ('R71 kill_process_group 忽略 ACTIVE_PROCS 失权状态在 ECHILD 后仍调用 killpg',
     '        if proc in ACTIVE_PROCS and proc.returncode is None:\n',
     '        if proc.returncode is None:\n',
     ('探针:13a_sigchld_echild',),
     ()),
    ('R79 kill_process_group 强杀前未以 waitid 核验归属导致失权 PID 复用后仍发 SIGKILL',
     '            owned = False\n            if not (hasattr(os, "waitid") and hasattr(os, "P_PID") and hasattr(os, "WEXITED") and hasattr(os, "WNOWAIT")):\n                cleanup_err = Fault("GIT", b"waitid", "清理阶段缺少 waitid(WNOWAIT) 能力，拒绝凭数字 PGID 发信号")\n            else:\n                while True:\n                    try:\n                        os.waitid(os.P_PID, proc.pid, os.WEXITED | os.WNOWAIT | os.WNOHANG)\n                        owned = True\n                        break\n                    except InterruptedError:\n                        continue\n                    except ChildProcessError:\n                        owned = False\n                        break\n                    except OSError as e:\n                        cleanup_err = Fault("GIT", b"waitid", "清理阶段 waitid 核验归属失败（%s），拒绝凭数字 PGID 发信号" % (e.strerror or e))\n                        break\n',
     '            owned = True\n',
     ('探针:13a_sigchld_echild',),
     ()),
    ('R83 kill_process_group 遇 waitid 非 ECHILD 错误仍保留归属并发 killpg',
     '                    except OSError as e:\n                        cleanup_err = Fault("GIT", b"waitid", "清理阶段 waitid 核验归属失败（%s），拒绝凭数字 PGID 发信号" % (e.strerror or e))\n                        break\n',
     '                    except OSError:\n                        owned = True\n                        break\n',
     ('探针:13a_sigchld_echild',),
     ()),
    ('R80 spawn_process 启动 Git 前未预验 waitid(WNOWAIT) 可用性导致沙箱 EPERM 时遗留活跃进程组',
     '    _require_waitid()\n',
     '    pass\n',
     ('探针:13a_sigchld_echild',),
     ()),
    ('R81 wait_and_cleanup_group 忽略 killpg 的 EPERM 权限错误仍按正常退出返回',
     '            if kill_err is not None:\n                # 进程组清扫失败时不提前回收组长、不注销登记，保留未回收组长供上层异常路径与最终清理安全重试。\n                raise Fault("GIT", b"git", "清理 Git 进程组失败：%s" % (kill_err.strerror or kill_err))\n',
     '            pass\n',
     ('探针:13a_sigchld_echild',),
     ()),
    ('R104 wait_and_cleanup_group 在 killpg 失败后仍提前回收组长并注销登记导致无法重试清理后代',
     '            if kill_err is not None:\n                # 进程组清扫失败时不提前回收组长、不注销登记，保留未回收组长供上层异常路径与最终清理安全重试。\n                raise Fault("GIT", b"git", "清理 Git 进程组失败：%s" % (kill_err.strerror or kill_err))\n            rc = proc.wait(timeout=KILL_WAIT_TIMEOUT_SEC)\n        else:\n            rc = proc.returncode\n        ACTIVE_PROCS.discard(proc)\n',
     '            rc = proc.wait(timeout=KILL_WAIT_TIMEOUT_SEC)\n        else:\n            rc = proc.returncode\n        ACTIVE_PROCS.discard(proc)\n        if kill_err is not None:\n            raise Fault("GIT", b"git", "清理 Git 进程组失败：%s" % (kill_err.strerror or kill_err))\n',
     ('探针:13a_sigchld_echild',),
     ()),
    ('R72 常规文件打开去掉 O_NONBLOCK 与 fstat 导致 lstat 与 open 间替换为 FIFO 时阻塞',
     '    extra = getattr(os, "O_NONBLOCK", 0) | (getattr(os, "O_NOFOLLOW", 0) if nofollow else 0)\n    fd = os.open(path, flags | extra)\n    try:\n        if not stat.S_ISREG(os.fstat(fd).st_mode):\n            raise Fault("GIT", fault_obj, fault_msg)\n        return fd\n',
     '    extra = getattr(os, "O_NOFOLLOW", 0) if nofollow else 0\n    fd = os.open(path, flags | extra)\n    try:\n        return fd\n',
     ('探针:13c_open_reg_toctou',),
     ('探针:13c_open_reg_toctou',)),
    ('R72 无 SIGALRM 平台对阻塞描述符未拒直写导致满 stderr 管道永久阻塞',
     '    if not sigalrm_free:\n        # 对阻塞描述符缺乏可用信号中断原语或调用方已占用 SIGALRM 时（无论管道、终端还是阻塞普通文件），一律拒绝进入无保护阻塞写且不触碰调用方信号状态。\n        return 0, OSError(errno.ETIMEDOUT, os.strerror(errno.ETIMEDOUT))\n',
     '    if not sigalrm_free:\n        return os.write(fd, data), None\n',
     ('探针:13d_no_sigalrm_full_stderr',),
     ('探针:07_blocking_pipe_sigalrm', '探针:07b_r85_sigalrm_blocked_pending', '探针:13d_no_sigalrm_full_stderr')),
    ('R76 无可用中断原语时仍允许对阻塞普通文件直写绕过超时拒绝',
     '                        if not probe_ok[0]:\n                            can_pkill = False\n                            result_err = OSError(errno.ETIMEDOUT, os.strerror(errno.ETIMEDOUT))\n                            break\n',
     '                        if not probe_ok[0]:\n                            can_pkill = False\n                            if stat.S_ISREG(os.fstat(fd).st_mode):\n                                return total + os.write(fd, data[total:]), None\n                            result_err = OSError(errno.ETIMEDOUT, os.strerror(errno.ETIMEDOUT))\n                            break\n',
     ('探针:13g_both_refused',),
     ()),
    ('R78 对调用方共享 O_NONBLOCK 描述符走免信号快路径引入并发清标志阻塞窗口',
     '    if private_nonblock:\n',
     '    import fcntl as _m_fcntl\n    if private_nonblock or bool(_m_fcntl.fcntl(fd, _m_fcntl.F_GETFL) & getattr(os, "O_NONBLOCK", 0)):\n',
     ('探针:13g_both_refused',),
     ()),
    ('R77 CatFileStream 私有输入管道未设 O_NONBLOCK 导致禁用全部信号定时器时查询误超时',
     '                # 私有输入管道设为 O_NONBLOCK：不触碰调用方共享标准流，且即使运行环境禁用全部信号定时器仍可限时写出。\n                try:\n                    import fcntl\n                    fl = fcntl.fcntl(in_fd, fcntl.F_GETFL)\n                    fcntl.fcntl(in_fd, fcntl.F_SETFL, fl | os.O_NONBLOCK)\n                    in_nonblock = True\n                except (ImportError, OSError):\n                    pass\n',
     '                pass\n',
     ('探针:13g_both_refused',),
     ()),
    ('R73 setitimer 失败时 finally 无条件停表抛出 OSError 覆盖绿行 OUTPUT 故障误退 1',
     '                if timer_started:\n                    try:\n                        signal.setitimer(itimer, 0.0, 0.0)\n                        timer_armed = False\n                    except OSError as e:\n                        if restore_err is None:\n                            restore_err = e\n',
     '                if sigalrm_free:\n                    signal.setitimer(itimer, 0.0, 0.0)\n                    timer_armed = False\n',
     ('探针:13e_setitimer_pkill_fallback',),
     ()),
    ('R100 _write_bounded 忽略停表或恢复 SIGALRM 处理器失败仍返回成功',
     '            if not timer_armed:\n                # 仅在确认定时器已停用后才排净滞后信号并恢复原处理器，避免活跃周期定时器命中 SIG_DFL 误杀进程。\n                time.monotonic()\n                try:\n                    signal.signal(alrm, prev_handler)\n                except (AttributeError, OSError, ValueError) as e:\n                    if restore_err is None:\n                        restore_err = e if isinstance(e, OSError) else OSError(errno.EIO, str(e))\n    return total, (result_err if result_err is not None else restore_err)\n',
     '            time.monotonic()\n            try:\n                signal.signal(alrm, prev_handler)\n            except (AttributeError, OSError, ValueError):\n                pass\n    return total, result_err\n',
     ('探针:07_blocking_pipe_sigalrm',),
     ()),
    ('R74 setitimer 运行期被拒未回退 pthread_kill 看门狗中断导致阻塞或丢诊断',
     '                if not timer_started:\n                    if not can_pkill or ACTIVE_PROCS:\n                        result_err = OSError(errno.ETIMEDOUT, os.strerror(errno.ETIMEDOUT))\n                        break\n',
     '                if not timer_started:\n                    result_err = OSError(errno.ETIMEDOUT, os.strerror(errno.ETIMEDOUT))\n                    break\n',
     ('探针:13e_setitimer_pkill_fallback',),
     ()),
    ('R114 存在活跃 Git 子进程时遇 setitimer 失败仍启用看门狗回退',
     '                if not timer_started:\n                    if not can_pkill or ACTIVE_PROCS:\n                        result_err = OSError(errno.ETIMEDOUT, os.strerror(errno.ETIMEDOUT))\n                        break\n',
     '                if not timer_started:\n                    if not can_pkill:\n                        result_err = OSError(errno.ETIMEDOUT, os.strerror(errno.ETIMEDOUT))\n                        break\n',
     ('探针:13g4_r114_active_proc_no_wd',),
     ()),
    ('R75 跳过 pthread_kill 可用性预检导致 setitimer 与 pthread_kill 同时被拒时满管道挂起',
     '                    if not pkill_verified:\n                        # 先从独立工作线程实测一次跨线程 pthread_kill(main_tid, SIGALRM)，确认运行环境既允许建线程又允许跨线程发信号后再进入阻塞写。\n                        probe_ok = [False]\n\n                        def _probe_pkill(_tid=main_tid):\n                            try:\n                                signal.pthread_kill(_tid, alrm)\n                                probe_ok[0] = True\n                            except Exception:\n                                pass\n\n                        pt = threading.Thread(target=_probe_pkill, daemon=True)\n                        try:\n                            pt.start()\n                        except RuntimeError:\n                            can_pkill = False\n                            result_err = OSError(errno.ETIMEDOUT, os.strerror(errno.ETIMEDOUT))\n                            break\n                        pt.join()\n                        time.monotonic()\n                        if not probe_ok[0]:\n                            can_pkill = False\n                            result_err = OSError(errno.ETIMEDOUT, os.strerror(errno.ETIMEDOUT))\n                            break\n                        pkill_verified = True\n',
     '                    pkill_verified = True\n',
     ('探针:13g_both_refused',),
     ()),
    ('R106 pthread_kill 预检仅从主线程自发信号未能捕获跨线程被拒',
     '                    if not pkill_verified:\n                        # 先从独立工作线程实测一次跨线程 pthread_kill(main_tid, SIGALRM)，确认运行环境既允许建线程又允许跨线程发信号后再进入阻塞写。\n                        probe_ok = [False]\n\n                        def _probe_pkill(_tid=main_tid):\n                            try:\n                                signal.pthread_kill(_tid, alrm)\n                                probe_ok[0] = True\n                            except Exception:\n                                pass\n\n                        pt = threading.Thread(target=_probe_pkill, daemon=True)\n                        try:\n                            pt.start()\n                        except RuntimeError:\n                            can_pkill = False\n                            result_err = OSError(errno.ETIMEDOUT, os.strerror(errno.ETIMEDOUT))\n                            break\n                        pt.join()\n                        time.monotonic()\n                        if not probe_ok[0]:\n                            can_pkill = False\n                            result_err = OSError(errno.ETIMEDOUT, os.strerror(errno.ETIMEDOUT))\n                            break\n                        pkill_verified = True\n',
     '                    if not pkill_verified:\n                        try:\n                            signal.pthread_kill(main_tid, alrm)\n                            time.monotonic()\n                            pkill_verified = True\n                        except OSError:\n                            can_pkill = False\n                            result_err = OSError(errno.ETIMEDOUT, os.strerror(errno.ETIMEDOUT))\n                            break\n',
     ('探针:13g2_r106_cross_thread_pkill',),
     ()),
    ('R113 看门狗运行期 pthread_kill 失败直接退出导致主线程永久阻塞满管道',
     '                    def _watch(_tid=main_tid, _ev=stop_ev, _wait=wd_wait):\n                        alrm_blocked = False\n                        if hasattr(signal, "pthread_sigmask"):\n                            try:\n                                signal.pthread_sigmask(signal.SIG_BLOCK, {alrm, *CANCEL_SIGNALS})\n                                alrm_blocked = True\n                            except OSError:\n                                pass\n                        if not _ev.wait(_wait):\n                            while not _ev.is_set():\n                                delivered = False\n                                try:\n                                    signal.pthread_kill(_tid, alrm)\n                                    delivered = True\n                                except OSError:\n                                    if alrm_blocked:\n                                        try:\n                                            os.kill(os.getpid(), alrm)\n                                            delivered = True\n                                        except OSError:\n                                            delivered = False\n                                if not delivered:\n                                    if _ev.is_set() or ACTIVE_PROCS:\n                                        return\n                                    # 仅在 ACTIVE_PROCS 为空（无活跃 Git 子进程）时允许进入看门狗回退；若两种唤醒原语均失效且主线程仍阻塞超时，直接退 2 失败闭合，绝不挂起或遗留子进程。\n                                    os._exit(2)\n                                _ev.wait(_WRITE_ALARM_REPEAT_SEC)\n',
     '                    def _watch(_tid=main_tid, _ev=stop_ev, _wait=wd_wait):\n                        if not _ev.wait(_wait):\n                            while not _ev.is_set():\n                                try:\n                                    signal.pthread_kill(_tid, alrm)\n                                except OSError:\n                                    return\n                                _ev.wait(_WRITE_ALARM_REPEAT_SEC)\n',
     ('探针:13g3a_r113_os_kill_fallback', '探针:13g3b_r113_watchdog_dual_fail'),
     ('探针:13g3a_r113_os_kill_fallback', '探针:13g3b_r113_watchdog_dual_fail')),
    ('R73 松散引用在 lstat 与 scandir 间并发打包消失误判大小写不一致报 BAD_REV',
     '        if not exact_hit:\n            try:\n                os.lstat(nxt)\n            except OSError as e:\n                if e.errno in (errno.ENOENT, errno.ENOTDIR):\n                    return None\n                raise Fault("GIT", ref, "检查松散引用失败：%s" % (e.strerror or e))\n            case_mismatch = True\n',
     '        if not exact_hit:\n            case_mismatch = True\n',
     ('探针:13f_pack_refs_race',),
     ()),
    ('R74 松散引用在 scandir 与 open 间并发打包消失误报 GIT',
     '        except OSError as e:\n            if e.errno in (errno.ENOENT, errno.ENOTDIR):\n                return\n            raise Fault("GIT", cur_ref, "读取松散引用失败：%s" % (e.strerror or e))\n',
     '        except OSError as e:\n            raise Fault("GIT", cur_ref, "读取松散引用失败：%s" % (e.strerror or e))\n',
     ('探针:13f_pack_refs_race',),
     ()),
    ('R69 write_bounded_fd 改回一次性 SIGALRM 导致进入 write(2) 前送达信号后阻塞挂起',
     '                        # 周期重复间隔消除一次性 SIGALRM 在进入内核 write(2) 前送达导致的阻塞挂起窗口。\n                        signal.setitimer(itimer, max(0.001, rem), _WRITE_ALARM_REPEAT_SEC)\n',
     '                        signal.setitimer(itimer, max(0.001, rem))\n',
     ('探针:12b_repeat_itimer',),
     ('探针:12b_repeat_itimer',)),
    ('R69 write_bounded_fd 对继承非阻塞 fd 的瞬时 EAGAIN 不重试导致绿例误退 2',
     '            except OSError as e:\n                if e.errno in (errno.EAGAIN, errno.EWOULDBLOCK):\n                    left = min(lims) - time.monotonic()\n                    if left <= 0:\n                        return total, OSError(errno.ETIMEDOUT, os.strerror(errno.ETIMEDOUT))\n                    time.sleep(min(retry_sleep, left))\n                    retry_sleep = min(retry_sleep * 2, 0.02)\n                    continue\n                return total, e\n',
     '            except OSError as e:\n                return total, e\n',
     ('探针:10d_cf_stdin_blk',),
     ()),
    ('R69 CatFileStream.close 持续把多余 stdout 读入缓冲导致无限输出撑爆内存',
     '                    # 首个额外 stdout 字节即可定罪，立即停读避免异常包装进程持续输出撑爆主进程内存。\n                    while sel.get_map() and not tail:\n                        rem = deadline - time.monotonic()\n                        if rem <= 0:\n                            raise Fault("GIT", b"cat-file", "cat-file 执行超时")\n                        events = sel.select(rem)\n                        if not events:\n                            raise Fault("GIT", b"cat-file", "cat-file 执行超时")\n                        for key, _ in events:\n                            if key.data == "err":\n                                chunk = os.read(key.fd, 65536)\n                                if not chunk:\n                                    sel.unregister(key.fd)\n                                else:\n                                    forward_stderr(chunk, deadline=deadline)\n                            else:\n                                chunk = os.read(key.fd, 64)\n                                if not chunk:\n                                    sel.unregister(key.fd)\n                                else:\n                                    tail = True\n                                    sel.unregister(key.fd)\n                                    break\n',
     '                    while sel.get_map():\n                        self._step(deadline)\n                    tail = tail or bool(self.buf)\n',
     ('探针:12d_cf_close_flood',),
     ()),
    ('R63 resolve_git_dir 仍以递归 symbolic-ref 探测仓库导致 HEAD 指向 FIFO 时阻塞',
     '    # 零输入 cat-file --batch-check 核验仓库目录与 HEAD 语法，且不递归解引用 HEAD 目标（跨 Git 2.30+ 均不触碰目标引用）。\n    git(gitdir, b"cat-file", b"--batch-check")\n',
     '    git(gitdir, b"symbolic-ref", b"--quiet", b"HEAD", ok=(0, 1))\n',
     ('R63 真实 Git：HEAD 指向 FIFO 引用时传入完整提交 OID 探测仓库不递归且不阻塞',),
     ('R63 真实 Git：HEAD 指向 FIFO 引用时传入完整提交 OID 探测仓库不递归且不阻塞', 'R63 真实 Git：HEAD 指向 FIFO 引用时解析 HEAD 在核验阶段即报 GIT 不阻塞', 'R63 旧版 Git 2.38：HEAD 指向 FIFO 引用时传入完整提交 OID 不阻塞', 'R63 旧版 Git 2.38：HEAD 指向 FIFO 引用时解析 HEAD 不先递归 symbolic-ref 报 GIT 不阻塞')),
    ('R63 旧版 Git 读 HEAD 单跳目标前先调递归 symbolic-ref 导致 HEAD 指向 FIFO 时阻塞',
     '    if is_link:\n        return link\n    head_file = os.path.join(gitdir, b"HEAD")\n',
     '    rc, _ = git(gitdir, b"symbolic-ref", b"--quiet", b"HEAD", ok=(0, 1))\n    if rc != 0:\n        return None\n    if is_link:\n        return link\n    head_file = os.path.join(gitdir, b"HEAD")\n',
     ('R63 旧版 Git 2.38：HEAD 指向 FIFO 引用时解析 HEAD 不先递归 symbolic-ref 报 GIT 不阻塞',),
     ('R63 旧版 Git 2.38：HEAD 指向 FIFO 引用时解析 HEAD 不先递归 symbolic-ref 报 GIT 不阻塞',)),
    ('R59 松散引用 lstat 权限错误误当缺失静默放行',
     '        except OSError as e:\n            if e.errno in (errno.ENOENT, errno.ENOTDIR):\n                return None\n            raise Fault("GIT", ref, "检查松散引用失败：%s" % (e.strerror or e))\n',
     '        except OSError:\n            return None\n',
     ('探针:00b_ref_lstat_open_err',),
     ()),
    ('R59 旧版 Git 读 HEAD 单跳失败或超限回退到递归 symbolic-ref',
     '    if is_link:\n        return link\n    head_file = os.path.join(gitdir, b"HEAD")\n    try:\n        with open(head_file, "rb",\n                  opener=lambda p, f: _open_reg(p, f, nofollow=True, fault_obj=b"HEAD", fault_msg="HEAD 不是普通文件，无法核验")) as f:\n            raw = f.read(65537)\n    except OSError as e:\n        raise Fault("GIT", b"HEAD", "读取 HEAD 符号引用失败：%s" % (e.strerror or e))\n    if len(raw) > 65536:\n        raise Fault("GIT", b"HEAD", "无法核验 HEAD 单跳符号引用目标")\n    if raw.startswith(b"ref:"):\n        target = raw[4:].strip()\n        if b"\\x00" in target:\n            raise Fault("GIT", b"HEAD", "无法核验 HEAD 单跳符号引用目标")\n        return target\n    rc, _ = git(gitdir, b"symbolic-ref", b"--quiet", b"HEAD", ok=(0, 1))\n    if rc != 0:\n        return None\n    raise Fault("GIT", b"HEAD", "无法核验 HEAD 单跳符号引用目标")\n',
     '    rc, out = git(gitdir, b"symbolic-ref", b"--quiet", b"HEAD", ok=(0, 1))\n    if rc != 0:\n        return None\n    if is_link:\n        return link\n    head_file = os.path.join(gitdir, b"HEAD")\n    try:\n        with open(head_file, "rb") as f:\n            raw = f.read(65537)\n    except OSError:\n        return out.strip()\n    if len(raw) > 65536 or not raw.startswith(b"ref:"):\n        return out.strip()\n    return raw[4:].strip()\n',
     ('探针:00c_old_head_single_hop',),
     ('R63 旧版 Git 2.38：HEAD 指向 FIFO 引用时解析 HEAD 不先递归 symbolic-ref 报 GIT 不阻塞',)),
    ('R58 读松散引用失败或超限静默放行',
     '        except OSError as e:\n            if e.errno in (errno.ENOENT, errno.ENOTDIR):\n                return\n            raise Fault("GIT", cur_ref, "读取松散引用失败：%s" % (e.strerror or e))\n        if len(raw) > 65536:\n            raise Fault("GIT", cur_ref, "松散引用文件超过大小上限")\n',
     '        except OSError:\n            return\n        if len(raw) > 65536:\n            return\n',
     ('探针:00a_ref_case_symlink',),
     ()),
    ('R58 工作树私有引用未按归属目录隔离',
     '    return gitdir if ref.startswith(PER_WORKTREE_REFS) else common_dir\n',
     '    return common_dir\n',
     ('探针:00a_ref_case_symlink',),
     ()),
    ('R57 祖先检查前未校验基线提交头',
     '    base_tree, _ = parse_commit_headers(base, endpoint_bodies[base][1].tobytes())\n    head_tree, head_parents = parse_commit_headers(head, endpoint_bodies[head][1].tobytes())\n    if not is_ancestor(repo, base, head, head_size=endpoint_sizes[head], head_parents=head_parents):\n        raise Fault("NOT_ANCESTOR", base, "基线不是被审提交的祖先")\n',
     '    head_tree, head_parents = parse_commit_headers(head, endpoint_bodies[head][1].tobytes())\n    if not is_ancestor(repo, base, head, head_size=endpoint_sizes[head], head_parents=head_parents):\n        raise Fault("NOT_ANCESTOR", base, "基线不是被审提交的祖先")\n    base_tree, _ = parse_commit_headers(base, endpoint_bodies[base][1].tobytes())\n',
     ('R57 坏 parent 基线遇非祖先候选报 GIT 而非 NOT_ANCESTOR',),
     ()),
    ('R11 受管入口及祖先的大小写变体直接被过滤',
     'if exact is not None and sub != exact:',
     'if False:',
     ('R11 候选只有大小写变体：Formal_Math/x.txt',),
     ()),
    ('R11 基线受管入口的大小写变体不判红',
     'if code == "PATH_GRAMMAR":\n            red(code, path, detail)',
     'if code == "PATH_GRAMMAR":\n            return',
     ('R11 仅基线有大小写变体：Formal_Math/x.txt',),
     ()),
]
MUTANT_TARGETS = {name: (exp, ato) for name, _, _, exp, ato in MUTANTS}
_MUTANT_MIN_GIT_VER = {
    'R41 HEAD 递归解析把链式失效符号引用误报为 BAD_REV': (2, 39, 0),
}


def mutants(tmp):
    host_ver = host_git_version()
    active_mutants = [
        entry for entry in MUTANTS
        if host_ver >= _MUTANT_MIN_GIT_VER.get(entry[0], (0, 0, 0))
    ]
    source = open(PRECHECK, encoding="utf-8").read()
    fixture = build(os.path.join(tmp, "fixture"))
    ok = True
    for i, (name, old, new, expected_cases, allowed_timeouts) in enumerate([("未改弱的副本", "", "", (), ())] + active_mutants):
        if old and source.count(old) != 1:
            out("MUTANT %s：改弱点在源码里不唯一或不存在\n" % name)
            ok = False
            continue
        script = os.path.join(tmp, "m%d" % i, "precheck.py")
        os.makedirs(os.path.dirname(script))
        with open(script, "w", encoding="utf-8") as f:
            f.write(source.replace(old, new) if old else source)
        total, failed_names, timeout_names, fault_names, skipped_names, _ = suite_detail(script, None, verbose=not old, fixture=fixture)
        if not old:
            base_ok = (not failed_names) and (not timeout_names) and (not fault_names) and (not skipped_names)
            out("MUTANT %s：%d 例中 %d 例失败、%d 例超时、%d 例进程故障、%d 例未执行（应全过）\n" % (
                name, total, len(failed_names), len(timeout_names), len(fault_names), len(skipped_names)))
            ok &= base_ok
            continue
        verdict, detail = evaluate_mutant_result(expected_cases, allowed_timeouts, failed_names, timeout_names,
                                                 fault_names=fault_names, skipped_names=skipped_names)
        if verdict == "KILLED":
            out("MUTANT %s：%d 例中 %d 例失败，%s（无无关超时）\n" % (name, total, len(failed_names), detail))
        elif verdict == "FAULT":
            out("MUTANT %s：自测故障：%s（总失败 %d 例，不计为检出）\n" % (name, detail, len(failed_names)))
            ok = False
        else:
            out("MUTANT %s：未检出：%s（总失败 %d 例）\n" % (name, detail, len(failed_names)))
            ok = False
    return ok


def main(argv):
    _ensure_reapable_sigchld()
    if argv[1:] not in ([], ["--mutants"]):
        out("用法：selftest.py [--mutants]\n")
        return 2
    if sys.platform != "linux":
        out("precheck 自测须在具备 /usr/bin/prlimit 内存硬限额的 Linux 环境运行\n")
        return 2
    if os.getpid() == 1:
        out("precheck 自测拒绝以 Linux PID 1 运行（PID 1 会收养无关孤儿进程，无法安全清扫直接子进程）\n")
        return 2
    if not _arm_subreaper():
        out("precheck 自测需要 Linux PR_SET_CHILD_SUBREAPER 能力以保证后代进程回收，当前环境拒绝启用\n")
        return 2
    old_handlers = {}
    for sig in _CANCEL_SIGS:
        try:
            prev = signal.getsignal(sig)
            if prev != signal.SIG_IGN:
                signal.signal(sig, _raise_selftest_cancel)
                old_handlers[sig] = prev
        except (OSError, ValueError):
            pass
    tmp = tempfile.mkdtemp(prefix="precheck-selftest-")
    ok = False
    cancelled_sig = None
    drain_ok = True
    try:
        if not _check_tmp_exec(tmp):
            out("precheck 自测需要可执行的临时目录（当前 TMPDIR 可能挂载为 noexec，无法执行 git 包装夹具）\n")
            return 2
        if argv[1:]:
            ok = mutants(tmp)
        else:
            total, failed = suite(PRECHECK, tmp, verbose=True)
            out("SELFTEST %d 例，失败 %d 例\n" % (total, failed))
            ok = not failed
    except _SelftestCancelled as c:
        cancelled_sig = c.signum
    finally:
        cleanup_mask = None
        if _CANCEL_SIGS and hasattr(signal, "pthread_sigmask"):
            try:
                cleanup_mask = signal.pthread_sigmask(signal.SIG_BLOCK, _CANCEL_SIGS)
            except (AttributeError, OSError):
                cleanup_mask = None
        try:
            if not _drain_outer_descendants():
                drain_ok = False
            shutil.rmtree(tmp, ignore_errors=True)
            for sig, prev in old_handlers.items():
                try:
                    signal.signal(sig, prev)
                except (OSError, ValueError):
                    pass
        finally:
            if cancelled_sig is not None:
                try:
                    signal.signal(cancelled_sig, signal.SIG_DFL)
                    if hasattr(signal, "pthread_sigmask"):
                        signal.pthread_sigmask(signal.SIG_UNBLOCK, {cancelled_sig})
                except (AttributeError, OSError, ValueError):
                    pass
                os.kill(os.getpid(), cancelled_sig)
            elif cleanup_mask is not None:
                signal.pthread_sigmask(signal.SIG_SETMASK, cleanup_mask)
    if not drain_ok:
        ok = False
        out("SELFTEST FAULT: 外层后代进程清理未完成\n")
    out("SELFTEST %s\n" % ("PASS" if ok else "FAIL"))
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
