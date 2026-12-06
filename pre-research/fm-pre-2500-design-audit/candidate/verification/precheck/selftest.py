#!/usr/bin/env python3
"""precheck.py 的自测：在临时目录（跟随 TMPDIR）现造 git 仓库，逐例断言退出码、输出协议与规则码集合。

用法：selftest.py  跑全部用例，全过退 0，否则退 1，环境不满足退 2。
输出一律按 UTF-8 字节写文件描述符，不经 print。
"""
import functools
import importlib.util
import os
import re
import shlex
import shutil
import stat
import subprocess
import sys
import tempfile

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


def run(script, argv, env=RUN_ENV, py=(), **kw):
    kw = {"stdout": subprocess.PIPE, "stderr": subprocess.PIPE, "timeout": 30, **kw}
    try:
        p = subprocess.run([sys.executable, "-I", "-B", *py, script, *argv], env=env, **kw)
        return p.returncode, p.stdout or b"", p.stderr or b""
    except subprocess.TimeoutExpired as exc:
        out_b = exc.stdout if isinstance(exc.stdout, bytes) else (exc.stdout.encode("utf-8", "replace") if exc.stdout else b"")
        err_b = exc.stderr if isinstance(exc.stderr, bytes) else (exc.stderr.encode("utf-8", "replace") if exc.stderr else b"")
        return 124, out_b, err_b + b"\nSELFTEST_TIMEOUT\n"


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
        f.write("#!/bin/sh\nexec %s -I -B -c %s \"$@\"\n" %
                (shlex.quote(sys.executable), shlex.quote(script)))
    os.chmod(path, 0o755)
    return {**RUN_ENV, "PATH": d + os.pathsep + RUN_ENV["PATH"]}


def codes(rc, stdout, stderr, *, allow_empty_red=False):
    """按退出码逐行核验完整记录格式与允许类型，分别返回 (RED 规则码集合, 唯一 FAULT 故障码或 None)；协议不符、含未捕获 Traceback 或超限记录返回 None。"""
    if rc not in (0, 1, 2):
        return None
    if b"Traceback (most recent call last):" in stderr or b"SELFTEST_FAULT:" in stderr or b"SELFTEST_TIMEOUT" in stderr:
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
    if rc == 2 and fault_lines != 1:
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
    """参数、祖先、提交/树上限、引用边界与输出环境类用例：(名字, 通过与否, 实际)。"""
    green, red = heads["proof 改 Thm"], heads["decl 改 proof 的路径"]
    r = repo.path
    results = []

    def expect(name, got, rc, want, extra=True, *, allow_empty_red=False):
        ok = (got[0] == rc
              and codes(got[0], got[1], got[2], allow_empty_red=allow_empty_red) == _expect_codes(rc, want)
              and bool(extra))
        results.append((name, ok, got))

    def expect_green(name, got, sha, role="proof"):
        expect(name, got, 0, set(), got[1] == b"PRECHECK GREEN OK %s role=%s\n" % (sha.encode(), role.encode()))

    def expect_assert_script(name, got):
        results.append((name, got[0] == 0 and got[1] == b"SELFTEST_PASS\n" and got[2] == b"", got))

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
    expect_assert_script("R34 小容量管道下批量 cat-file 交替读写不死锁", got_pipe)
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
    expect_assert_script("R44 保留名检查对百万字节输入保持常数额外内存（不整串 decode/join/split）", got_mem)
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
    # 真实阻塞标准错误路径（无 SIGALRM 平台拒进无保护阻塞写，按契约静默退 2 且不启动 Git、不挂起、无 Traceback）。
    with tempfile.TemporaryDirectory(prefix="precheck-win-blk-") as _nl_dir1:
        win_blk_marker = os.path.join(_nl_dir1, "blk.mark")
        got_blk = run(win_blk_marker, [script, r, base, green, "proof/x"], py=("-c", non_linux))
        win_blk_mark = _read_private_marker(win_blk_marker)
    results.append((
        "R57/R66 非 Linux 平台（模拟无 resource/poll/SIGALRM 的 Windows）阻塞 stderr 直接退 2 且不启动 Git",
        got_blk[0] == 2 and not got_blk[1] and not got_blk[2] and not win_blk_mark,
        got_blk,
    ))
    # 即使调用方提供已设 O_NONBLOCK 的共享标准错误管道，无 SIGALRM 平台也不得走免定时快路径，仍静默退 2 且不启动 Git。
    with tempfile.TemporaryDirectory(prefix="precheck-win-nb-") as _nl_dir2:
        win_nb_marker = os.path.join(_nl_dir2, "nb.mark")
        r_nl, w_nl = os.pipe()
        try:
            import fcntl as _nl_fcntl
            _nl_fcntl.fcntl(w_nl, _nl_fcntl.F_SETFL, _nl_fcntl.fcntl(w_nl, _nl_fcntl.F_GETFL) | os.O_NONBLOCK)
            got_nl = run(win_nb_marker, [script, r, base, green, "proof/x"], py=("-c", non_linux), stderr=w_nl)
            os.close(w_nl); w_nl = None
            nl_chunks = []
            while True:
                _ch = os.read(r_nl, 65536)
                if not _ch:
                    break
                nl_chunks.append(_ch)
            nl_err = b"".join(nl_chunks)
            win_nb_mark = _read_private_marker(win_nb_marker)
        finally:
            os.close(r_nl)
            if w_nl is not None:
                os.close(w_nl)
    results.append((
        "R57/R66 非 Linux 平台共享 O_NONBLOCK stderr 管道不跳过定时保护且直接退 2 不启动 Git",
        got_nl[0] == 2 and not got_nl[1] and not nl_err and not win_nb_mark,
        (got_nl[0], got_nl[1], nl_err),
    ))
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
    expect("R57 非 Linux 平台（模拟 darwin 含 SIGALRM）输出 prlimit GIT 故障并退 2 且不启动 Git",
           got_dar, 2, {"GIT"}, not got_dar[1] and b"prlimit" in got_dar[2] and not dar_mark)
    # R57：基线提交头损坏且非祖先时，须在祖先关系判定前即报 GIT 而非 NOT_ANCESTOR。
    got = run(script, [r, repo.bad_parent_self, sibling, "proof/x"])
    expect("R57 坏 parent 基线遇非祖先候选报 GIT 而非 NOT_ANCESTOR", got, 2, {"GIT"}, not got[1])
    got = run(script, [r, repo.bad_commit_heads["缺少 author 头"], sibling, "proof/x"])
    expect("R57 缺 author 基线遇非祖先候选报 GIT 而非 NOT_ANCESTOR", got, 2, {"GIT"}, not got[1])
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
    expect("R60 真实 Git：指向仓外路径符号链接 refs/heads/ExtSym 闭环报 GIT",
           run(script, [r, base, "refs/heads/ExtSym", "proof/x"]), 2, {"GIT"})
    expect("R60 真实 Git：局部相对符号链接 refs/tags/SymLocalHead 闭环报 GIT",
           run(script, [r, base, "refs/tags/SymLocalHead", "proof/x"]), 2, {"GIT"})
    expect("R60 真实 Git：点前缀相对符号链接 refs/tags/SymDotRefs 闭环报 GIT",
           run(script, [r, base, "refs/tags/SymDotRefs", "proof/x"]), 2, {"GIT"})
    expect("R60 真实 Git：以 refs/ 开头但非法引用名符号链接 refs/tags/SymLockCase 闭环报 GIT",
           run(script, [r, base, "refs/tags/SymLockCase", "proof/x"]), 2, {"GIT"})
    expect("R57 真实 Git：超长松散引用 refs/heads/HugeRef 报 GIT",
           run(script, [r, base, "refs/heads/HugeRef", "proof/x"]), 2, {"GIT"})
    expect_green("R57 真实 Git：链接工作树每工作树引用 refs/worktree/topic 正常放行",
                 run(script, [repo.linked_wt, base, "refs/worktree/topic", "proof/x"]), green)
    expect("R57 真实 Git：链接工作树不越界回退主仓每工作树引用 refs/worktree/Topic 报 BAD_REV",
           run(script, [repo.linked_wt, base, "refs/worktree/Topic", "proof/x"]), 2, {"BAD_REV"})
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
    expect("绿例遇管道断开", (got[0], b"", got[2]), 2, {"OUTPUT"}, b"Broken pipe" in got[2])
    rd, wr = os.pipe()
    os.close(rd)
    got = run(script, [r, base, red, "decl/x"], stdout=wr, stderr=subprocess.PIPE)
    os.close(wr)
    expect("红例遇管道断开", (got[0], b"", got[2]), 1, set(), allow_empty_red=True)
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
        expect(label, (got[0], b"", got[2]), want_rc, want_codes, still_blocking, allow_empty_red=(want_rc == 1))
    rd, wr = os.pipe()
    os.close(rd)
    got = run(script, [r, base, "refs/heads/no-such-branch", "proof/x"], stdout=subprocess.PIPE, stderr=wr)
    os.close(wr)
    results.append(("R43 show-ref 故障遇标准错误管道断开仍保持退出码 2（不落成 120）", got[0] == 2 and not got[1], got))
    rd, wr = os.pipe()
    os.close(rd)
    got = run(script, [repo.warn_config_repo, base, green, "proof/x"], env=repo.warn_show_ref,
              stdout=subprocess.PIPE, stderr=wr)
    os.close(wr)
    results.append(("R46 绿例遇标准错误管道断开且 Git 输出警告时仍返回退出码 0 与绿行",
                    got[0] == 0 and got[1] == b"PRECHECK GREEN OK %s role=proof\n" % green.encode(), got))
    close_in_err = "import os, sys; os.close(0); os.close(2); os.execv(sys.executable, [sys.executable, '-I', '-B', *sys.argv[1:]])"
    got_closed = run(script, [repo.warn_config_repo, base, green, "proof/x"],
                     env=repo.warn_show_ref, py=("-c", close_in_err),
                     stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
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
    results.append((
        "R47 标准输入与标准错误均关闭时 Git 警告不写入复用的 fd 2 管道（绿例仍退 0）",
        got_closed[0] == 0 and got_closed[1] == r47_green and got_r47_c[0] == 0 and got_r47_c[1] == r47_green and r47_status == b"CLEAN\n",
        (got_r47_c[0], got_r47_c[1], r47_status),
    ))
    close_stdout = "import os, sys; os.close(1); os.execv(sys.executable, [sys.executable, '-I', '-B', *sys.argv[1:]])"
    got = run(script, [r, base, green, "proof/x"], env=RUN_ENV, py=("-c", close_stdout),
              stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
    expect("绿例遇标准输出关闭", (got[0], b"", got[2]), 2, {"OUTPUT"}, b"Bad file descriptor" in got[2])
    ascii_env = {"PATH": RUN_ENV["PATH"], "LC_ALL": "C"}
    got = run(script, [r, base, green, "proof/x"], env=ascii_env, py=("-X", "utf8=0"))
    expect("ASCII locale 绿行", got, 0, set(),
           got[1] == b"PRECHECK GREEN OK %s role=proof\n" % green.encode("ascii"))
    got = run(script, [r, base, red, "decl/x"], env=ascii_env, py=("-X", "utf8=0"))
    expect("ASCII locale 红行", got, 1, {"PATH_SCOPE"}, "decl 角色不得改此路径".encode("utf-8") in got[1])
    got = run(script, [r, base, heads["含换行路径"], "proof/x"])
    expect("红行里换行被转义", got, 1, {"PATH_GRAMMAR"}, got[1].count(b"\n") == 1 and b"A\\x0aB" in got[1])
    return results


def tables(script):
    """规则 5 的结构断言：内容角色的表不碰受信面，infra 的表只有受信面加说明文档。"""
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
    return [("角色表互斥", bool(ok), None)]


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


def suite(script, tmp):
    repo, base, heads, parents = build(tmp)
    results = []
    for name, _, branch, approved, rc, want, *_ in CASES:
        argv = [repo.path, parents[name], heads[name], b(branch)]
        got = run(script, (["--trusted-change-approved"] if approved else []) + argv)
        green_line = got[0] != 0 or got[1] == b"PRECHECK GREEN OK %s role=%s\n" % (heads[name].encode(),
                                                                                     expected_role(branch))
        obj_want = _EXACT_CASE_OBJ_PREFIX.get(name)
        obj_ok = obj_want is None or obj_want in got[1]
        ok = got[0] == rc and codes(got[0], got[1], got[2]) == _expect_codes(rc, want) and bool(green_line) and obj_ok
        results.append((name, ok, got))
    results += special(script, repo, base, heads) + tables(script)
    failed = [r for r in results if not r[1]]
    for name, ok, got in failed:
        out("FAIL %s: rc=%s\n%s%s" % (name, got and got[0], got and got[1].decode("utf-8", "replace") or "",
                                      got and got[2].decode("utf-8", "replace") or ""))
    return len(results), len(failed)


def main(argv):
    if argv[1:]:
        out("用法：selftest.py\n")
        return 2
    if sys.platform != "linux":
        out("precheck 自测须在具备 /usr/bin/prlimit 内存硬限额的 Linux 环境运行\n")
        return 2
    if os.getpid() == 1:
        out("precheck 自测拒绝以 Linux PID 1 运行\n")
        return 2
    tmp = tempfile.mkdtemp(prefix="precheck-selftest-")
    try:
        if not _check_tmp_exec(tmp):
            out("precheck 自测需要可执行的临时目录（当前 TMPDIR 可能挂载为 noexec，无法执行 git 包装夹具）\n")
            return 2
        total, failed = suite(PRECHECK, tmp)
        out("SELFTEST %d 例，失败 %d 例\n" % (total, failed))
        ok = not failed
    finally:
        shutil.rmtree(tmp, ignore_errors=True)
    out("SELFTEST %s\n" % ("PASS" if ok else "FAIL"))
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
