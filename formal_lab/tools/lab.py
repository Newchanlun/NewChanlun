"""研究库入口。先加载 scripts/fm_env.sh，再以 python3 -I 运行。"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import secrets
import shutil
import subprocess
import tempfile


LAB = Path(__file__).resolve().parents[1]
MANUAL = ("name", "topic", "source", "search_bound", "note")
COMPUTED = (
    "kind", "module", "statement_hash", "refs_locked", "refs_unlocked",
    "refs_local", "pure", "axioms", "base_commit", "stale",
)
KINDS = ("proved", "refuted", "open")
LANES = {k.title() for k in KINDS}
REFS = ("refs_locked", "refs_unlocked", "refs_local")

BRIEF = """研究库交接（formal_lab/README.md）
* 反例先行：调用 python3 -I formal_lab/tools/sm.py falsify --pred <常量全名> --len <a>..<b>。
* 对撞找分离路径：调用 python3 -I formal_lab/tools/sm.py separate --a <常量全名> --b <常量全名> --len <a>..<b>。
* 定理证完后：调用 python3 -I formal_lab/tools/sm.py drop --module <模块全名> --out <文件>，查多余前提。
* 反例：把原陈述写成 Prop 定义 X，将内核可检的否定证明 X_refuted : ¬ X 放入 ChanLab/Refuted/<主题>/。
* 分离路径：证明两条路径不同的定理放 ChanLab/Proved/<主题>/；若是否定具名陈述，按反例入库。
* 不可证报告标为研究项的陈述：只写 Prop 定义，放 ChanLab/Open/<主题>/；证出或否证时移动文件，原陈述逐字不动。
* 预研 Lean 件：按已有证明、已有否定证明、仍无证明分流。每条声明只登记一行；定义与其同名后缀证明合计一行。
* 期权、希腊值、敞口等金融扩展放 ChanLab/<形态>/Fin/<子题>/，topic 写 Fin；扩展层之外的研究模块不得导入扩展层；扩展层结论不得引作原典依据，永不升进 formal_math。
* 追平时台账冲突：git config merge.chanlab-ledger.driver "python3 -I formal_lab/tools/lab.py merge-ledger %O %A %B" 后重新 merge。
* 在 ledger.jsonl 手填 name、topic、source、search_bound、note；其余字段由 admit 现算。票面留对应条目及陈述摘要。
* 在仓库根运行 source scripts/fm_env.sh，随后 python3 -I formal_lab/tools/lab.py admit，提交前运行同一命令加 --check。
* 研究结论如要升格，照主线 decl、proof 角色和非作者评审流程办理。"""


def packed(value):
    return json.dumps(value, ensure_ascii=False, separators=(",", ":"), allow_nan=False)


def ledger_text(rows):
    return "".join(
        packed({key: row[key] for key in MANUAL + COMPUTED}) + "\n"
        for row in sorted(rows, key=lambda row: row["name"])
    )


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"键重复：{key}")
        result[key] = value
    return result


def ledger_rows(text, label):
    """台账文本按 name 取行。只查合并需要的形态，完整校验留给 admit。"""
    rows = {}
    for lineno, line in enumerate(text.splitlines(), 1):
        where = f"{label}:{lineno}"
        try:
            row = json.loads(line, object_pairs_hook=unique_object)
        except ValueError as error:
            raise ValueError(f"{where} {error}") from None
        if not isinstance(row, dict) or not isinstance(row.get("name"), str):
            raise ValueError(f"{where} 每行须是带字符串 name 的 JSON 对象")
        if row.keys() - set(MANUAL + COMPUTED):
            raise ValueError(f"{where} 包含未知字段")
        if row["name"] in rows:
            raise ValueError(f"{where} 重名 {row['name']}")
        rows[row["name"]] = row
    return rows


def merge_ledgers(base, ours, theirs):
    """按 name 三方合并台账文本，返回（合并文本，冲突名单，须重跑 admit 的名单，删除名单）。

    一侧与 base 相同时取另一侧；两侧都相对 base 改动时，手填字段不同算冲突。
    base 有这一行、两侧手填字段相同而只差现算字段时取 ours，记入须重跑名单，由 admit 重算。
    base 没有这一行而两侧新增的内容不同，即使手填字段相同也算冲突：两侧可能在不同模块里
    各自新增了同名声明，没有共同祖先可以证明差异只是现算字段漂移。
    base 有、合并结果没有的行列入删除名单：base 取错（例如拿主干现状冒充共同祖先）
    会把对侧缺的行都当成删除，所以删除一律报出，不静默。
    输出按 name 排序、键按台账规范次序，完整行与 ledger_text 逐字节一致。"""
    sides = [ledger_rows(text, label) for text, label in ((base, "base"), (ours, "ours"), (theirs, "theirs"))]
    def line(row):
        return packed({k: row[k] for k in MANUAL + COMPUTED if k in row}) + "\n"

    def manual(row):
        return [row.get(k) for k in MANUAL]

    lines, conflicts, recompute, deleted = [], [], [], []
    for name in sorted(set().union(*sides)):
        b, o, t = (side.get(name) for side in sides)
        if o == t or t == b:
            pick = o
        elif o == b:
            pick = t
        elif b is not None and o is not None and t is not None and manual(o) == manual(t):
            pick = o
            recompute.append(name)
        else:
            conflicts.append(name)
            lines.append(
                "<<<<<<< ours\n" + (line(o) if o else f"（ours 已删除 {name}）\n")
                + "=======\n" + (line(t) if t else f"（theirs 已删除 {name}）\n") + ">>>>>>> theirs\n"
            )
            continue
        if pick is not None:
            lines.append(line(pick))
        elif b is not None:
            deleted.append(name)
    return "".join(lines), conflicts, recompute, deleted


def merge_ledger_files(base, ours, theirs, out):
    """git 合并驱动入口：结果写到 out（驱动约定为 %A），有冲突时退出非 0。"""
    texts = (Path(p).read_text(encoding="utf-8") for p in (base, ours, theirs))
    text, conflicts, recompute, deleted = merge_ledgers(*texts)
    Path(out).write_text(text, encoding="utf-8")
    for name in deleted:
        print(f"LAB MERGE DELETE {name} 合并结果不再含共同祖先的这一行（两侧都删除，或一侧删除、另一侧未改）；若非本意，先核对共同祖先是否取对")
    for name in recompute:
        print(f"LAB MERGE RECOMPUTE {name} 两侧都改了现算字段、手填字段相同，已取 ours，合并后须运行 lab.py admit")
    for name in conflicts:
        print(f"LAB MERGE CONFLICT {name} 两侧改动无法自动合并（手填字段不同，或无共同祖先的同名新增），已写入冲突标记")
    print(
        f"LAB MERGE {'CONFLICT' if conflicts else 'OK'} 冲突 {len(conflicts)} "
        f"待重算 {len(recompute)} 删除 {len(deleted)} "
        + (f"合并后 {text.count(chr(10))} 行" if not conflicts else "结果含冲突标记，解决后运行 admit")
    )
    return 1 if conflicts else 0


def merge_selftest():
    """台账三方合并的纯 Python 用例，返回 (标签, 是否通过) 列表。"""
    def row(name, note="", **computed):
        r = {"name": name, "topic": "T", "source": "#0", "search_bound": "", "note": note}
        return packed(r | computed) + "\n"
    full = {k: v for k, v in zip(COMPUTED, ("proved", "M", "h", [], [], [], True, [], "c", False))}
    a, b, c = row("A"), row("B"), row("C")
    cases = []
    text, conf, rec, _ = merge_ledgers(a, a + c, a + b)
    cases.append(("merge/both_add", text == a + b + c and not conf and not rec))
    text, conf, _, _ = merge_ledgers(a + b, row("A", "改") + b, a + b)
    cases.append(("merge/ours_edit", text == row("A", "改") + b and not conf))
    text, conf, _, gone = merge_ledgers(a + b, a + b, b)
    cases.append(("merge/theirs_delete", text == b and not conf and gone == ["A"]))
    text, conf, _, _ = merge_ledgers(a, row("A", "甲"), row("A", "乙"))
    cases.append(("merge/manual_conflict", conf == ["A"] and "<<<<<<< ours" in text))
    text, conf, _, _ = merge_ledgers(a, row("A", "改"), "")
    cases.append(("merge/edit_vs_delete", conf == ["A"] and "theirs 已删除" in text))
    ours, theirs = row("A", **full), row("A", **(full | {"base_commit": "d"}))
    text, conf, rec, _ = merge_ledgers(a, ours, theirs)
    cases.append(("merge/computed_only", text == ours and not conf and rec == ["A"]))
    text, conf, rec, _ = merge_ledgers("", ours, theirs)
    cases.append(("merge/both_add_differ", conf == ["A"] and not rec and "<<<<<<< ours" in text))
    text, conf, rec, _ = merge_ledgers(a, ours, a)
    cases.append(("merge/one_side_computed", text == ours and not conf and not rec))
    shuffled = packed(dict(reversed(list(json.loads(ours).items())))) + "\n"
    rows = [json.loads(row(n, **full)) for n in ("B", "A")]
    text, _, _, _ = merge_ledgers("", shuffled + row("B", **full), "")
    cases.append(("merge/canonical", text == ledger_text(rows)))
    try:
        merge_ledgers("", a + a, "")
        cases.append(("merge/duplicate", False))
    except ValueError:
        cases.append(("merge/duplicate", True))
    return cases


def print_issues(issues):
    for code, obj, detail in sorted(set(issues)):
        print(f"LAB RED {code} {obj} {detail}")
    return 1


def build_issues(result, obj):
    lines = result.stdout.splitlines()
    reasons = [
        line for line in lines
        if line.startswith(("error:", "warning:")) and line != "error: build failed"
    ]
    return [
        ("BUILD_WFAIL", obj, reason)
        for reason in (reasons or lines[-1:] or [f"退出 {result.returncode}"])
    ]


# 文本门只看源码记号，不把文档、块注释、字符串算成 Lean 命令。
COMMENT_END = re.compile(r"/-|-/")
TOKEN = re.compile(
    r'(?P<comment>--|/-)|(?P<raw>r#*")|(?P<interp>[sf]!\x22)|(?P<string>")|'
    r"(?P<char>'(?:[^'\\\n]|\\(?:[^\n]|x[0-9a-fA-F]{2}))')|"
    r"(?P<quoted>«[^»]*»)|(?P<word>[\w#][\w'.]*|[{}]|@\[|[\[\]])"
)


def tokens(source, start=0, stop_at_brace=False):
    depth = 0
    while match := TOKEN.search(source, start):
        start = match.end()
        val = match[0]
        if match.lastgroup == "comment":
            if val == "--":
                nl = source.find("\n", start)
                start = len(source) if nl < 0 else nl + 1
            else:
                nesting = 1
                while nesting:
                    end = COMMENT_END.search(source, start)
                    if end is None:
                        return len(source)
                    nesting += 1 if end[0] == "/-" else -1
                    start = end.end()
        elif match.lastgroup == "raw":
            close = '"' + val[1:-1]
            end = source.find(close, start)
            start = len(source) if end < 0 else end + len(close)
        elif match.lastgroup in ("string", "interp"):
            while start < len(source):
                c = source[start]
                start += 1
                if c == "\\":
                    start += 1
                elif c == '"':
                    break
                elif match.lastgroup == "interp" and c == "{":
                    if source[start:start + 1] == "{":
                        start += 1
                    else:
                        start = yield from tokens(source, start, stop_at_brace=True)
            yield "<字符串>", match.start()
        elif match.lastgroup == "word":
            if stop_at_brace:
                if val == "}" and depth == 0:
                    return start
                depth += (val == "{") - (val == "}")
            else:
                yield val, match.start()
        else:
            yield val, match.start()
    return len(source)


# 构建期能执行研究库代码的源码结构（#2665 验收第 4 项）。
COMPILE_TIME_WORDS = frozenset({
    "meta", "#guard", "run_cmd", "run_elab", "run_meta", "run_tac", "by_elab",
    "elab", "elab_rules", "macro", "macro_rules", "syntax", "declare_syntax_cat", "binder_predicate",
    "notation", "infix", "infixl", "infixr", "prefix", "postfix",
    "native_decide", "native", "unsafe", "implemented_by", "extern",
    "plausible", "slim_check", "#test", "#sample",
})
COMPILE_TIME_PREFIXES = ("builtin_", "register_", "declare_")
COMPILE_TIME_INFIXES = ("simproc", "sevalproc")
NATIVE_CONSTANTS = frozenset({"reduceBool", "reduceNat", "ofReduceBool", "ofReduceNat"})
CODE_ATTRIBUTES = frozenset({
    "init", "macro", "tactic", "delab", "app_unexpander", "formatter", "parenthesizer",
    "code_action", "incremental", "library_suggestions", "env_linter", "cpass",
    "norm_num", "positivity", "aesop",
})
CODE_ATTRIBUTE_SUFFIXES = (
    "_init", "_elab", "_parser", "_delab", "_formatter", "_parenthesizer", "_unexpander",
    "_tactic", "_discharger", "_code_action", "_precheck", "_linter",
)


def compile_time_word(word):
    last = word.rsplit(".", 1)[-1]
    return (
        word in COMPILE_TIME_WORDS or word.startswith(COMPILE_TIME_PREFIXES)
        or any(x in word for x in COMPILE_TIME_INFIXES) or last in NATIVE_CONSTANTS
    )


def code_attribute(word):
    return (
        word in CODE_ATTRIBUTES or word.startswith(COMPILE_TIME_PREFIXES)
        or word.endswith(CODE_ATTRIBUTE_SUFFIXES) or any(x in word for x in COMPILE_TIME_INFIXES)
    )


def text_issues(path, source):
    last = ""
    attribute = 0
    for raw, offset in tokens(source):
        # «init» 与 init 是同一个标识符。
        word = raw.replace("«", "").replace("»", "")
        code = detail = None
        if attribute:
            attribute += (word in ("[", "@[")) - (word == "]")
        elif word == "@[" or (word == "[" and last == "attribute"):
            attribute = 1
        if attribute and code_attribute(word):
            code, detail = "TEXT_COMPILE_TIME_CODE", f"定理库不得使用注册执行代码的属性 {word}"
        elif word == "#eval":
            code, detail = "TEXT_EVAL", "定理库不得使用 #eval"
        elif word in ("initialize", "builtin_initialize"):
            code, detail = "TEXT_INITIALIZE", f"定理库不得使用 {word}"
        elif compile_time_word(word):
            code, detail = "TEXT_COMPILE_TIME_CODE", f"定理库不得使用构建期执行代码的 {word}"
        elif last == "set_option" and (
            word == "linter" or word.startswith(("linter.", "«linter»"))
        ):
            code, detail = "TEXT_LINTER", "定理库不得局部调整 linter"
        if code:
            yield code, f"{path}:{source.count(chr(10), 0, offset) + 1}", detail
        last = word


def lean_sources(root):
    for directory, children, files in os.walk(root):
        children[:] = sorted(n for n in children if not n.startswith("."))
        for name in sorted(files):
            if name.endswith(".lean"):
                yield Path(directory) / name


class Project:
    def __init__(self, root, git_root=None):
        self.root = root
        self.main = root.parent / "formal_math"
        self.git_root = git_root or root.parent
        self.ledger = root / "ledger.jsonl"
        # 源码门：文本门与模块头的 meta import 检查。只有自测的桩会关掉它，单独检验构建后的核对。
        self.source_gate = True

    def run(self, *args, input=None):
        return subprocess.run(
            args, cwd=self.root, input=input, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            encoding="utf-8", errors="replace", check=False,
        )

    def read_ledger(self, complete=False):
        rows, issues = {}, []
        for lineno, line in enumerate(self.ledger.read_text(encoding="utf-8").splitlines(), 1):
            obj = f"ledger.jsonl:{lineno}"
            try:
                row = json.loads(line, object_pairs_hook=unique_object)
                if not isinstance(row, dict):
                    raise ValueError("每行必须是一个 JSON 对象")
                for k in MANUAL:
                    if not isinstance(row.get(k), str):
                        raise ValueError(f"{k} 需要字符串")
                if not all(row[k].strip() for k in ("name", "topic", "source")):
                    raise ValueError("name、topic、source 不得为空")
                if row.keys() - set(MANUAL + COMPUTED):
                    raise ValueError("包含未知字段")
                if complete and set(row) != set(MANUAL + COMPUTED):
                    raise ValueError("缺少现算字段，请先运行 admit")
                if complete and (
                    row["kind"] not in KINDS or not isinstance(row["module"], str)
                    or not all(isinstance(row[k], list) for k in REFS)
                    or type(row["stale"]) is not bool
                ):
                    raise ValueError("现算字段的值无效，请重新运行 admit")
                name = row["name"]
                if name in rows:
                    issues.append(("LEDGER_DUPLICATE", name, "同一声明只能登记一行"))
                else:
                    rows[name] = row
            except ValueError as error:
                issues.append(("LEDGER_FORMAT", obj, str(error)))
        return rows, issues

    def save_ledger(self, rows):
        # 仅在全部检查通过后替换，失败不动原台账。
        with tempfile.NamedTemporaryFile(
            dir=self.root, mode="w", encoding="utf-8", delete=False,
        ) as sink:
            path = Path(sink.name)
            try:
                sink.write(ledger_text(rows))
                sink.close()
                path.chmod(self.ledger.stat().st_mode & 0o777)
                path.replace(self.ledger)
            finally:
                path.unlink(missing_ok=True)

    def source_material(self):
        files = [["main", str(path)] for path in lean_sources(self.main)]
        modules, issues = [], []
        for lane, top in (("study", "ChanLab"), ("tool", "ChanLabTools")):
            paths = list(lean_sources(self.root / top))
            root_file = self.root / (top + ".lean")
            if root_file.exists():
                paths.append(root_file)
            for path in sorted(paths):
                rel = path.relative_to(self.root)
                parts = rel.with_suffix("").parts
                if not all(part.isidentifier() for part in parts):
                    issues.append(("MODULE_PATH", str(rel), "文件路径须由 Lean 模块名段组成"))
                if lane == "study":
                    if len(parts) < 4 or parts[1] not in LANES:
                        issues.append(("LANE_PATH", str(rel), "研究模块须落在形态及主题目录内"))
                    if self.source_gate:
                        issues.extend(text_issues(rel, path.read_text(encoding="utf-8")))
                if lane == "tool" and len(parts) < 2:
                    issues.append(("MODULE_PATH", str(rel), "工具模块须落在 ChanLabTools/ 下"))
                files.append([lane, str(rel)])
                modules.append(".".join(parts))
        files += [
            ["tool", str(path.relative_to(self.root))]
            for path in sorted((self.root / "tools").glob("*.lean"))
        ]
        if (self.root / "lakefile.lean").exists():
            issues.append(("LAKE_CONFIG", "lakefile.lean", "研究包只用 lakefile.toml，Lean 配置会在 lake 启动时执行"))
        return files, modules, issues

    def trusted_inputs(self):
        # 审计结论依赖的、不应被构建改动的文件：审计与入库程序、台账、主线锁、包配置。
        paths = [
            path for path in (self.root / "tools").rglob("*")
            if path.is_file() and "__pycache__" not in path.relative_to(self.root).parts
        ]
        paths += [
            self.ledger, self.main / "statement-lock.json",
            self.root / "lakefile.toml", self.root / "lean-toolchain", self.root / "lake-manifest.json",
        ]
        return {os.path.relpath(path, self.root.parent): path for path in sorted(paths)}

    def seal(self, vault):
        """构建前把受信输入复制到工作树外，记下 SHA-256；审计只从副本运行。"""
        vault = Path(vault).resolve()
        if vault.is_relative_to(self.root.parent.resolve()) or vault.is_relative_to(Path(self.git_root).resolve()):
            raise ValueError(f"受信副本须在工作树之外：{vault}")
        digests = self.digests()
        for rel, path in self.trusted_inputs().items():
            if digests[rel] is not None:
                copy = vault / "trusted" / rel
                copy.parent.mkdir(parents=True, exist_ok=True)
                copy.write_bytes(path.read_bytes())
        return digests

    def digests(self):
        return {
            rel: hashlib.sha256(path.read_bytes()).hexdigest() if path.is_file() else None
            for rel, path in self.trusted_inputs().items()
        }

    def tampered(self, digests):
        now = self.digests()
        return [
            ("TOOLS_TAMPERED", rel, "构建期间受信输入被改动、新增或删除，不再往下审计")
            for rel in sorted(set(now) | set(digests)) if now.get(rel) != digests.get(rel)
        ]

    def audit(self, vault, mode, items, *args):
        prefix = f"LABREC:{secrets.token_hex(16)}:"
        program = Path(vault) / "trusted" / os.path.relpath(self.root / "tools" / "Audit.lean", self.root.parent)
        with tempfile.NamedTemporaryFile(mode="w", encoding="utf-8", dir=vault) as manifest:
            manifest.write(packed(items))
            manifest.flush()
            result = self.run(
                "lake", "env", "lean", "--run", str(program), mode,
                manifest.name, *args, input=prefix + "\n",
            )
        if result.returncode:
            return {}, [
                ("AUDIT", mode, line) for line in result.stdout.splitlines() if line.strip()
            ] or [("AUDIT", mode, f"退出 {result.returncode}")]
        entries, issues = {}, []
        try:
            records = [
                json.loads(line[len(prefix):])
                for line in result.stdout.splitlines()
                if line.startswith(prefix)
            ]
            if not records or records.pop() != ["done", len(items)]:
                raise ValueError("审计没有完整处理清单")
            for tag, *fields in records:
                if tag == "red":
                    code, obj, detail = fields
                    if mode == "headers" and Path(obj).is_absolute():
                        obj = str(Path(obj).relative_to(self.main.parent))
                    issues.append((code, obj, detail))
                elif tag == "entry" and mode == "environment":
                    n, k, mod, statement, locked, unlocked, local, axioms = fields
                    if n in entries:
                        issues.append(("AUDIT_DUPLICATE", n, "环境中有重复研究条目"))
                    entries[n] = {
                        "kind": k, "module": mod,
                        "statement_hash": hashlib.sha256(packed(statement).encode()).hexdigest(),
                        "refs_locked": locked, "refs_unlocked": unlocked, "refs_local": local,
                        "pure": not (unlocked or local), "axioms": axioms, "stale": False,
                    }
                elif tag == "impact" and mode == "impact":
                    n, hit, via = fields
                    if (
                        not isinstance(n, str) or type(hit) is not bool
                        or not isinstance(via, list) or not all(isinstance(v, str) for v in via)
                    ):
                        raise ValueError("impact 审计记录格式无效")
                    if n in entries:
                        issues.append(("AUDIT_DUPLICATE", n, "impact 输出了重复研究条目"))
                    entries[n] = {"hit": hit, "via": via}
                else:
                    raise ValueError("审计输出未知记录")
        except (ValueError, TypeError) as error:
            issues.append(("AUDIT_OUTPUT", mode, str(error)))
        return entries, issues

    def base_commit(self):
        # 只钉源包的提交，不把研究库自身或主包 README 指针纳入版本。
        result = self.run(
            "git", "-C", str(self.git_root), "log", "-1", "--format=%H", "HEAD",
            "--", ":(top)formal_math", ":(top,exclude)formal_math/README.md",
        )
        commit = result.stdout.strip()
        if result.returncode or not re.fullmatch(r"[0-9a-f]{40}", commit):
            raise ValueError("无法定位 formal_math 所在提交")
        return commit

    def known_base(self, commit):
        # 台账里留存的基线须是当前检出的祖先提交，防止手填任意值。
        if not isinstance(commit, str) or not re.fullmatch(r"[0-9a-f]{40}", commit):
            return False
        return self.run(
            "git", "-C", str(self.git_root), "merge-base", "--is-ancestor", commit, "HEAD",
        ).returncode == 0

    def admit(self, check):
        with tempfile.TemporaryDirectory(prefix="chanlab-audit-") as vault:
            return self.admit_sealed(vault, check)

    def admit_sealed(self, vault, check):
        digests = self.seal(vault)
        trusted = Path(vault) / "trusted"
        files, modules, issues = self.source_material()
        ledger, ledger_issues = self.read_ledger()
        ledger_bytes = self.ledger.read_bytes()
        issues.extend(ledger_issues)
        _, header_issues = self.audit(vault, "headers", files)
        issues.extend(x for x in header_issues if self.source_gate or x[0] != "META_IMPORT")
        if issues:
            return None, issues

        build = self.run("lake", "build", "--wfail", "ChanLab", "ChanLabTools")
        # 构建会执行研究库与工具库的代码；先核对受信输入，再看构建结果。
        if tampered := self.tampered(digests):
            return None, tampered
        if build.returncode:
            return None, build_issues(build, "ChanLab")
        lock = trusted / os.path.relpath(self.main / "statement-lock.json", self.root.parent)
        entries, issues = self.audit(vault, "environment", modules, str(lock))
        if issues:
            return None, issues
        if tampered := self.tampered(digests):
            return None, tampered

        for n in entries.keys() - ledger.keys():
            issues.append(("LEDGER_MISSING", n, "环境有条目，台账缺行"))
        for n in ledger.keys() - entries.keys():
            issues.append(("LEDGER_EXTRA", n, "台账有记录，环境没有对应条目"))
        commit = self.base_commit()
        settled = [k for k in COMPUTED if k != "base_commit"]
        for n in entries.keys() & ledger.keys():
            entry = entries[n]
            kept = ledger[n].get("base_commit")
            same = all(
                k in ledger[n] and packed(ledger[n][k]) == packed(entry[k]) for k in settled
            )
            # 基线记条目首次入库或现算字段变化时的主线提交；主线前进而条目未变时保留原值。
            entry["base_commit"] = kept if same and self.known_base(kept) else commit
            if check:
                keys = [
                    k for k in COMPUTED
                    if k not in ledger[n] or packed(ledger[n][k]) != packed(entry[k])
                ]
                if keys:
                    issues.append(("LEDGER_COMPUTED", n, "现算字段不一致：" + "、".join(keys)))
            entry.update((k, ledger[n][k]) for k in MANUAL)
        if not issues:
            if check:
                if ledger_bytes != ledger_text(entries.values()).encode("utf-8"):
                    issues.append(("LEDGER_CANONICAL", "ledger.jsonl", "行序、键序或编码不规范"))
            else:
                self.save_ledger(entries.values())
        return len(entries), issues

    def stale(self):
        rows, issues = self.read_ledger(complete=True)
        if issues:
            return [], issues
        # 工具链或依赖配置不可用不是研究模块失效。
        ready = self.run("lake", "env", "lean", "--version")
        if ready.returncode:
            return [], [("STALE_ENV", "formal_math", ready.stdout.strip().replace("\n", " "))]
        # 按模块构建，使一个坏模块不影响不依赖它的条目。
        modules = sorted({row["module"] for row in rows.values()})
        digests = self.digests()
        bad = set()
        for m in modules:
            if not all(p.isidentifier() for p in m.split(".")) or not m.startswith("ChanLab."):
                return [], [("LEDGER_FORMAT", m, "台账模块不在 ChanLab 内")]
            build = self.run("lake", "build", "--wfail", "+" + m)
            if build.returncode:
                bad.add(m)
        if tampered := self.tampered(digests):
            return [], tampered
        for row in rows.values():
            row["stale"] = row["module"] in bad
        self.save_ledger(rows.values())
        return sorted((row["name"], row["module"]) for row in rows.values() if row["stale"]), []

    def impact(self, target, *, proofs=False, topic=None):
        with tempfile.TemporaryDirectory(prefix="chanlab-audit-") as vault:
            return self.impact_sealed(vault, target, proofs=proofs, topic=topic)

    def impact_sealed(self, vault, target, *, proofs=False, topic=None):
        if not isinstance(target, str) or not target.strip() or any(c.isspace() for c in target):
            return None, [("IMPACT_UNKNOWN", str(target), "目标常量名无效")]
        digests = self.seal(vault)
        trusted = Path(vault) / "trusted"
        files, modules, issues = self.source_material()
        rows, ledger_issues = self.read_ledger(complete=True)
        issues.extend(ledger_issues)
        _, header_issues = self.audit(vault, "headers", files)
        issues.extend(x for x in header_issues if self.source_gate or x[0] != "META_IMPORT")
        if issues:
            return None, issues

        build = self.run("lake", "build", "--wfail", "ChanLab", "ChanLabTools")
        if tampered := self.tampered(digests):
            return None, tampered
        if build.returncode:
            return None, build_issues(build, "ChanLab")

        selected = [
            row for row in sorted(rows.values(), key=lambda row: row["name"])
            if topic is None or row["topic"] == topic
        ]
        items = [[row["name"], row["kind"], row["module"]] for row in selected]
        lock = trusted / os.path.relpath(self.main / "statement-lock.json", self.root.parent)
        with tempfile.NamedTemporaryFile(mode="w", encoding="utf-8", dir=vault) as mods_manifest:
            mods_manifest.write(packed(modules))
            mods_manifest.flush()
            entries, issues = self.audit(
                vault, "impact", items, mods_manifest.name, str(lock),
                target, "1" if proofs else "0",
            )
        if issues:
            return None, issues
        if tampered := self.tampered(digests):
            return None, tampered
        wanted = {row["name"] for row in selected}
        if set(entries) != wanted:
            return None, [("AUDIT_OUTPUT", "impact", "impact 返回的条目集合与台账清单不一致")]
        hits = [
            {**row, "via": entries[row["name"]]["via"]}
            for row in selected
            if entries[row["name"]]["hit"]
        ]
        return hits, []


def query(rows, args):
    return [
        row for row in sorted(rows, key=lambda row: row["name"])
        if (args.decl is None or any(args.decl in row[key] for key in REFS))
        and (args.topic is None or row["topic"] == args.topic)
        and (args.kind is None or row["kind"] == args.kind)
        and (not args.stale or row["stale"])
    ]


def status(proj, args):
    rows, issues = proj.read_ledger(complete=True)
    if issues:
        return print_issues(issues)
    found = query(rows.values(), args)
    if args.json:
        print(packed(found))
    else:
        for row in found:
            state = "过期" if row["stale"] else "当前"
            print(f"{row['name']}\t{row['topic']}\t{row['kind']}\t{state}\t{row['module']}")
        print(f"共 {len(found)} 条")
    return 0


def impact(proj, args):
    hits, issues = proj.impact(args.target, proofs=args.proofs, topic=args.topic)
    if issues:
        return print_issues(issues)
    if args.json:
        print(packed(hits))
    else:
        for row in hits:
            state = "过期" if row["stale"] else "当前"
            via = ",".join(row["via"])
            print(f"{row['name']}\t{row['topic']}\t{row['kind']}\t{state}\t{row['module']}\t{via}")
        print(f"共 {len(hits)} 条")
    return 0


def manual(name, *, topic="Seed", source="#2633", note="入库自测样本。"):
    return dict(name=name, topic=topic, source=source, search_bound="", note=note)


def selftest(proj):
    fixtures = proj.root / "tools" / "selftest"
    positive = fixtures / "pass"
    names = ("ChanLab.Selftest.Locked", "ChanLab.Selftest.Refuted", "ChanLab.Selftest.Open")
    expected = (
        ("sorry", "Proved", {"BUILD_WFAIL"}),
        ("axiom", "Proved", {"ENV_AXIOM"}),
        ("native_decide", "Proved", {"TEXT_COMPILE_TIME_CODE"}),
        ("tool_import", "Proved", {"IMPORT_EDGE"}),
        ("missing_refutation", "Refuted", {"MISSING_PROOF"}),
        ("wrong_refutation", "Refuted", {"PROOF_TYPE"}),
        ("open_proved", "Proved", {"OPEN_PROOF"}),
        ("eval", "Proved", {"TEXT_EVAL"}),
        ("linter", "Proved", {"TEXT_LINTER"}),
        ("unsafe", "Proved", {"TEXT_COMPILE_TIME_CODE"}),
        ("partial", "Proved", {"ENV_PARTIAL"}),
        ("implemented_by", "Proved", {"TEXT_COMPILE_TIME_CODE"}),
        ("extern", "Proved", {"TEXT_COMPILE_TIME_CODE"}),
        ("module", "Proved", {"MODULE_FIRST"}),
        ("mathlib", "Proved", {"WHOLE_MATHLIB"}),
    )
    # 这些样本先被源码门拦下；关掉源码门的桩再核对环境门仍各自报红。
    env_only = {
        "native_decide": {"ENV_AXIOM_DEP"}, "unsafe": {"ENV_UNSAFE"},
        "implemented_by": {"ENV_IMPLEMENTED_BY"}, "extern": {"ENV_EXTERN"},
    }
    guarded = proj.digests()
    runs = []
    for label, success in merge_selftest():
        runs.append(success)
        print(f"LAB SELFTEST {label} {'通过' if success else '不符'}", flush=True)
    (proj.root / ".lake").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="selftest-", dir=proj.root / ".lake") as tmp:
        root = Path(tmp) / "lab"
        root.mkdir()
        (root.parent / "formal_math").symlink_to(proj.main, target_is_directory=True)
        for name in ("lakefile.toml", "lean-toolchain", "lake-manifest.json"):
            shutil.copyfile(proj.root / name, root / name)
        shutil.copytree(positive / "ChanLab", root / "ChanLab")
        shutil.copytree(positive / "ChanLabTools", root / "ChanLabTools")
        (root / "tools").mkdir()
        shutil.copyfile(proj.root / "tools" / "Audit.lean", root / "tools" / "Audit.lean")
        trial = Project(root, proj.git_root)
        trial.ledger.write_text("".join(packed(manual(n)) + "\n" for n in names), encoding="utf-8")

        def record(label, wanted, issues):
            actual = {x[0] for x in issues}
            success = wanted <= actual if wanted else not actual
            runs.append(success)
            print(
                f"LAB SELFTEST {label} {'必含' if wanted else '预期'}="
                f"{','.join(sorted(wanted)) or 'GREEN'} "
                f"实际={','.join(sorted(actual)) or 'GREEN'} {'通过' if success else '不符'}",
                flush=True,
            )
            if not success:
                print_issues(issues)

        count, issues = trial.admit(check=False)
        record("pass/write", set(), issues)
        if issues:
            return 1
        if count != len(names):
            raise ValueError(f"通过夹具应有 {len(names)} 条，实际 {count}")
        record("pass/check", set(), trial.admit(check=True)[1])
        green = trial.ledger.read_bytes()

        for label, lane, wanted in expected:
            sample = root / "ChanLab" / lane / "Seed" / "Bad.lean"
            shutil.copyfile(fixtures / f"{label}.lean.txt", sample)
            record(label, wanted, trial.admit(check=True)[1])
            if label in env_only:
                trial.source_gate = False
                record(label + "/env", env_only[label], trial.admit(check=True)[1])
                trial.source_gate = True
            sample.unlink()
        # 扩展层（#2748）：Fin 内部互相导入放行，Fin 之外的研究模块导入 Fin 报红。
        fin = root / "ChanLab" / "Proved" / "Fin"
        fin.mkdir()
        shutil.copyfile(fixtures / "fin_anchor.lean.txt", fin / "Anchor.lean")
        shutil.copyfile(fixtures / "fin_use.lean.txt", fin / "Use.lean")
        record("fin_internal", set(), trial.admit(check=True)[1])
        sample = root / "ChanLab" / "Proved" / "Seed" / "Bad.lean"
        shutil.copyfile(fixtures / "fin_use.lean.txt", sample)
        record("fin_import", {"IMPORT_EDGE"}, trial.admit(check=True)[1])
        sample.unlink()
        shutil.rmtree(fin)
        main_link = root.parent / "formal_math"
        main_link.unlink()
        main_link.mkdir()
        opposite = main_link / "Bad.lean"
        shutil.copyfile(fixtures / "main_import.lean.txt", opposite)
        for d in (".lake", "lake-manifest.json", "lakefile.toml", "lean-toolchain"):
            (main_link / d).symlink_to(proj.main / d)
        record("main_import", {"IMPORT_EDGE"}, trial.admit(check=True)[1])
        for d in (".lake", "lake-manifest.json", "lakefile.toml", "lean-toolchain"):
            (main_link / d).unlink()
        opposite.unlink()
        main_link.rmdir()
        main_link.symlink_to(proj.main, target_is_directory=True)

        for label, wanted in (
            ("ledger_missing", "LEDGER_MISSING"), ("ledger_extra", "LEDGER_EXTRA"),
            ("ledger_computed", "LEDGER_COMPUTED"), ("ledger_order", "LEDGER_CANONICAL"),
        ):
            rows = [json.loads(line) for line in green.splitlines()]
            if label == "ledger_missing":
                rows.pop()
            elif label == "ledger_extra":
                extra = dict(rows[-1], name="ChanLab.Selftest.Missing")
                rows.append(extra)
            elif label == "ledger_computed":
                rows[0]["pure"] = not rows[0]["pure"]
            else:
                rows.reverse()
            trial.ledger.write_text(
                "".join(packed(r) + "\n" for r in rows), encoding="utf-8",
            )
            before = trial.ledger.read_bytes()
            record(label, {wanted}, trial.admit(check=True)[1])
            if before != trial.ledger.read_bytes():
                record(label + "/readonly", set(), [("TEST_WRITE", label, "--check 修改了台账")])

        # 主线前进而条目未变：台账留着较早的祖先提交，--check 仍须为绿，且不改写它。
        current = trial.base_commit()
        parent = trial.run(
            "git", "-C", str(trial.git_root), "rev-parse", "--verify", "--quiet", current + "^",
        ).stdout.strip()
        for label, base, wanted in (
            ("base/advance", parent, set()),
            ("base/forged", "0" * 40, {"LEDGER_COMPUTED"}),
        ):
            if not re.fullmatch(r"[0-9a-f]{40}", base):
                record(label, wanted, [("TEST_HISTORY", current, "取不到父提交，检出须带完整提交历史")])
                continue
            rows = [dict(json.loads(line), base_commit=base) for line in green.splitlines()]
            trial.ledger.write_text("".join(packed(r) + "\n" for r in rows), encoding="utf-8")
            before = trial.ledger.read_bytes()
            record(label, wanted, trial.admit(check=True)[1])
            if before != trial.ledger.read_bytes():
                record(label + "/readonly", set(), [("TEST_WRITE", label, "--check 修改了台账")])
        # 写入模式同样保留仍然有效的旧基线。
        rows = [dict(json.loads(line), base_commit=parent) for line in green.splitlines()]
        trial.ledger.write_text("".join(packed(r) + "\n" for r in rows), encoding="utf-8")
        _, problems = trial.admit(check=False)
        kept = {json.loads(line)["base_commit"] for line in trial.ledger.read_text().splitlines()}
        record(
            "base/keep", set(), problems + (
                [] if kept == {parent} else [("TEST_BASE", "ledger.jsonl", f"写入后基线不符：{sorted(kept)}")]
            ),
        )

        trial.ledger.write_bytes(green)
        stmt = next(row for row in map(json.loads, green.splitlines()) if row["refs_locked"])
        filters = argparse.Namespace(
            decl=stmt["refs_locked"][0], topic="Seed", kind="proved", stale=False,
        )
        rows, _ = trial.read_ledger(complete=True)
        record(
            "status/decl", set(),
            [] if [r["name"] for r in query(rows.values(), filters)] == [stmt["name"]]
            else [("TEST_STATUS", stmt["name"], "声明过滤未命中")],
        )
        bad = root / "ChanLab" / "Refuted" / "Seed" / "Refuted.lean"
        original = bad.read_bytes()
        bad.write_bytes(original + b"\n#check ChanLab.Selftest.Missing\n")
        outdated, problems = trial.stale()
        record(
            "stale/mark", set(), problems + (
                [] if outdated == [("ChanLab.Selftest.Refuted", "ChanLab.Refuted.Seed.Refuted")]
                else [("TEST_STALE", "Refuted", f"过期结果不符：{outdated}")]
            ),
        )
        bad.write_bytes(original)
        outdated, problems = trial.stale()
        record(
            "stale/clear", set(), problems + (
                [] if not outdated and trial.ledger.read_bytes() == green
                else [("TEST_STALE", "Refuted", "恢复后未清除过期标记")]
            ),
        )
        open_row = rows["ChanLab.Selftest.Open"]
        old = root / "ChanLab" / "Open" / "Seed" / "Open.lean"
        new = root / "ChanLab" / "Proved" / "Seed" / "Open.lean"
        new.write_bytes(old.read_bytes() + (
            "\nnamespace ChanLab.Selftest\npublic section\n"
            "theorem Open_proved : Open := by intro n; rfl\nend\nend ChanLab.Selftest\n"
        ).encode())
        old.unlink()
        _, problems = trial.admit(check=False)
        after, format_issues = trial.read_ledger(complete=True)
        promoted = after.get(open_row["name"], {})
        same_statement = (
            promoted.get("kind") == "proved"
            and promoted.get("statement_hash") == open_row["statement_hash"]
            and promoted.get("module") == "ChanLab.Proved.Seed.Open"
        )
        record(
            "promote/hash", set(), problems + format_issues + (
                [] if same_statement else [("TEST_PROMOTE", open_row["name"], "升格改变了陈述摘要")]
            ),
        )
        shutil.copyfile(fixtures / "match_pure.lean.txt", root / "ChanLab" / "Proved" / "Seed" / "MatchPure.lean")
        shutil.copyfile(fixtures / "local_impure.lean.txt", root / "ChanLab" / "Proved" / "Seed" / "LocalImpure.lean")
        with trial.ledger.open("a", encoding="utf-8") as sink:
            sink.write(packed(manual("ChanLab.Selftest.MatchPure")) + "\n")
            sink.write(packed(manual("ChanLab.Selftest.LocalImpure")) + "\n")
        _, problems = trial.admit(check=False)
        after_refs, format_issues = trial.read_ledger(complete=True)
        match_row = after_refs.get("ChanLab.Selftest.MatchPure", {})
        match_ok = (
            match_row.get("pure") is True
            and match_row.get("refs_local") == []
            and match_row.get("refs_unlocked") == []
            and "Chan.Defs.Alt.Seg" in match_row.get("refs_locked", [])
        )
        record(
            "refs/match_pure", set(), problems + format_issues + (
                [] if match_ok else [("TEST_REFS", "MatchPure", f"match 匹配器分类不符：{match_row}")]
            ),
        )
        local_row = after_refs.get("ChanLab.Selftest.LocalImpure", {})
        local_ok = (
            local_row.get("pure") is False
            and local_row.get("refs_local") == ["ChanLab.Selftest.localIdentity"]
        )
        record(
            "refs/local_impure", set(), problems + format_issues + (
                [] if local_ok else [("TEST_REFS", "LocalImpure", f"局部定义分类不符：{local_row}")]
            ),
        )
        shutil.copyfile(
            fixtures / "impact_indirect.lean.txt",
            root / "ChanLab" / "Proved" / "Seed" / "ImpactIndirect.lean",
        )
        with trial.ledger.open("a", encoding="utf-8") as sink:
            sink.write(packed(manual("ChanLab.Selftest.ImpactIndirect")) + "\n")
            sink.write(packed(manual("ChanLab.Selftest.ImpactProofOnly")) + "\n")
        _, problems = trial.admit(check=False)
        hits, impact_issues = trial.impact("Chan.Defs.Center.seedBounds")
        indirect_ok = (
            not problems and not impact_issues and hits is not None
            and [(h["name"], h["via"]) for h in hits]
            == [("ChanLab.Selftest.ImpactIndirect", ["ChanLab.Selftest.localCanSeed"])]
        )
        record(
            "impact/indirect", set(), problems + impact_issues + (
                [] if indirect_ok else [("TEST_IMPACT", "seedBounds", f"陈述影响结果不符：{hits}")]
            ),
        )
        proof_hits, proof_issues = trial.impact("Chan.Defs.Center.seedBounds", proofs=True)
        proof_ok = (
            not proof_issues and proof_hits is not None
            and [(h["name"], h["via"]) for h in proof_hits]
            == [
                ("ChanLab.Selftest.ImpactIndirect", ["ChanLab.Selftest.localCanSeed"]),
                ("ChanLab.Selftest.ImpactProofOnly", ["ChanLab.Selftest.localCanSeed"]),
            ]
        )
        record(
            "impact/proofs", set(), proof_issues + (
                [] if proof_ok else [("TEST_IMPACT", "seedBounds/proofs", f"含证明影响结果不符：{proof_hits}")]
            ),
        )
        topic_hits, topic_issues = trial.impact("Chan.Defs.Center.seedBounds", topic="Other")
        record(
            "impact/topic", set(), topic_issues + (
                [] if not topic_hits else [("TEST_IMPACT", "seedBounds/topic", f"主题过滤不符：{topic_hits}")]
            ),
        )
        _, unknown_issues = trial.impact("Chan.Defs.NoSuchConstant")
        record("impact/unknown", {"IMPACT_UNKNOWN"}, unknown_issues)
        for label, wanted in (
            ("initialize", {"TEXT_INITIALIZE"}), ("init_attr", {"TEXT_COMPILE_TIME_CODE"}),
            ("init_attr/env", {"ENV_INIT"}),
        ):
            sample = root / "ChanLab" / "Proved" / "Seed" / "Bad.lean"
            shutil.copyfile(fixtures / f"{label.split('/')[0]}.lean.txt", sample)
            before = trial.ledger.read_bytes()
            trial.source_gate = not label.endswith("/env")
            issues = trial.admit(check=True)[1]
            trial.source_gate = True
            sample.unlink()
            extra = []
            if trial.ledger.read_bytes() != before:
                extra.append(("TEST_WRITE", label, "初始化代码改写了台账"))
            if any(obj == "ChanLab.Selftest.Fake" for _, obj, _ in issues):
                extra.append(("TEST_FORGE", label, "初始化标准输出混入了伪造记录"))
            if extra:
                record(label, set(), extra)
            else:
                record(label, wanted, issues)

        # 构建期执行代码的三种写法：PR #2665 验收复现的 @[init] 与 meta import、
        # 导入方编译期执行的自定义 elab、只经宏展开生成的初始化声明。
        # 开着源码门时构建前就拦下，台账和 tools/ 逐字节不变；
        # 关掉源码门的桩里，改写审计程序的由 TOOLS_TAMPERED 拦下，其余由环境门拦下。
        audit_copy = root / "tools" / "Audit.lean"
        for label, parts, gated, stubbed in (
            ("compile_time/init_meta_import",
             (("compile_time_h3a", "H3a"), ("compile_time_h3b", "H3b")),
             {"TEXT_COMPILE_TIME_CODE", "META_IMPORT"}, {"TOOLS_TAMPERED"}),
            ("compile_time/elab",
             (("compile_time_elab_def", "ElabDef"), ("compile_time_elab_use", "ElabUse")),
             {"TEXT_COMPILE_TIME_CODE", "META_IMPORT"}, {"TOOLS_TAMPERED"}),
            ("compile_time/macro", (("compile_time_macro", "MacroInit"),),
             {"TEXT_COMPILE_TIME_CODE"}, {"ENV_INIT", "ENV_META"}),
        ):
            for gate, wanted in ((True, gated), (False, stubbed)):
                placed = []
                for fixture, module in parts:
                    placed.append(root / "ChanLab" / "Proved" / "Seed" / f"{module}.lean")
                    shutil.copyfile(fixtures / f"{fixture}.lean.txt", placed[-1])
                before, tools_before = trial.ledger.read_bytes(), trial.digests()
                trial.source_gate = gate
                issues = trial.admit(check=True)[1]
                trial.source_gate = True
                for path in placed:
                    path.unlink()
                extra = []
                if trial.ledger.read_bytes() != before:
                    extra.append(("TEST_WRITE", label, "构建期代码改写了台账"))
                if gate and trial.digests() != tools_before:
                    extra.append(("TEST_TAMPER", label, "源码门放行了改写受信输入的构建期代码"))
                shutil.copyfile(proj.root / "tools" / "Audit.lean", audit_copy)
                name = label if gate else label + "/stub"
                if extra:
                    record(name, set(), extra)
                else:
                    record(name, wanted, issues)
    record(
        "trusted/unchanged", set(),
        [] if proj.digests() == guarded else [("TEST_TAMPER", "formal_lab", "自测改动了研究库的受信输入")],
    )
    print(f"LAB SELFTEST {'GREEN' if all(runs) else 'RED'} {sum(runs)}/{len(runs)}")
    return 0 if all(runs) else 1


def main():
    parser = argparse.ArgumentParser(description="Lean 研究库的入库、查询与过期检查")
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("admit", help="重算并写回台账").add_argument(
        "--check", action="store_true", help="只检查，不写台账",
    )
    p = commands.add_parser("status", help="查询台账")
    p.add_argument("--decl", help="按陈述引用的声明全名筛选")
    p.add_argument("--topic", help="按主题筛选")
    p.add_argument("--kind", choices=KINDS, help="按形态筛选")
    p.add_argument("--stale", action="store_true", help="只显示过期条目")
    p.add_argument("--json", action="store_true", help="以 JSON 数组输出")
    p = commands.add_parser("impact", help="按传递依赖查询受主线常量影响的台账条目")
    p.add_argument("target", help="目标常量全名")
    p.add_argument("--json", action="store_true", help="以 JSON 数组输出")
    p.add_argument("--proofs", action="store_true", help="将证明体也纳入依赖闭包")
    p.add_argument("--topic", help="按主题筛选")
    commands.add_parser("stale", help="逐模块重建，更新过期标记")
    commands.add_parser("brief", help="打印可粘贴到任务书的用法")
    commands.add_parser("selftest", help="运行入库和查询夹具")
    p = commands.add_parser("merge-ledger", help="按 name 三方合并台账，可作 git 合并驱动")
    for arg, text in (("base", "共同祖先（%%O）"), ("ours", "本侧（%%A）"), ("theirs", "对侧（%%B）")):
        p.add_argument(arg, help=text)
    p.add_argument("--out", help="结果写到此文件，默认写回 ours")
    args = parser.parse_args()
    proj = Project(LAB)
    try:
        if args.command == "brief":
            print(BRIEF)
        elif args.command == "status":
            return status(proj, args)
        elif args.command == "impact":
            return impact(proj, args)
        elif args.command == "stale":
            outdated, issues = proj.stale()
            if issues:
                return print_issues(issues)
            for name, module in outdated:
                print(f"LAB STALE {name} {module}")
            print(f"LAB STALE 共 {len(outdated)} 条")
        elif args.command == "selftest":
            return selftest(proj)
        elif args.command == "merge-ledger":
            return merge_ledger_files(args.base, args.ours, args.theirs, args.out or args.ours)
        else:
            count, issues = proj.admit(args.check)
            if issues:
                return print_issues(issues)
            print(f"LAB GREEN OK {count}")
    except (OSError, ValueError) as error:
        return print_issues([("INPUT", args.command, str(error))])
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
