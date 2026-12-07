#!/usr/bin/env python3
"""#2315（FM-06）辅助：只从 git 原始对象取料与校验 comparator 配置，绝不检出或读 PR 工作树。

必须以 `python3 -I` 运行。规则与 run.py 的取料步一致：
  - 只用 `ls-tree -r -z` 与 `cat-file --batch` 取 100644 blob 原始字节，不受 .gitattributes 影响；
  - 写文件用 O_CREAT|O_EXCL|O_NOFOLLOW、固定模式 0644，目录 0755；
  - JSON 严格解析：合法 UTF-8、拒重复键、拒 NaN/Infinity、拒孤立代理项。

子命令：
  configs   --repo R --base C --out DIR
            仅写出基线的 lakefile.toml / lake-manifest.json / lean-toolchain，并校验 require 与 manifest 钉选一致。
  audited   --repo R --base C --head H --out DIR [--config-rev C]
            写出所选三配置 + 被审提交全部内容 .lean 文件，并建空 .lake/packages 挂载点。
  challenge --repo R --base C --head H --out DIR [--config-rev C]
            写出所选三配置 + 被审提交的声明/挑战文件（仅 Chan/Defs、Chan/Hypotheses、
            Chan/Audit/Literal、ChanChallenge；物理上不含任何证明目录），并建空 .lake/packages。
  blob      --repo R --rev C --path P --out FILE
            从指定提交取出单个 100644 blob，并输出其对象 ID。
  validate-comparator-config --file PATH [--allow-def-names] [--allow-sample-modules]
            按门 5 规则校验 comparator.json，并按固定键值对输出字段。
  comparator-input --repo R --rev C --out FILE
            取正式配置并输出 FORMAL；无正式挑战时输出 SAMPLE_ONLY。
  verify-packages --file MANIFEST --packages DIR
            核验 Lake 联网预取暂存目录里的清单包和 Git 工作树。
  package-binds --file MANIFEST --packages DIR --out DIR --mount PATH
            生成每包合成 Git 元数据和 NUL 分隔的只读挂载参数。
"""
import sys

if not sys.flags.isolated:
    import posix
    try:
        posix.write(2, b"FM_CI FAULT materialize.py MUST run with python3 -I\n")
    except BaseException:  # noqa: BLE001
        pass
    posix._exit(2)

import hashlib  # noqa: E402
import json  # noqa: E402
import math  # noqa: E402
import os  # noqa: E402
import re  # noqa: E402
import stat  # noqa: E402
import subprocess  # noqa: E402
import tomllib  # noqa: E402
import unicodedata  # noqa: E402
from urllib.parse import urlsplit  # noqa: E402

CONFIGS = (b"lakefile.toml", b"lake-manifest.json", b"lean-toolchain")
CONTENT_ROOTS = (b"Chan", b"ChanTest", b"ChanChallenge", b"ChanDyn", b"ChanExplore")
CONTENT_TOP = (b"Chan.lean", b"ChanExplore.lean")
COMPARATOR_PATH = b"formal_math/verification/comparator.json"
CHALLENGE_ANCHOR = b"formal_math/ChanChallenge/BuildAnchor.lean"
ANCHOR_SOURCE = "module\n-- 业务模块落地前保留 ChanChallenge/，供 Lake 扫描默认目标。\n".encode()
CHALLENGE_ALLOWED_PREFIXES = (
    b"Chan/Defs/",
    b"Chan/Hypotheses/",
    b"Chan/Audit/Literal/",
    b"ChanChallenge/",
)
CHALLENGE_MODULE_PREFIXES = (
    "ChanChallenge",
    "Chan.Defs",
    "Chan.Hypotheses",
    "Chan.Audit.Literal",
)


def module_to_rel(mod):
    return mod.replace(".", "/").encode("ascii") + b".lean"


def is_challenge_rel(rel):
    return any(rel.startswith(pfx) for pfx in CHALLENGE_ALLOWED_PREFIXES)
STANDARD_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
ALLOWED_COMPARATOR_KEYS = {
    "challenge_module",
    "solution_module",
    "theorem_names",
    "definition_names",
    "permitted_axioms",
}
PRIMITIVE_TARGETS = (
    "Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.gcd", "Nat.div", "Nat.mod",
    "Nat.beq", "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft", "Nat.shiftRight",
    "String.ofList", "Char.ofNat", "List", "eagerReduce", "Nat", "String", "String.mk",
    "Char", "optParam", "autoParam", "semiOutParam", "outParam",
)
QUOT_TARGETS = ("Quot", "Quot.mk", "Quot.lift", "Quot.ind")
MODULE_SEG = re.compile(rb"[A-Za-z][A-Za-z0-9_]*")
MOD_NAME = re.compile(r"[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)*")
DECL_NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")
PACKAGE_NAME = re.compile(r"[A-Za-z0-9_][A-Za-z0-9_-]*")
OID = re.compile(rb"[0-9a-f]{40}|[0-9a-f]{64}")
TREE_ENTRY = re.compile(rb"([0-7]{6}) (blob|tree|commit) ([0-9a-f]{40}|[0-9a-f]{64})\t(.+)", re.S)
MAX_BLOB = 16 * 1024**2
MAX_FETCH = 128 * 1024**2
GIT_MEMORY = (b"-c", b"core.packedGitLimit=256m", b"-c", b"pack.windowMemory=128m",
              b"-c", b"core.deltaBaseCacheLimit=64m")
GIT_ENV = {
    "PATH": os.environ.get("PATH", os.defpath),
    "LC_ALL": "C",
    "GIT_NO_REPLACE_OBJECTS": "1",
    "GIT_CONFIG_NOSYSTEM": "1",
    "GIT_CONFIG_GLOBAL": os.devnull,
    "GIT_GRAFT_FILE": os.devnull,
    "GIT_TERMINAL_PROMPT": "0",
    "GIT_OPTIONAL_LOCKS": "0",
    "GIT_NO_LAZY_FETCH": "1",
    "GIT_ALLOW_PROTOCOL": "",
}


class Fail(Exception):
    def __init__(self, code, msg):
        super().__init__(msg)
        self.code = code
        self.msg = msg


def git(repo, *args, data=None, ok=(0,)):
    argv = [b"git", *GIT_MEMORY, b"-C", os.fsencode(repo), b"-c", b"protocol.allow=never",
            b"-c", b"core.hooksPath=/dev/null", b"-c", b"core.fsmonitor=false", b"-c", b"core.ignoreStat=false",
            b"-c", b"advice.graftFileDeprecated=false", *args]
    p = subprocess.run(argv, env=GIT_ENV, input=data, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                       timeout=600)
    if p.returncode not in ok:
        raise Fail(2, f"git {args[0].decode()} 退出 {p.returncode}")
    return p.returncode, p.stdout


def resolve_commit(repo, rev):
    if re.search(rb"[\^~:\x00-\x20\x7f]|@\{|\.\.", rev):
        raise Fail(2, "需要直接指向提交的引用或对象名")
    rc, out = git(repo, b"rev-parse", b"--verify", b"--quiet", b"--end-of-options", rev, ok=(0, 1))
    oid = out.strip()
    if rc or not OID.fullmatch(oid):
        raise Fail(2, "解析不出提交")
    meta = git(repo, b"cat-file", b"--batch-check", data=oid + b"\n")[1].strip().split(b" ")
    if len(meta) != 3 or meta[:2] != [oid, b"commit"] or not meta[2].isdigit() or int(meta[2]) > 1024**2:
        raise Fail(2, "提交对象类型不符或超过 R21 的 1 MiB 上限")
    return oid


def ls_tree(repo, rev, path):
    rc, out = git(repo, b"ls-tree", b"-r", b"-z", b"--end-of-options", rev + b":" + path, ok=(0, 128))
    if rc != 0:
        raise Fail(2, f"提交 {rev.decode()} 缺少目录 {path.decode('utf-8', 'replace')}")
    entries = []
    for rec in out.split(b"\0")[:-1]:
        m = TREE_ENTRY.fullmatch(rec)
        if not m:
            raise Fail(2, "ls-tree 输出无法解读")
        mode, kind, oid, rel = m.groups()
        entries.append((rel, mode, kind, oid))
    return entries


def read_blobs(repo, oids):
    oids = list(oids)
    uniq = sorted(set(oids))
    if not uniq:
        return {}
    wanted = b"".join(o + b"\n" for o in uniq)
    meta = git(repo, b"cat-file", b"--batch-check", data=wanted)[1].splitlines()
    if len(meta) != len(uniq):
        raise Fail(2, "cat-file --batch-check 输出条数不符")
    sizes = {}
    for oid, line in zip(uniq, meta):
        fields = line.split(b" ")
        if len(fields) != 3 or fields[:2] != [oid, b"blob"] or not fields[2].isdigit():
            raise Fail(2, "取料对象不是 blob")
        sizes[oid] = int(fields[2])
    if max(sizes.values()) > MAX_BLOB or sum(sizes[oid] for oid in oids) > MAX_FETCH:
        raise Fail(2, "取料超过 R21 的单文件 16 MiB 或总计 128 MiB 上限")
    out = git(repo, b"cat-file", b"--batch", data=wanted)[1]
    result, pos = {}, 0
    for oid in uniq:
        end = out.find(b"\n", pos)
        head = out[pos:end].split(b" ") if end >= 0 else []
        if len(head) != 3 or head[0] != oid or head[1] != b"blob" or head[2] != str(sizes[oid]).encode():
            raise Fail(2, f"对象不是 blob 或输出无法解读: {oid.decode()}")
        size = int(head[2])
        result[oid], pos = out[end + 1:end + 1 + size], end + 2 + size
        if out[pos - 1:pos] != b"\n":
            raise Fail(2, "cat-file 输出长度不符")
    if pos != len(out):
        raise Fail(2, "cat-file 输出有多余字节")
    return result


def strict_json(data, label, fault_code=1):
    def unique_object(pairs):
        obj = {}
        for k, v in pairs:
            if k in obj:
                raise ValueError(f"重复键 {k}")
            obj[k] = v
        return obj

    def reject_constant(name):
        raise ValueError(f"非有限数 {name}")

    def finite_float(token):
        value = float(token)
        if not math.isfinite(value):
            raise ValueError("浮点数溢出")
        return value

    def no_surrogates(v):
        if isinstance(v, str):
            return not any(0xD800 <= ord(c) <= 0xDFFF for c in v)
        if isinstance(v, list):
            return all(no_surrogates(x) for x in v)
        if isinstance(v, dict):
            return all(no_surrogates(k) and no_surrogates(x) for k, x in v.items())
        return True

    try:
        val = json.loads(data.decode("utf-8"), object_pairs_hook=unique_object, parse_constant=reject_constant,
                         parse_float=finite_float)
        if not no_surrogates(val):
            raise ValueError("JSON 含孤立代理项")
    except (UnicodeDecodeError, ValueError, RecursionError) as e:
        raise Fail(fault_code, f"{label}: 严格 JSON 解析失败: {e}")
    return val


def ensure_empty_dir(path):
    if os.path.islink(path):
        raise Fail(2, f"输出目录不能是符号链接: {path}")
    if os.path.exists(path):
        if not os.path.isdir(path) or os.listdir(path):
            raise Fail(2, f"输出目录必须不存在或为空目录: {path}")
    else:
        os.mkdir(path, 0o755)
        os.chmod(path, 0o755)


def write_files(root, files):
    made = set()
    for rel, data in files:
        parts = rel.split("/")
        for i in range(1, len(parts)):
            d = os.path.join(root, *parts[:i])
            if d not in made:
                if os.path.islink(d):
                    raise Fail(2, f"遇到符号链接目录: {d}")
                if not os.path.isdir(d):
                    os.mkdir(d, 0o755)
                    os.chmod(d, 0o755)
                made.add(d)
        dst = os.path.join(root, *parts)
        fd = os.open(dst, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o644)
        try:
            os.fchmod(fd, 0o644)
            view = memoryview(data)
            while view:
                view = view[os.write(fd, view):]
        finally:
            os.close(fd)


def fetch_configs(repo, config_oid):
    config_tree = ls_tree(repo, config_oid, b"formal_math")
    configs = []
    for name in CONFIGS:
        hits = [e for e in config_tree if e[0] == name]
        if len(hits) != 1 or hits[0][1] != b"100644" or hits[0][2] != b"blob":
            raise Fail(2, f"所选配置提交缺少普通文件 formal_math/{name.decode()}")
        configs.append((name.decode("ascii"), hits[0][3]))
    return configs


def manifest_entries(manifest_bytes):
    manifest = strict_json(manifest_bytes, "formal_math/lake-manifest.json", fault_code=2)
    if not isinstance(manifest, dict):
        raise Fail(2, "formal_math/lake-manifest.json 顶层须为对象")
    for key, want in (("packagesDir", ".lake/packages"), ("lakeDir", ".lake")):
        if manifest.get(key, want) != want:
            raise Fail(2, f"formal_math/lake-manifest.json:{key} 须为 {want}")
    pkgs = manifest.get("packages")
    if not isinstance(pkgs, list):
        raise Fail(2, "formal_math/lake-manifest.json 缺少 packages 列表")
    entries = {}
    for p in pkgs:
        name = p.get("name") if isinstance(p, dict) else None
        if not isinstance(name, str) or not PACKAGE_NAME.fullmatch(name) or name in entries:
            raise Fail(2, "清单包名不合文法或重复")
        rev, cfg, url = p.get("rev"), p.get("configFile"), p.get("url")
        if p.get("type") != "git" or not isinstance(rev, str) or not rev.isascii() or not OID.fullmatch(rev.lower().encode()):
            raise Fail(2, f"依赖包 {name} 不是钉选到 Git 提交的包")
        if not isinstance(cfg, str) or not cfg.endswith((".toml", ".lean")):
            raise Fail(2, f"依赖包 {name} 缺 Lake 配置入口")
        if not isinstance(url, str) or not url or any(unicodedata.category(c) == "Cc" for c in url):
            raise Fail(2, f"依赖包 {name} 的 URL 缺失或含控制字符")
        if "://" in url and urlsplit(url).username is not None:
            raise Fail(2, f"依赖包 {name} 的清单 URL 不得含凭据")
        entries[name] = (rev.lower().encode(), url)
    return entries


def verify_config_pins(lakefile_bytes, manifest_bytes):
    entries = manifest_entries(manifest_bytes)
    try:
        requires = tomllib.loads(lakefile_bytes.decode("utf-8")).get("require", [])
    except (UnicodeDecodeError, tomllib.TOMLDecodeError) as e:
        raise Fail(2, "所选 lakefile.toml 无法解析") from e
    if not isinstance(requires, list) or any(
        not isinstance(d, dict) or not isinstance(d.get("name"), str) or d["name"] not in entries for d in requires
    ):
        raise Fail(2, "所选 lakefile.toml 的直接依赖缺清单版本或格式不合")
    return entries


def fs_limit(parent, name, default):
    try:
        value = os.pathconf(parent, name)
    except (OSError, ValueError):
        return default
    return value if value > 0 else default


def select_content(repo, head_oid, out_dir, challenge_only=False):
    head_tree = ls_tree(repo, head_oid, b"formal_math")
    parent = os.path.dirname(out_dir)
    name_max, path_max = fs_limit(parent, "PC_NAME_MAX", 255), fs_limit(parent, "PC_PATH_MAX", 4096)
    content = []
    for rel, mode, kind, oid in head_tree:
        parts = rel.split(b"/")
        is_content = (parts[0] in CONTENT_ROOTS and len(parts) > 1) or (rel.endswith(b".lean") and len(parts) == 1)
        if not is_content:
            continue
        stems = parts[:-1] + [parts[-1][:-5] if parts[-1].endswith(b".lean") else b""]
        if mode != b"100644" or kind != b"blob" or not all(MODULE_SEG.fullmatch(s) for s in stems) or \
                (len(parts) == 1 and rel not in CONTENT_TOP):
            raise Fail(1, f"内容文件路径或模式不合规范: formal_math/{rel.decode('utf-8', 'replace')}")
        if len(b"formal_math/" + rel) > 1024 or any(len(p) > 255 for p in parts):
            raise Fail(1, f"内容文件路径超过 R21 的字节上限: formal_math/{rel.decode('ascii')}")
        if challenge_only and not is_challenge_rel(rel):
            continue
        stem_path = rel[:-5]
        targets = (rel, b".lake/build/lib/lean/" + stem_path + b".olean.private.hash",
                   b".lake/build/ir/" + stem_path + b".setup.json")
        for target in targets:
            if (len(target) > 1024 or any(len(p) > min(255, name_max) for p in target.split(b"/"))
                    or len(os.fsencode(out_dir) + b"/" + target) >= path_max):
                raise Fail(1, f"物化路径或产物路径过长: formal_math/{rel.decode('ascii')}")
        content.append((rel.decode("ascii"), oid))
    if not content:
        raise Fail(2, "被审提交没有符合范围的内容 .lean 文件")
    return content


def cmd_configs(opts):
    repo = os.fsencode(os.path.abspath(opts["--repo"]))
    base_oid = resolve_commit(repo, os.fsencode(opts["--base"]))
    out_dir = opts["--out"]
    configs = fetch_configs(repo, base_oid)
    data = read_blobs(repo, [oid for _, oid in configs])
    by_name = {name: data[oid] for name, oid in configs}
    pkg_names = verify_config_pins(by_name["lakefile.toml"], by_name["lake-manifest.json"])
    ensure_empty_dir(out_dir)
    write_files(out_dir, [(name, by_name[name]) for name, _ in configs])
    for name in pkg_names:
        print(f"PACKAGE {name}")


def cmd_workspace(opts, challenge_only):
    repo = os.fsencode(os.path.abspath(opts["--repo"]))
    base_oid = resolve_commit(repo, os.fsencode(opts["--base"]))
    head_oid = resolve_commit(repo, os.fsencode(opts["--head"]))
    out_dir = opts["--out"]
    config_oid = resolve_commit(repo, os.fsencode(opts["--config-rev"])) if "--config-rev" in opts else base_oid
    configs = fetch_configs(repo, config_oid)
    content = select_content(repo, head_oid, os.path.abspath(out_dir), challenge_only=challenge_only)
    data = read_blobs(repo, [oid for _, oid in configs + content])
    by_name = {name: data[oid] for name, oid in configs}
    pkg_names = verify_config_pins(by_name["lakefile.toml"], by_name["lake-manifest.json"])
    for rel, oid in content:
        try:
            data[oid].decode("utf-8")
        except UnicodeDecodeError:
            raise Fail(1, f"内容文件不是合法 UTF-8: formal_math/{rel}")
    ensure_empty_dir(out_dir)
    write_files(out_dir, [(rel, data[oid]) for rel, oid in configs + content])
    lake_dir = os.path.join(out_dir, ".lake")
    os.mkdir(lake_dir, 0o755)
    os.chmod(lake_dir, 0o755)
    pkg_dir = os.path.join(lake_dir, "packages")
    os.mkdir(pkg_dir, 0o755)
    os.chmod(pkg_dir, 0o755)
    for name in pkg_names:
        print(f"PACKAGE {name}")


def materialize_blob(opts):
    repo = os.fsencode(os.path.abspath(opts["--repo"]))
    rev_oid = resolve_commit(repo, os.fsencode(opts["--rev"]))
    rel_path = os.fsencode(opts["--path"])
    out_file = opts["--out"]
    rc, out = git(repo, b"ls-tree", b"-z", b"--full-tree", b"--end-of-options", rev_oid, b"--", rel_path, ok=(0, 1))
    recs = [r for r in out.split(b"\0") if r]
    if rc != 0 or len(recs) != 1:
        raise Fail(2, f"提交 {rev_oid.decode()} 缺少文件 {opts['--path']}")
    m = TREE_ENTRY.fullmatch(recs[0])
    if not m:
        raise Fail(2, "ls-tree 条目无法解读")
    mode, kind, oid, found_path = m.groups()
    if found_path != rel_path or mode != b"100644" or kind != b"blob":
        raise Fail(2, f"路径 {opts['--path']} 不是 100644 blob（mode={mode.decode()} kind={kind.decode()}）")
    raw = read_blobs(repo, [oid])[oid]
    parent = os.path.dirname(os.path.abspath(out_file))
    if parent and not os.path.isdir(parent):
        os.makedirs(parent, mode=0o755, exist_ok=True)
    fd = os.open(out_file, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o644)
    try:
        os.fchmod(fd, 0o644)
        view = memoryview(raw)
        while view:
            view = view[os.write(fd, view):]
    finally:
        os.close(fd)
    return oid


def cmd_blob(opts):
    print(materialize_blob(opts).decode("ascii"))


def cmd_comparator_input(opts):
    repo = os.fsencode(os.path.abspath(opts["--repo"]))
    rev = resolve_commit(repo, os.fsencode(opts["--rev"]))
    entries = {b"formal_math/" + rel: (mode, kind, oid)
               for rel, mode, kind, oid in ls_tree(repo, rev, b"formal_math")}
    if b"formal_math/comparator.json" in entries:
        raise Fail(1, "R21 不允许 formal_math/comparator.json；正式配置须在 verification 下")
    if COMPARATOR_PATH in entries:
        materialize_blob({**opts, "--path": COMPARATOR_PATH.decode()})
        print("FORMAL")
        return
    challenge = {p: v for p, v in entries.items() if p.startswith(b"formal_math/ChanChallenge/")}
    if list(challenge) == [CHALLENGE_ANCHOR]:
        mode, kind, oid = challenge[CHALLENGE_ANCHOR]
        if (mode, kind) == (b"100644", b"blob") and read_blobs(repo, [oid])[oid] == ANCHOR_SOURCE:
            challenge.clear()
    if challenge:
        raise Fail(1, "ChanChallenge 含正式内容，但缺少 formal_math/verification/comparator.json")
    print("SAMPLE_ONLY")


def package_locations(root, name):
    path = os.path.join(root, name)
    gitdir = os.path.join(path, ".git")
    objects, index = (os.path.join(gitdir, rel) for rel in ("objects", "index"))
    for entry, good_type in ((root, stat.S_ISDIR), (path, stat.S_ISDIR), (gitdir, stat.S_ISDIR),
                             (objects, stat.S_ISDIR), (index, stat.S_ISREG)):
        if not good_type(os.lstat(entry).st_mode):
            raise Fail(2, f"依赖包 {name} 必须有真实目录、.git/objects 与普通 index")
    if any(os.path.lexists(os.path.join(gitdir, rel))
           for rel in ("commondir", "objects/info/alternates", "objects/info/http-alternates")):
        raise Fail(2, f"依赖包 {name} 不得借用外部 Git 元数据或对象库")
    return path, gitdir, objects, index


def verify_package_config(path, gitdir, name):
    config = os.path.join(gitdir, "config")
    if not stat.S_ISREG(os.lstat(config).st_mode):
        raise Fail(2, f"依赖包 {name} 的 Git config 不是普通文件")
    _, rows = git(path, b"config", b"--file", os.fsencode(config), b"--no-includes", b"--null", b"--list")
    for row in rows.split(b"\0"):
        key, _, val = row.partition(b"\n")
        key = key.lower()
        if (key.startswith((b"credential.", b"include.", b"includeif."))
                or (key.startswith(b"http.") and key.rpartition(b".")[2] in
                    {b"extraheader", b"cookiefile", b"savecookies", b"proxy"})):
            raise Fail(2, f"依赖包 {name} 的 Git config 含凭据设置或外部配置")
        if key.startswith(b"remote.") and key.rpartition(b".")[2] in {b"url", b"pushurl"}:
            if b"://" in val and b"@" in val.split(b"://", 1)[1].split(b"/", 1)[0]:
                raise Fail(2, f"依赖包 {name} 的 Git remote URL 含凭据")


def verify_package_tree(path, name, rev):
    _, locations = git(path, b"rev-parse", b"--show-toplevel", b"--absolute-git-dir", b"--git-common-dir")
    top = os.fsencode(path)
    gitdir = top + b"/.git"
    dirs = locations.removesuffix(b"\n").split(b"\n")
    if len(dirs) != 3 or dirs[:2] != [top, gitdir] or os.path.normpath(os.path.join(top, dirs[2])) != gitdir:
        raise Fail(2, f"依赖包 {name} 的工作树或 Git 目录漂移")
    if git(path, b"rev-parse", b"--verify", b"HEAD")[1] != rev + b"\n" or \
            git(path, b"cat-file", b"-t", rev)[1] != b"commit\n":
        raise Fail(2, f"依赖包 {name} 的 HEAD 不等于清单 rev")
    _, entries = git(path, b"ls-files", b"-v", b"-z")
    if any(not row.startswith(b"H ") for row in entries.split(b"\0")[:-1]):
        raise Fail(2, f"依赖包 {name} 的 Git 索引含稀疏或忽略标记")
    if git(path, b"diff-index", b"--cached", b"--quiet", b"--ignore-submodules=none", b"HEAD", b"--", ok=(0, 1))[0]:
        raise Fail(2, f"依赖包 {name} 的索引与 HEAD 树不一致")
    _, rows = git(path, b"ls-tree", b"-r", b"-z", b"HEAD")
    tracked = set()
    for row in rows.split(b"\0")[:-1]:
        match = TREE_ENTRY.fullmatch(row)
        if not match or match[2] != b"blob":
            raise Fail(2, f"依赖包 {name} 有不支持的 Git 树条目")
        mode, _, oid, rel = match.groups()
        source = os.path.join(top, rel)
        parent = os.path.dirname(source)
        if any(p in (b"", b".", b"..", b".git") for p in rel.split(b"/")) or os.path.realpath(parent) != parent:
            raise Fail(2, f"依赖包 {name} 有非法跟踪路径")
        current = os.lstat(source)
        algorithm = "sha256" if len(oid) == 64 else "sha1"  # DevSkim: ignore DS126858 复现 Git blob 对象格式
        digest = hashlib.new(algorithm, usedforsecurity=False)
        if mode == b"120000" and stat.S_ISLNK(current.st_mode):
            target = os.readlink(source)
            digest.update(b"blob %d\0" % len(target) + target)
        elif mode in (b"100644", b"100755") and stat.S_ISREG(current.st_mode) and \
                bool(current.st_mode & stat.S_IXUSR) == (mode == b"100755"):
            digest.update(b"blob %d\0" % current.st_size)
            with os.fdopen(os.open(source, os.O_RDONLY | os.O_NOFOLLOW), "rb") as stream:
                for chunk in iter(lambda: stream.read(65536), b""):
                    digest.update(chunk)
        else:
            raise Fail(2, f"依赖包 {name} 有跟踪文件类型或权限漂移")
        if digest.hexdigest().encode() != oid:
            raise Fail(2, f"依赖包 {name} 的跟踪文件内容与 HEAD 不一致")
        tracked.add(rel)

    # Git 只读已验证的版本库 .gitignore，不能由未跟踪 .gitignore 隐藏额外文件。
    def walk_error(error):
        raise error

    for directory, dirs, files in os.walk(top, onerror=walk_error):
        if directory == top:
            dirs.remove(b".git")
        for entry in dirs + files:
            source = os.path.join(directory, entry)
            mode = os.lstat(source).st_mode
            if stat.S_ISLNK(mode):
                if os.path.isabs(os.readlink(source)) or os.path.commonpath(
                    (top, os.path.realpath(source))
                ) != top:
                    raise Fail(2, f"依赖包 {name} 的链接离开包根")
            elif not (stat.S_ISREG(mode) or stat.S_ISDIR(mode)):
                raise Fail(2, f"依赖包 {name} 有非普通文件")
            rel = os.path.relpath(source, top)
            if entry == b".gitignore" and rel not in tracked and not rel.startswith(b".lake/"):
                raise Fail(2, f"依赖包 {name} 在 .lake 外含未跟踪的 .gitignore")
    if git(path, b"ls-files", b"--others", b"--exclude-per-directory=.gitignore",
           b"-z", b"--", b".", b":!.lake")[1]:
        raise Fail(2, f"依赖包 {name} 在 .lake 外有未跟踪文件")


def cmd_verify_packages(opts):
    root = os.path.join(os.path.realpath(os.path.dirname(os.path.abspath(opts["--packages"]))),
                        os.path.basename(os.path.abspath(opts["--packages"])))
    with open(opts["--file"], "rb") as stream:
        entries = manifest_entries(stream.read())
    if not stat.S_ISDIR(os.lstat(root).st_mode) or set(os.listdir(root)) != set(entries):
        raise Fail(2, "暂存依赖根必须是真实目录，且只含清单包")
    for name, (rev, _) in entries.items():
        path, gitdir, _, _ = package_locations(root, name)
        verify_package_config(path, gitdir, name)
        verify_package_tree(path, name, rev)
    print(f"FM_CI PACKAGES_OK count={len(entries)}")


def cmd_package_binds(opts):
    root, dest = opts["--packages"], opts["--mount"]
    with open(opts["--file"], "rb") as stream:
        entries = manifest_entries(stream.read())
    ensure_empty_dir(opts["--out"])
    binds = ["--tmpfs", dest]
    for name, (rev, url) in entries.items():
        path, _, objects, index = package_locations(root, name)
        stub = os.path.join(opts["--out"], name)
        os.mkdir(stub, 0o755)
        for subdir in ("objects", "refs"):
            os.mkdir(os.path.join(stub, subdir), 0o755)
        quoted = url.replace("\\", "\\\\").replace('"', '\\"')
        sha256 = len(rev) == 64
        cfg = (f"[core]\n\trepositoryformatversion = {int(sha256)}\n\tfilemode = true\n\tbare = false\n"
               f'[remote "origin"]\n\turl = "{quoted}"\n')
        if sha256:
            cfg += "[extensions]\n\tobjectFormat = sha256\n"
        write_files(stub, (("HEAD", rev + b"\n"), ("config", cfg.encode()), ("index", b"")))
        mount = os.path.join(dest, name)
        binds += ["--ro-bind", path, mount, "--ro-bind", stub, mount + "/.git",
                  "--ro-bind", objects, mount + "/.git/objects", "--ro-bind", index, mount + "/.git/index"]
    binds += ["--remount-ro", dest]
    sys.stdout.buffer.write(b"\0".join(map(os.fsencode, binds)) + b"\0")


def cmd_validate_comparator(opts, flags):
    path = opts["--file"]
    try:
        with open(path, "rb") as f:
            raw = f.read()
    except OSError as e:
        raise Fail(2, f"读不到 comparator 配置 {path}: {e}")
    cfg = strict_json(raw, path)
    if not isinstance(cfg, dict):
        raise Fail(1, "门 5：comparator 配置顶层须为 JSON 对象")
    extra_keys = sorted(set(cfg.keys()) - ALLOWED_COMPARATOR_KEYS)
    if extra_keys:
        raise Fail(1, f"门 5：comparator 配置含白名单外顶层键: {extra_keys}")
    allow_def = "--allow-def-names" in flags
    allow_sample = "--allow-sample-modules" in flags

    def_names = cfg.get("definition_names")
    if def_names is not None:
        if not isinstance(def_names, list) or not all(isinstance(x, str) for x in def_names):
            raise Fail(1, "门 5：definition_names 须为字符串数组")
        if def_names and not allow_def:
            raise Fail(1, f"门 5：comparator.json 的 definition_names 必须为空，现有 {def_names}")

    chal = cfg.get("challenge_module")
    sol = cfg.get("solution_module")
    if not isinstance(chal, str) or not MOD_NAME.fullmatch(chal):
        raise Fail(1, f"门 5：challenge_module 非法: {chal!r}")
    if not isinstance(sol, str) or not MOD_NAME.fullmatch(sol):
        raise Fail(1, f"门 5：solution_module 非法: {sol!r}")
    if chal == sol:
        raise Fail(1, "门 5：challenge_module 与 solution_module 不得相同")
    if not allow_sample and not is_challenge_rel(module_to_rel(chal)):
        raise Fail(1, f"门 5：challenge_module ({chal}) 必须落在声明/挑战目录（{', '.join(CHALLENGE_MODULE_PREFIXES)}）")
    if is_challenge_rel(module_to_rel(sol)) or sol in CHALLENGE_MODULE_PREFIXES:
        raise Fail(1, f"门 5：solution_module ({sol}) 不得落在声明/挑战取料范围（{', '.join(CHALLENGE_MODULE_PREFIXES)}）")

    thms = cfg.get("theorem_names")
    if not isinstance(thms, list) or not thms or not all(isinstance(x, str) and DECL_NAME.fullmatch(x) for x in thms):
        raise Fail(1, "门 5：theorem_names 须为非空合法声明名数组")

    axioms = cfg.get("permitted_axioms")
    if not isinstance(axioms, list) or not all(isinstance(x, str) for x in axioms):
        raise Fail(1, "门 5：permitted_axioms 须为字符串数组")
    bad_axioms = [a for a in axioms if a not in STANDARD_AXIOMS]
    if bad_axioms:
        raise Fail(1, f"门 5：permitted_axioms 含标准三公理之外的公理: {bad_axioms}")

    print(f"CHALLENGE_MODULE={chal}")
    print(f"SOLUTION_MODULE={sol}")
    targets = []
    if "Quot.sound" in axioms:
        targets.extend(QUOT_TARGETS)
    targets.extend(thms)
    targets.extend(axioms)
    targets.extend(PRIMITIVE_TARGETS)
    if def_names:
        targets.extend(def_names)
    seen = set()
    for t in targets:
        if t not in seen:
            seen.add(t)
            print(f"EXPORT_TARGET={t}")


def parse_cli(argv):
    if not argv:
        raise Fail(2, "缺少子命令（configs|audited|challenge|blob|validate-comparator-config）")
    sub, rest = argv[0], argv[1:]
    opts, flags = {}, set()
    i = 0
    while i < len(rest):
        a = rest[i]
        if a in ("--allow-def-names", "--allow-sample-modules"):
            flags.add(a)
            i += 1
        elif a in ("--repo", "--base", "--head", "--rev", "--path", "--out", "--file",
                   "--config-rev", "--packages", "--mount"):
            if i + 1 >= len(rest) or a in opts:
                raise Fail(2, f"参数错误: {a}")
            opts[a] = rest[i + 1]
            i += 2
        else:
            raise Fail(2, f"未知参数: {a}")
    return sub, opts, flags


def main(argv):
    try:
        sub, opts, flags = parse_cli(argv)
        if sub == "configs":
            for k in ("--repo", "--base", "--out"):
                if k not in opts:
                    raise Fail(2, f"configs 缺少 {k}")
            cmd_configs(opts)
        elif sub == "audited":
            for k in ("--repo", "--base", "--head", "--out"):
                if k not in opts:
                    raise Fail(2, f"audited 缺少 {k}")
            cmd_workspace(opts, challenge_only=False)
        elif sub == "challenge":
            for k in ("--repo", "--base", "--head", "--out"):
                if k not in opts:
                    raise Fail(2, f"challenge 缺少 {k}")
            cmd_workspace(opts, challenge_only=True)
        elif sub == "blob":
            for k in ("--repo", "--rev", "--path", "--out"):
                if k not in opts:
                    raise Fail(2, f"blob 缺少 {k}")
            cmd_blob(opts)
        elif sub in ("comparator-input", "verify-packages", "package-binds"):
            entry, required = {
                "comparator-input": (cmd_comparator_input, ("--repo", "--rev", "--out")),
                "verify-packages": (cmd_verify_packages, ("--file", "--packages")),
                "package-binds": (cmd_package_binds, ("--file", "--packages", "--out", "--mount")),
            }[sub]
            for key in required:
                if key not in opts:
                    raise Fail(2, f"{sub} 缺少 {key}")
            entry(opts)
        elif sub == "validate-comparator-config":
            if "--file" not in opts:
                raise Fail(2, "validate-comparator-config 缺少 --file")
            cmd_validate_comparator(opts, flags)
        else:
            raise Fail(2, f"未知子命令: {sub}")
        return 0
    except Fail as e:
        sys.stderr.write(f"FM_CI MATERIALIZE ERROR ({e.code}): {e.msg}\n")
        return e.code
    except Exception as e:  # noqa: BLE001
        sys.stderr.write(f"FM_CI MATERIALIZE INTERNAL: {type(e).__name__}: {e}\n")
        return 2


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
