"""共端折线小模型。谓词的求值、比较及见证检查都由 Lean 完成。"""

import argparse
from functools import cache
import hashlib
from itertools import product
import json
from math import comb
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


LAB = Path(__file__).resolve().parents[1]
VOCAB = LAB / "tools" / "smallmodel" / "vocab.json"
ENGINE = "ChanLabTools.SmallModel"
SAMPLES = "ChanLabTools.SmallModelSamples"
BUILD_INPUT = "Chan.Proofs.CanonicalTowerExistence"
BASE_IMPORTS = ("Chan.Defs.Alt.Zigzag", BUILD_INPUT)
BACKING_IMPORTS = (
    "Chan.Proofs.CleanSplitBase", "Chan.Proofs.InterfaceLaws", "Chan.Proofs.SymmetryBasics",
)
IDENT = r"[^\W\d][\w'!?]*"
QNAME = re.compile(rf"{IDENT}(?:\.{IDENT})+", re.UNICODE)
MODNAME = re.compile(r"[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)*")
TYPES = {
    "bool": ("Bool", "encodeBool"),
    "nat": ("Nat", "encodeNat"),
    "option_nat": ("Option Nat", "encodeOptionNat"),
}
HEURISTIC = "启发式"


def packed(obj):
    return json.dumps(obj, ensure_ascii=False, separators=(",", ":"), allow_nan=False)


def put_json(result, out=None):
    line = packed(result) + "\n"
    if out is None:
        print(line, end="")
    else:
        out.write_text(line, encoding="utf-8")


def qname(text):
    if not QNAME.fullmatch(text):
        raise ValueError(f"需要 Lean 常量全名：{text}")
    return text


def module_name(text):
    if not MODNAME.fullmatch(text):
        raise ValueError(f"无效 Lean 模块名：{text}")
    return text


def bounds(text):
    match = re.fullmatch(r"([1-9][0-9]*)\.\.([1-9][0-9]*)", text)
    if not match:
        raise argparse.ArgumentTypeError("长度范围须写作 a..b，两端为正整数")
    a, b = map(int, match.groups())
    if a > b:
        raise argparse.ArgumentTypeError("长度范围下界不得大于上界")
    return a, b


def length(text):
    n = int(text)
    if n < 1:
        raise argparse.ArgumentTypeError("段数须为正整数")
    return n


@cache
def order_type_count(n):
    """独立计数：固定字母表交替词做前缀和，再容斥掉未出现的排名。"""
    words = [0]
    for m in range(1, n + 2):
        ends = [1] * m
        for i in range(n):
            acc, nxt = 0, [0] * m
            for j in (range(m) if i % 2 == 0 else range(m - 1, -1, -1)):
                nxt[j] = acc
                acc += ends[j]
            ends = nxt
        words.append(2 * sum(ends))  # 排名反转互换两种首段方向
    return sum(
        sum((-1) ** (m - j) * comb(m, j) * words[j] for j in range(m + 1))
        for m in range(1, n + 2)
    )


class Lean:
    def __init__(self, root=LAB, git_root=None):
        self.root = root
        self.git_root = git_root or root.parent
        self.scratch = root / ".lake"
        self.scratch.mkdir(exist_ok=True)

    def run(self, *args, output=None):
        result = subprocess.run(
            args, cwd=self.root, stdout=output or subprocess.PIPE,
            stderr=subprocess.PIPE, text=True, encoding="utf-8",
        )
        if result.returncode:
            diagnostic = result.stdout or ""
            if output is not None:
                output.seek(max(0, output.tell() - 8192))
                diagnostic = output.read().decode("utf-8", errors="replace")
            raise ValueError(f"{args[0]} 退出 {result.returncode}：\n{diagnostic}{result.stderr}")
        return result.stdout

    def main_commit(self):
        prefix = ("git", "-C", str(self.git_root))
        changed = self.run(*prefix, "status", "--porcelain", "--", "formal_math")
        if changed:
            raise ValueError("formal_math 有未提交改动，不能把表标成提交上的读数")
        base = self.run(*prefix, "merge-base", "HEAD", "refs/remotes/origin/main").strip()
        if self.run(*prefix, "diff", "--name-only", base, "HEAD", "--", "formal_math"):
            raise ValueError("当前提交的 formal_math 与主干基线不同")
        return base

    def modules(self):
        return [
            ".".join(path.relative_to(self.root).with_suffix("").parts)
            for lane in ("ChanLab", "ChanLabTools")
            for path in sorted((self.root / lane).rglob("*.lean"))
        ]

    def build(self, *modules):
        self.run("lake", "build", "--wfail", *("+" + module_name(m) for m in modules))

    def lean(self, text, *, execute=False, output=None):
        with tempfile.NamedTemporaryFile(
            mode="w", encoding="utf-8", suffix=".lean", prefix="SM", dir=self.scratch,
        ) as source:
            source.write(text)
            source.flush()
            args = ("lake", "env", "lean", "-DwarningAsError=true")
            return self.run(*args, *(("--run",) if execute else ()), source.name, output=output)

    def imports(self, extra, *, search=False):
        if search and not extra:
            extra = self.modules()
        modules = tuple(dict.fromkeys((ENGINE, *extra)))
        self.build(*modules)
        return modules


def imports(modules, *, public=False):
    prefix = "public import" if public else "import"
    return "".join(f"{prefix} {module_name(m)}\n" for m in modules)


def lean_start(modules):
    return (
        imports(("Lean", *modules))
        + "\nopen Lean Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Level\n"
        + "open ChanLabTools.SmallModel\nset_option autoImplicit false\n\n"
    )


def load_vocab(path):
    raw = path.read_bytes()
    rows = json.loads(raw)
    if not isinstance(rows, list) or not rows:
        raise ValueError("词汇表须为非空 JSON 数组")
    seen = set()
    for c in rows:
        if (not isinstance(c, dict) or set(c) != {"id", "lean", "type", "backed_by", "note"}
                or not all(isinstance(v, str) for v in c.values())
                or c["type"] not in TYPES or not c["id"] or not c["lean"].strip()
                or c["id"] in seen):
            raise ValueError("词汇表列格式错误、列名重复或类型未知")
        seen.add(c["id"])
    return rows, hashlib.sha256(raw).hexdigest()


def write_table(lean, n, vocab, out, extra=()):
    columns, digest = load_vocab(vocab)
    modules = lean.imports((*BACKING_IMPORTS, *extra))
    count = order_type_count(n)
    header = dict(
        space="zigzag", length=n, exhaustive=True, row_count=count,
        main_commit=lean.main_commit(), vocab_sha256=digest,
    )
    meta = packed(packed(header))
    cols = "#[" + ",\n ".join(
        f"({packed(packed(c))}, {packed(c['backed_by'])})" for c in columns
    ) + "]"
    defs = "".join(
        f"def smCell{i} : Segs → {TYPES[c['type']][0]} :=\n  {c['lean']}\n\n"
        for i, c in enumerate(columns)
    )
    values = "#[" + ", ".join(
        f"{TYPES[c['type']][1]} (smCell{i} xs)" for i, c in enumerate(columns)
    ) + "]"
    src = lean_start(modules) + defs + f"""
run_cmd
  let env ← getEnv
  let entries : Array (String × String) := {cols}
  let flags := entries.map fun (_, name) =>
    !name.isEmpty && (env.find? name.toName).isSome
  let cols ← (entries.zip flags).mapM fun ((raw, _), backed) => do
    let .ok col := Json.parse raw | throwError "无法读入词汇表列"
    pure (col.setObjVal! "backed" (toJson backed))
  let .ok headerJson := Json.parse {meta} | throwError "无法读入表头"
  let headerJson := headerJson.setObjVal! "columns" (.arr cols)
  let headerJson := headerJson.setObjVal! "evidence"
    (toJson (if flags.all id then "有限穷举" else "启发式"))
  liftM (IO.println headerJson.compress)

def main : IO Unit :=
  writeRows {n} {count} (fun xs => {values})
"""
    # 与目标同卷暂存；Lean 失败不会留下看似完整的表。
    with tempfile.NamedTemporaryFile(dir=out.parent, prefix=".sm-", delete=False) as output:
        tmp = Path(output.name)
        try:
            lean.lean(src, execute=True, output=output)
            output.seek(0)
            actual = json.loads(output.readline())
            if any(actual.get(k) != v for k, v in header.items()):
                raise ValueError("Lean 表头与请求不符")
            output.close()
            tmp.replace(out)
        finally:
            tmp.unlink(missing_ok=True)
    return actual


def scan(lean, modules, tests, lo, hi):
    calls = ", ".join(f"({term})" for term in tests)
    program = lean_start(modules) + "def main : IO Unit := do\n"
    for n in range(lo, hi + 1):
        program += f"  IO.println (toJson (← scan {n} {order_type_count(n)} #[{calls}])).compress\n"
    records = [json.loads(line) for line in lean.lean(program, execute=True).splitlines()]
    if len(records) != hi - lo + 1 or any(len(row) != len(tests) for row in records):
        raise ValueError("Lean 未返回完整的判定记录")
    return list(zip(*records))


def concrete(key):
    return (
        f"let xs := {BUILD_INPUT.rsplit('.', 1)[0]}.CanonicalTower.prices {key}\n"
        "  let z : Chan.Defs.Alt.Zigzag Nat := ⟨⟨xs, by decide⟩, by decide⟩\n"
    )


def witness(lean, modules, mode, names, hit, directory):
    pred = (
        f"{names[0]} z.val.items ≠ true" if mode == "falsify"
        else f"{names[0]} z.val.items ≠ {names[1]} z.val.items"
    )
    program = imports((*BASE_IMPORTS, *modules)) + (
        "\nset_option maxRecDepth 10000 in\n"
        "set_option maxHeartbeats 2000000 in\n"
        "theorem smallModelWitness :\n"
        f"  {concrete(hit['key'])}  {pred} := by decide +kernel\n"
    )
    lean.lean(program)
    with tempfile.NamedTemporaryFile(
        mode="w", encoding="utf-8", suffix=".lean", prefix="SMWitness", dir=directory, delete=False,
    ) as source:
        source.write(program)
        return str(Path(source.name).resolve())


def export_pred(lean, modules, name):
    """只展开工具定义，保留来自主线和研究库的常量引用。"""
    src = lean_start(modules) + f"def smPred : Segs → Bool := {name}\n"
    exporter = r"""
set_option pp.maxSteps 1000000
set_option pp.proofs.threshold 1000000
run_cmd
  let env ← getEnv
  let inTool (n : Name) := ((env.getModuleIdxFor? n).bind (env.header.moduleNames[·.toNat]?)).any
    (fun m => m.getRoot == `ChanLabTools)
  let some expr := (env.find? `smPred).bind (·.value?)
    | throwError "无法取得待证性质"
  let data ← Elab.Command.liftTermElabM do
    let body ← Meta.deltaExpand expr (fun n => inTool n && !Meta.isMatcherCore env n)
    -- 未使用的分支绑定量用下划线前缀，不改变内核表达式。
    let body ← Core.transform body (post := fun e => pure (.done (match e with
      | .lam _ t b bi => if b.hasLooseBVar 0 then e else .lam `_unused t b bi
      | .forallE _ t b bi => if b.hasLooseBVar 0 then e else .forallE `_unused t b bi
      | .letE _ t v b nd => if b.hasLooseBVar 0 then e else .letE `_unused t v b nd
      | _ => e)))
    let names := body.getUsedConstants
    if let some n := names.find? (fun n => inTool n && !Meta.isMatcherCore env n) then
      throwError m!"待证性质依赖不能直接入库的工具声明 {n}"
    let dependencies := ((names.filter (fun n => !inTool n)).filterMap fun n =>
      (env.getModuleIdxFor? n).bind (env.header.moduleNames[·.toNat]?)).map toString
    let shown ← withOptions (fun opts => opts.setBool `pp.fullNames true
        |>.setBool `pp.proofs true |>.setBool `pp.deepTerms true
        |>.setBool `pp.motives.pi false) (Meta.ppExpr body)
    pure (shown.pretty 100, dependencies)
  liftM (IO.println (toJson data).compress)

def main : IO Unit := pure ()
"""
    term, dependencies = json.loads(lean.lean(src + exporter, execute=True))
    # 重精化打印项并在原环境核对定义等价，防止导出改变待证命题。
    lean.lean(src + f"\nexample : ({term}) = smPred := rfl\n")
    return term, tuple(sorted(set(dependencies)))


def emit_refutation(lean, modules, name, topic, span, hit):
    if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", topic):
        raise ValueError("主题须为单个 ASCII Lean 模块名")
    n = len(hit["key"]) - 1
    stem = re.sub(r"[^A-Za-z0-9_]", "_", name)
    decl = f"SM_{stem}_L{n}"
    directory = lean.root / "ChanLab" / "Refuted" / topic
    path = directory / (decl + ".lean")
    if path.exists():
        raise ValueError(f"已存在同名研究条目：{path}")
    term, dependencies = export_pred(lean, modules, name)
    ns = f"ChanLab.Refuted.{topic}"
    froms = tuple(dict.fromkeys((*BASE_IMPORTS, *dependencies)))
    statement = (
        f"let pred : List (Chan.Defs.Alt.Seg Nat) → Bool := ({term})\n"
        f"  ∀ z : Chan.Defs.Alt.Zigzag Nat, z.val.items.length = {n} → pred z.val.items = true"
    )
    program = "module\n\n" + imports(froms, public=True) + f"""
namespace {ns}

@[expose] public section

/-- 反驳 {name} 在 {n} 段共端折线上的全称说法。 -/
def {decl} : Prop :=
  {statement}

end

public section

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem {decl}_refuted : ¬ {decl} := by
  intro h
  {concrete(hit['key'])}  exact (by decide +kernel : ({term}) z.val.items ≠ true) (h z (by decide +kernel))

end

end {ns}
"""
    # 先独立机检，再把源码及手填台账一起交给研究库入库门。
    lean.lean(program)
    ledger = lean.root / "ledger.jsonl"
    old = ledger.read_bytes()
    row = dict(name=f"{ns}.{decl}", topic=topic, source=name,
               search_bound=f"zigzag 穷举 {span[0]}..{span[1]} 段；反例在 {n} 段",
               note=f"最小反例的规范价位：{hit['key']}。")
    new_dir = not directory.exists()
    directory.mkdir(parents=True, exist_ok=True)
    with path.open("x", encoding="utf-8") as sink:
        sink.write(program)
    try:
        with ledger.open("a", encoding="utf-8") as sink:
            sink.write(packed(row) + "\n")
        lean.run(sys.executable, "-I", "tools/lab.py", "admit")
    except BaseException:
        ledger.write_bytes(old)
        path.unlink()
        if new_dir:
            directory.rmdir()
        raise
    return dict(path=str(path), name=row["name"])


def search(lean, mode, names, span, out, extra=(), topic=None):
    names = tuple(map(qname, names))
    modules = lean.imports(extra, search=True)
    checks = " ".join((("falsifies" if mode == "falsify" else "differs"), *names))
    rows, = scan(lean, modules, (checks,), *span)
    hit = next((row["first"] for row in rows if row["first"] is not None), None)
    result = dict(
        space="zigzag", exhaustive=True, main_commit=lean.main_commit(), evidence=HEURISTIC,
        found=hit is not None, witness=hit, lengths=[
            dict(length=row["length"], instances=row["instances"], differences=row["differences"],
                 found=row["first"] is not None)
            for row in rows
        ],
    )
    if hit is not None:
        hit["length"] = len(hit["key"]) - 1
        hit["file"] = witness(lean, modules, mode, names, hit, out.parent if out else Path.cwd())
        if topic is not None:
            try:
                result["refutation"] = emit_refutation(lean, modules, names[0], topic, span, hit)
            except (OSError, ValueError) as error:
                raise ValueError(f"入库失败，已核验的独立见证保留在 {hit['file']}：{error}") from error
    return result


def require(ok, message):
    if not ok:
        raise ValueError(f"自测失败：{message}")
    print(f"小模型自测通过：{message}")


def selftest(lean):
    expected = [2, 6, 22, 102, 562, 3618, 26586, 219798, 2018686, 20393790]
    require([order_type_count(n) for n in range(1, 11)] == expected
            and sum(expected) == 22663172, "#2318 全长度计数")
    modules = lean.imports((SAMPLES,))
    with tempfile.TemporaryDirectory(prefix="sm-test-", dir=lean.scratch) as tmp:
        d = Path(tmp)
        bad = ("allTriplesOverlap", "coreAlwaysStrict", "firstSeedAlwaysZero")
        good = ("tripleCriterion", "windowSeeds", "overlapNotGap")
        predicates = [f"falsifies {SAMPLES}.{name}" for name in (*bad, *good)]
        cases = scan(lean, modules, predicates, 3, 7)
        for name, rows in zip(bad, cases[:3]):
            hit = next((r["first"] for r in rows if r["first"]), None)
            require(hit is not None, f"{name} 找到反例")
            witness(lean, modules, "falsify", (f"{SAMPLES}.{name}",), hit, d)
        require(cases[0][0]["first"]["key"] == [1, 0, 3, 2], "三段反例为字典序最小")
        witness(lean, modules, "falsify", (f"{SAMPLES}.{bad[0]}",), {"key": [10, 12, 5, 8]}, d)
        for name, rows in zip(good, cases[3:]):
            require([r["instances"] for r in rows] == expected[2:7]
                    and not any(r["differences"] for r in rows), f"{name} 在 3 至 7 段无反例")
        sep = ("coreLow", "hullLow", "coreLowAgain")
        split, same = scan(lean, modules, (
            f"differs {SAMPLES}.{sep[0]} {SAMPLES}.{sep[1]}",
            f"differs {SAMPLES}.{sep[0]} {SAMPLES}.{sep[2]}",
        ), 3, 5)
        require(split[0]["first"] is not None and not any(r["differences"] for r in same),
                "异函数可分离，恒等函数不分离")
        witness(lean, modules, "separate", tuple(f"{SAMPLES}.{x}" for x in sep[:2]), split[0]["first"], d)
        v = json.loads(VOCAB.read_bytes())
        positive_vocab = d / "backed-vocab.json"
        positive_vocab.write_text(packed(v[:2]), encoding="utf-8")
        backed_table = write_table(lean, 3, positive_vocab, d / "backed.jsonl")
        require(all(c["backed"] for c in backed_table["columns"])
                and backed_table["evidence"] == "有限穷举", "有背书列的有限穷举标记")
        v = v[:2]
        v[0]["backed_by"] = "Chan.Proofs.SymmetryBasics.MissingTheorem"
        option = d / "bad-vocab.json"
        option.write_text(packed(v), encoding="utf-8")
        a, b = d / "a.jsonl", d / "b.jsonl"
        header = write_table(lean, 3, option, a)
        write_table(lean, 3, option, b)
        require(a.read_bytes() == b.read_bytes(), "同一输入的整表逐字节一致")
        require(not header["columns"][0]["backed"] and header["columns"][1]["backed"]
                and header["evidence"] == HEURISTIC, "拼错背书声明标为启发式")
        rows = [json.loads(line) for line in a.read_text(encoding="utf-8").splitlines()[1:]]
        keys = [
            list(p) for p in product(range(4), repeat=4)
            if set(p) == set(range(max(p) + 1)) and (p[0] < p[1] > p[2] < p[3] or p[0] > p[1] < p[2] > p[3])
        ]
        require([row["key"] for row in rows] == keys
                and all(row["dir0"] == ("up" if key[0] < key[1] else "down")
                        for row, key in zip(rows, keys)), "三段整表的序型、顺序、首段方向逐行对照")
        isolated = d / "formal_lab"
        isolated.mkdir()
        for filename in ("lakefile.toml", "lake-manifest.json", "lean-toolchain", "ledger.jsonl"):
            shutil.copyfile(lean.root / filename, isolated / filename)
        for sub in ("ChanLab", "ChanLabTools", "tools"):
            shutil.copytree(lean.root / sub, isolated / sub)
        (d / "formal_math").symlink_to(lean.root.parent / "formal_math", target_is_directory=True)
        trial = Lean(isolated, lean.git_root)
        imports_ = trial.imports((SAMPLES,))
        entry = emit_refutation(trial, imports_, f"{SAMPLES}.{bad[0]}", "SmallModelSelftest",
                                (3, 3), cases[0][0]["first"])
        require(Path(entry["path"]).is_file() and entry["name"] in (isolated / "ledger.jsonl").read_text(),
                "工具谓词展开后通过研究库 admit")
    return dict(selftest="通过")


def main():
    parser = argparse.ArgumentParser(description="共端折线序型真值表、证伪与分离")
    cmds = parser.add_subparsers(dest="cmd", required=True)
    table = cmds.add_parser("table", help="输出真值表（JSON Lines）")
    table.add_argument("--space", choices=("zigzag",), required=True)
    table.add_argument("--len", type=length, required=True)
    table.add_argument("--vocab", type=Path, default=VOCAB)
    table.add_argument("--out", type=Path, required=True)
    for cmd in ("falsify", "separate"):
        search_parser = cmds.add_parser(cmd, help=("搜索反例" if cmd == "falsify" else "比较两种计算结果"))
        search_parser.add_argument("--len", type=bounds, required=True)
        search_parser.add_argument("--out", type=Path)
        if cmd == "falsify":
            search_parser.add_argument("--pred", required=True)
            search_parser.add_argument("--emit", metavar="主题")
        else:
            search_parser.add_argument("--a", required=True)
            search_parser.add_argument("--b", required=True)
    for p in (table, *[cmds.choices[name] for name in ("falsify", "separate")]):
        p.add_argument("--import", action="append", default=[], dest="modules",
                       metavar="模块", help="显式指定要导入的 Lean 模块，可重复")
    cmds.add_parser("selftest", help="运行序型、谓词、见证与入库夹具")
    args = parser.parse_args()

    try:
        lean = Lean()
        if args.cmd == "table":
            header = write_table(lean, args.len, args.vocab, args.out, args.modules)
            put_json(dict(out=str(args.out), row_count=header["row_count"], evidence=header["evidence"]))
        elif args.cmd == "selftest":
            put_json(selftest(lean))
        else:
            names = (args.pred,) if args.cmd == "falsify" else (args.a, args.b)
            result = search(lean, args.cmd, names, args.len, args.out, args.modules,
                            getattr(args, "emit", None))
            put_json(result, args.out)
    except (OSError, ValueError) as error:
        print(f"小模型工具出错：{error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
