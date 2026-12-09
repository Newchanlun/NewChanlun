"""共端折线小模型。谓词的求值、比较及见证检查都由 Lean 完成。"""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from functools import cache
import hashlib
from itertools import product
import json
from math import comb
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time


LAB = Path(__file__).resolve().parents[1]
LOCAL = LAB / "tools" / "smallmodel" / "local.json"
TOWER = LAB / "tools" / "smallmodel" / "tower.json"
TOWER_BACKING = "ChanLab.Proved.Tower.RowInvariance"
TOWER_WIDER = LAB / "tools" / "smallmodel" / "tower_wider.json"
TOWER_WIDER_BACKING = "ChanLab.Proved.Tower.WiderInvariance"
VOCAB = LAB / "tools" / "smallmodel" / "vocab.json"
ENGINE = "ChanLabTools.SmallModel"
SAMPLES = "ChanLabTools.SmallModelSamples"
BUILD_INPUT = "Chan.Proofs.CanonicalTowerExistence"
BASE_IMPORTS = ("Chan.Defs.Alt.Zigzag", BUILD_INPUT)
BACKING_IMPORTS = (
    "Chan.Proofs.CleanSplitBase", "Chan.Proofs.CenterBasics",
    "Chan.Proofs.InterfaceLaws", "Chan.Proofs.SymmetryBasics",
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


DROP_RUN = "tools/DropRun.lean"
DROP_TOOL = "ChanLabTools.Drop"
DROP_SAMPLES = "ChanLabTools.DropSamples"
DROP_DETAIL = {
    "proof_unavailable": "私有级导入后仍无可读的内核证明项",
    "unused_in_proof_and_type": "证明项、后续绑定类型和结论均不依赖此前提",
    "proof_uses_premise": "证明项使用此前提；本次只做甲步",
    "dependent_premise": "后续绑定类型或结论依赖命题证明，不能直接删除",
    "shape_primary": "缺少单一有线性序的价格类型与主折线输入",
    "shape_price": "无法专化为单一的自然数价格类型",
    "shape_instance": "含价格线性序以外的类型类参数",
    "shape_multiple_primary": "含多份独立的主输入",
    "shape_input": "其余输入不是自然数下标、段表里的段或可求出的中枢",
    "shape_conclusion": "结论不是命题",
    "shape_telescope": "具体化前后的命题前提绑定不一一对应",
    "decidable": "不能合成可用于计算的 Decidable 实例",
    "evaluation": "无法编译或求值命题的 Decidable 实例",
    "witness_check": "候选反例没有通过独立 Lean 内核复核",
    "timeout": "搜索超时",
    "exhausted": "指定 zigzag 搜索界内无反例",
    "counterexample": "其余前提均真，此前提及结论均假",
    "proof_export": "原证明项无法在独立的研究库模块中重精化",
    "statement_export": "加强陈述无法在不导入工具的研究库模块中重精化",
}


def drop_process(lean, *args, timeout=None):
    cmd = ("lake", "env", "lean", "-DwarningAsError=true", "--run", DROP_RUN, *args)
    started = time.monotonic()
    with subprocess.Popen(cmd, cwd=lean.root, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                          start_new_session=True) as child:
        timed_out = False
        try:
            stdout, stderr = child.communicate(timeout=timeout)
        except subprocess.TimeoutExpired:
            timed_out = True
            try:
                os.killpg(child.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            stdout, stderr = child.communicate()
    elapsed = time.monotonic() - started
    if child.returncode and not timed_out:
        diagnostic = (stderr or stdout[-8192:]).decode("utf-8", errors="replace")
        raise ValueError(f"去前提程序退出 {child.returncode}：{diagnostic}")
    # 超时时可能刚好中断最后一条 JSON 行；只采信已完整写出的记录。
    if timed_out and stdout and not stdout.endswith(b"\n"):
        stdout = stdout.rpartition(b"\n")[0]
    return [json.loads(line) for line in stdout.splitlines()], timed_out, elapsed


def drop_modules(lean, include):
    root = lean.root.parent / "formal_math"
    all_modules = [".".join(p.relative_to(root).with_suffix("").parts)
                   for p in sorted((root / "Chan" / "Proofs").rglob("*.lean"))]
    if not include:
        return all_modules
    result = sorted(set(map(module_name, include)))
    if unknown := set(result) - {*all_modules, DROP_SAMPLES}:
        raise ValueError(f"不在主线证明模块中：{', '.join(sorted(unknown))}")
    return result


def drop_redundancy(theorems):
    """从直接未用的绑定出发，求原样空传的不动点，再按调用边归组。"""
    premises = {(t["theorem"], p["index"]): p for t in theorems for p in t["premises"]}
    direct = {key for key, p in premises.items() if p["status"] == "redundant"}
    pending = {
        key: sorted({(c["callee"], c["index"]) for c in p["calls"]})
        for key, p in premises.items() if p["calls"]
    }
    redundant = dict.fromkeys(direct, ())
    while added := {key: calls for key, calls in pending.items()
                    if all(c in redundant for c in calls)}:
        redundant.update(added)
        for key in added:
            del pending[key]

    neighbors = {key: list(calls) for key, calls in redundant.items()}
    for caller, calls in redundant.items():
        for callee in calls:
            neighbors[callee].append(caller)
    groups = {}
    # 多个根若经同一调用者相连，必须同删；用最小的直接未用绑定命名整组。
    for root in sorted(direct):
        stack = [root]
        group = f"{root[0]}#{root[1]}"
        while stack:
            key = stack.pop()
            if key not in groups:
                groups[key] = group
                stack.extend(neighbors[key])
    return {
        key: dict(group=groups[key],
                  via=[dict(callee=c, index=i, premise=premises[c, i]["name"]) for c, i in calls] or None)
        for key, calls in redundant.items()
    }


def drop_row(theorem, premise, redundant):
    status, code = premise["status"], premise["detail"]
    if status == "pending":
        status = "unsupported" if code == "dependent_premise" else "undecided"
    detail = DROP_DETAIL[code]
    if redundant and redundant["via"]:
        status, code = "redundant", "forwarded_to_redundant"
        targets = "、".join(f"{c['callee'].rsplit('.', 1)[-1]} 的 {c['premise']}" for c in redundant["via"])
        detail = f"只用于传给 {targets}，这些参数直接未用或也只作空传"
    return dict(theorem=theorem["theorem"], module=theorem["module"], private=theorem["private"],
                premise={k: premise[k] for k in ("index", "name", "type")}, status=status,
                detail=detail, reason=code, witness=None, searched=None,
                evidence=HEURISTIC if status == "undecided" else "证明项检查", **(redundant or {}))


def drop_status(row, status, reason, *, detail=None, evidence=HEURISTIC):
    row.update(status=status, reason=reason, detail=detail or DROP_DETAIL[reason], evidence=evidence)


def drop_stem(row):
    # 直接保留原名的层次和可见标识；标点用编号编码，避免同名条目互相覆盖。
    name = re.sub(r"[^A-Za-z0-9]", lambda m: f"_{ord(m[0]):x}_", row["theorem"])
    return f"Drop_{name}_p{row['premise']['index']}"


def drop_entry_stem(row):
    stem = drop_stem(row)
    if "__" not in stem:
        return stem
    # Lean 的风格门拒绝连续下划线。另一命名域逐记号编码，仍能读出原定理名。
    tokens = re.findall(r"[A-Za-z0-9]+|[^A-Za-z0-9]", row["theorem"])
    names = [("escx" + t if t.startswith("esc") else t) if t.isascii() and t.isalnum()
             else f"esc{ord(t):x}" for t in tokens]
    return "DropEsc_" + "_".join(names) + f"_p{row['premise']['index']}"


def drop_concrete(model, key, args, level=None):
    price = f"ULift.{{{level}}} Nat" if level else "Nat"
    if level:
        lines = [f"let xs := Chan.Proofs.CanonicalTower.prices {key}",
                 f"let priceEmb : Chan.Defs.Path.OrderEmb Nat ({price}) := ⟨ULift.up, fun _ _ => Iff.rfl⟩",
                 "let ys := xs.map (Chan.Defs.Alt.Seg.mapEmb priceEmb)",
                 f"let smZ : Chan.Defs.Alt.Zigzag ({price}) := ⟨⟨ys, by decide⟩, by decide⟩"]
    else:
        lines = [concrete(key).replace("let z :", "let smZ :").strip()]
    keys = iter(args)
    actual = []
    for i, kind in model["kinds"]:
        name = f"smArg{i}"
        if kind in ("zigzag", "alt", "list", "price", "order"):
            actual.append(dict(zigzag="smZ", alt="smZ.toAltSeq", list="smZ.toAltSeq.items",
                               price=price, order="inferInstance")[kind])
        else:
            a = next(keys)
            if kind == "index":
                lines.append(f"let {name} : Nat := {a}")
            elif kind == "seg":
                lines.append(f"let {name} := smZ.toAltSeq.items[{a}]'(by decide)")
            elif kind == "center":
                b = next(keys)
                lines.append(f"let {name} := (Chan.Defs.Center.window? smZ.toAltSeq.items {a} {b}).get (by decide)")
            actual.append(name)
    assert next(keys, None) is None
    return "\n  ".join(lines), actual


def drop_imports(theorem):
    # 夹具只引用主线类型和定义，生成件不需要导入夹具自身。
    selected = () if theorem["module"] == DROP_SAMPLES else (theorem["module"],)
    return tuple(dict.fromkeys((*BASE_IMPORTS, *selected)))


def drop_witness(lean, theorem, row, model, slot, key, args, directory):
    lets, _ = drop_concrete(model, key, args)
    props = [f"({p})" for p in model["formulas"]]
    props[slot] = "¬ " + props[slot]
    props[-1] = "¬ " + props[-1]
    # 脱离扫描器重精化。实例构造、前提真值和结论为假均由内核复核。
    program = imports(drop_imports(theorem)) + f"""

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
set_option linter.unusedVariables false in
/-- {theorem['theorem']}，删除绑定 {row['premise']['index']} 的必要性见证。 -/
theorem dropWitness :
  {lets}
  {" ∧ ".join(props)} := by decide +kernel
"""
    lean.lean(program)
    suffix = "_".join(map(str, (*key, "a", *args)))
    path = Path("DropWitnesses") / f"{drop_stem(row)}_{suffix}.lean"
    (directory / path.parent).mkdir(exist_ok=True)
    (directory / path).write_text(program, encoding="utf-8")
    return dict(key=key, args=args, length=len(key)-1, file=path.as_posix())


def drop_search(lean, theorem, rows, span, timeout, directory):
    slots = [i for i, row in enumerate(rows) if row["reason"] == "proof_uses_premise"]
    if not slots:
        return None
    if theorem["shape"]:
        for slot in slots:
            drop_status(rows[slot], "unsupported", theorem["shape"])
        return dict(theorem=theorem["theorem"], seconds=0.0, timeout=False,
                    premises=[rows[s]["premise"]["index"] for s in slots], lengths=[], supported=False)
    records, timed_out, elapsed = drop_process(
        lean, "search", theorem["module"], theorem["theorem"], str(span[0]),
        ",".join(str(order_type_count(n)) for n in range(span[0], span[1]+1)),
        *map(str, slots), timeout=timeout,
    )
    error = next((r["error"] for r in records if "error" in r), None)
    model = next((r for r in records if "formulas" in r), None)
    lengths = [r for r in records if "length" in r]
    if model is not None and model["indices"] != [p["index"] for p in theorem["premises"]]:
        error, model, lengths = "shape_telescope", None, []
    hits, instances, max_len = {}, 0, None
    for i, record in enumerate(lengths):
        n = record["length"]
        if n != span[0]+i or record["shapes"] != order_type_count(n):
            raise ValueError(f"{theorem['theorem']}：实际序型数或顺序不符")
        instances += record["instances"]
        max_len = n
        for slot, (key, args) in record["hits"]:
            hits.setdefault(slot, (key, args, n, instances))
    if not (error or timed_out or (model and (max_len == span[1] or set(hits) == set(slots)))):
        raise ValueError(f"{theorem['theorem']}：搜索进程缺少完成记录")
    for slot in slots:
        row = rows[slot]
        bound, count = max_len, instances
        if slot in hits:
            key, args, bound, count = hits[slot]
        if model is not None or timed_out:
            row["searched"] = dict(space="zigzag", max_len=bound, instances=count)
        if slot in hits:
            try:
                row["witness"] = drop_witness(lean, theorem, row, model, slot, key, args, directory)
            except ValueError as e:
                drop_status(row, "unsupported", "witness_check")
                print(f"{theorem['theorem']} 前提 {row['premise']['index']}：{e}", file=sys.stderr)
            else:
                drop_status(row, "necessary", "counterexample", evidence="内核见证")
                row["_model"] = model
        elif error:
            code, _, context = error.splitlines()[0].partition(": ")
            reason = code if code in DROP_DETAIL else "evaluation"
            detail = DROP_DETAIL[reason] + (f"：{context}" if context and reason in {"shape_input", "decidable"} else "")
            drop_status(row, "unsupported", reason, detail=detail)
            if reason == "evaluation":
                print(f"{theorem['theorem']}：{error}", file=sys.stderr)
        elif timed_out:
            progress = f"已计完 {bound} 段，正在处理 {bound+1} 段" if bound is not None else f"尚未计完首个长度 {span[0]} 段"
            drop_status(row, "undecided", "timeout", detail=f"{timeout:g} 秒超时；{progress}")
        else:
            drop_status(row, "undecided", "exhausted")
    return dict(theorem=theorem["theorem"], seconds=round(elapsed, 3), timeout=timed_out,
                premises=[rows[s]["premise"]["index"] for s in slots],
                lengths=[{k: r[k] for k in ("length", "instances", "elapsed_ms")} for r in lengths],
                supported=model is not None)


def drop_module_source(theorem, row, raw, topic, lane, *, level_zero=False):
    name = drop_entry_stem(row) + ("_u0" if level_zero else "")
    levels = [] if level_zero else theorem["levels"]
    statement = raw["statementZero"] if level_zero else raw["statement"]
    level_note = " 宇宙取 0；该实例已足以否证原命题族。" if level_zero else ""
    ns = f"ChanLab.{lane}.{topic}"
    universes = "universe " + " ".join(levels) if levels else ""
    dependencies = drop_imports(theorem)
    if lane == "Refuted" and levels:
        dependencies += ("Mathlib.Order.Lattice",)
    program = "module\n\n" + imports(dependencies, public=True) + f"""
namespace {ns}

{universes}

@[expose] public section

/-- 加强 {theorem['theorem']}：删去第 {raw['index']} 号绑定 `{raw['name']}`（从 0 开始）。{level_note} -/
def {name} : Prop :=
  {statement}

end
"""
    if lane != "Open":
        program += "\npublic section\n\nset_option maxRecDepth 10000 in\nset_option maxHeartbeats 2000000 in\n"
        if lane == "Proved":
            program += f"theorem {name}_proved : {name} :=\n  {raw['proof']}\n"
        else:
            model, hit = row["_model"], row["witness"]
            level = levels[0] if levels else None
            if len(levels) > 1:
                raise ValueError(f"反例入库暂不支持多个宇宙参数：{theorem['theorem']}")
            target = f"{name}.{{{level}}}" if level else name
            lets, data = drop_concrete(model, hit["key"], hit["args"], level)
            by_index = dict(zip((i for i, _ in model["kinds"]), data))
            for i in model["indices"]:
                if i != raw["index"]:
                    by_index[i] = "by decide +kernel"
            args = " ".join(f"({by_index[i]})" for i in sorted(by_index))
            program += (f"theorem {name}_refuted : ¬ {target} := by\n  intro greater\n  {lets}\n"
                        f"  have impossible := @greater {args}\n"
                        "  exact (by decide +kernel : ¬ _) impossible\n")
        program += "\nend\n"
    return program + f"\nend {ns}\n", f"{ns}.{name}"


def drop_emit(lean, pairs, topic, span):
    if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", topic):
        raise ValueError("主题须为单个 ASCII Lean 模块名")
    ledger = lean.root / "ledger.jsonl"
    old = ledger.read_bytes()
    known = {item["name"]: item for item in map(json.loads, old.splitlines()) if item}
    lanes = {"redundant": "Proved", "necessary": "Refuted", "undecided": "Open"}
    candidates = []
    for theorem, raw, row in pairs:
        if row.get("via"):
            row["emit_detail"] = "跳过空传前提：加强证明须引用同组已去掉前提的版本"
            continue
        lane = lanes.get(row["status"])
        if not lane or not raw["statement"] or row["reason"] == "proof_uses_premise":
            continue
        level_zero = lane == "Refuted" and len(theorem["levels"]) > 1
        while True:
            program, name = drop_module_source(theorem, row, raw, topic, lane, level_zero=level_zero)
            try:
                lean.lean(program)
                break
            except ValueError as e:
                if lane == "Refuted" and not level_zero and theorem["levels"]:
                    # 任意宇宙的 ULift 实例可能不能归约；原陈述在宇宙 0 已有内核见证。
                    level_zero = True
                    continue
                print(f"{name}：{e}", file=sys.stderr)
                if lane == "Proved":
                    drop_status(row, "undecided", "proof_export")
                    row.pop("via")
                    row.pop("group")
                    lane = "Open"
                elif lane == "Open":
                    drop_status(row, "unsupported", "statement_export")
                    break
                else:
                    row["emit_detail"] = "独立见证有效，但无法重精化加强陈述的否定证明"
                    break
        if row["status"] == "unsupported" or "emit_detail" in row:
            continue
        if level_zero:
            row["emit_universe"] = 0
        path = lean.root / "ChanLab" / lane / topic / (name.rsplit(".", 1)[-1] + ".lean")
        span_text = ""
        if row["status"] == "necessary":
            span_text = f"zigzag 见证在 {row['witness']['length']} 段"
        elif row["searched"] is not None:
            n = row["searched"]["max_len"]
            if n is None:
                span_text = "zigzag 未完成任何长度"
            else:
                span_text = (f"zigzag 至 {n} 段无反例" if span[0] == 1
                             else f"zigzag {span[0]}..{n} 段无反例")
        if row["reason"] == "timeout":
            span_text += "；搜索超时"
        scope = "入库陈述取宇宙 0，此实例否证原命题族。" if level_zero else ""
        entry = dict(name=name, topic=topic, source="#2634 去前提", search_bound=span_text,
                     note=f"删除 {theorem['theorem']} 的第 {raw['index']} 号绑定（从 0 开始）。{row['detail']}。{scope}")
        candidates.append((path, program, entry))
    if not candidates:
        return 0
    new = []
    for path, source, entry in candidates:
        if any((lean.root / "ChanLab" / lane / topic / path.name).exists()
               for lane in lanes.values() if lane != path.parent.parent.name):
            raise ValueError(f"同一条目已在另一个区；请先迁移其源码和台账：{path.name}")
        if path.exists():
            if path.read_text(encoding="utf-8") != source or any(
                known.get(entry["name"], {}).get(k) != v for k, v in entry.items()
            ):
                raise ValueError(f"同名条目已存在且内容不同：{path}")
        elif entry["name"] in known:
            raise ValueError(f"台账中已有同名条目：{entry['name']}")
        else:
            new.append((path, source, entry))
    if not new:
        return len(candidates)
    written = []
    try:
        for path, source, _ in new:
            path.parent.mkdir(parents=True, exist_ok=True)
            with path.open("x", encoding="utf-8") as sink:
                written.append(path)
                sink.write(source)
        with ledger.open("a", encoding="utf-8") as sink:
            for _, _, entry in new:
                sink.write(packed(entry) + "\n")
        print(lean.run(sys.executable, "-I", "tools/lab.py", "admit"), end="")
    except BaseException:
        ledger.write_bytes(old)
        for path in written:
            path.unlink()
        raise
    return len(candidates)


def drop(lean, include, wanted, span, timeout, out, topic=None, timings=None, *, selection=None):
    modules = drop_modules(lean, include)
    base = lean.main_commit()
    out.parent.mkdir(parents=True, exist_ok=True)
    # 甲步读的是这些精确模块的预编译证明体，不靠源码文字推断。
    lean.build(DROP_TOOL, *modules)
    theorems, _, scan_seconds = drop_process(lean, "inventory", wanted or "", "yes" if topic else "no",
                                                "yes" if include else "no", *modules)
    redundancy = drop_redundancy(theorems)
    theorems = sorted((t for t in theorems if t["selected"] and (selection is None or selection(t))),
                      key=lambda t: t["theorem"])
    rows = [[drop_row(t, p, redundancy.get((t["theorem"], p["index"]))) for p in t["premises"]]
            for t in theorems]
    stats = []
    if include:
        with ThreadPoolExecutor(max_workers=4) as pool:
            stats = [s for s in pool.map(lambda a: drop_search(lean, *a, span, timeout, out.parent),
                                        zip(theorems, rows)) if s is not None]
    pairs = [(t, p, row) for t, rs in zip(theorems, rows) for p, row in zip(t["premises"], rs)]
    emitted = drop_emit(lean, pairs, topic, span) if topic else 0
    counts = Counter(row["status"] for _, _, row in pairs)
    forwarded = sum(bool(row.get("via")) for _, _, row in pairs)
    header = dict(main_commit=base, space="zigzag" if include else None, lengths=list(span) if include else None,
                  exhaustive=bool(include) and not any(s["timeout"] for s in stats),
                  exhaustive_scope="仅已支持的有限折线空间；见证只计至首个命中长度" if include else None,
                  counts=dict({s: counts[s] for s in ("redundant", "necessary", "undecided", "unsupported")},
                              redundant_direct=counts["redundant"] - forwarded, redundant_forwarded=forwarded),
                  theorems=dict(public=sum(not t["private"] for t in theorems),
                                private=sum(t["private"] for t in theorems),
                                proof_unavailable=sum(not t["proof_available"] for t in theorems),
                                without_premises=sum(not t["premises"] for t in theorems)),
                  search=dict(attempted_theorems=len(stats), attempted_premises=sum(len(s["premises"]) for s in stats),
                              supported_theorems=sum(s["supported"] for s in stats),
                              supported_premises=sum(len(s["premises"]) for s in stats if s["supported"])),
                  emitted=emitted)
    for _, _, row in pairs:
        row.pop("_model", None)
    with tempfile.NamedTemporaryFile(dir=out.parent, prefix=".drop-", delete=False, mode="w", encoding="utf-8") as sink:
        tmp = Path(sink.name)
        try:
            for line in (header, *(row for _, _, row in pairs)):
                sink.write(packed(line) + "\n")
            sink.close()
            tmp.replace(out)
        finally:
            tmp.unlink(missing_ok=True)
    if timings is not None:
        put_json(dict(inventory_seconds=round(scan_seconds, 3), searches=stats), timings)
    return header

def mining_module():
    # -I 不把脚本目录放进 sys.path；只从随工具分发的源码加载。
    import importlib.util
    spec = importlib.util.spec_from_file_location("sm_mine", LAB / "tools" / "sm_mine.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def _local_mask_source(columns, *, use_memo=False):
    """生成对象表位图求值代码。只对声明 `memo` 的属性：同位置重复的塔首元经 let 共享；
    大长度按（位置，窗口稠密序型）缓存，所依据的是三条规则 `walkRow`、`confirmedRow` 与默认九段 `widerConfirmedRow` 的保序不变。"""
    # memo 属性已在 load_local 按白名单校验：塔首元之外没有任何绑定，窗口不超过 14。
    tower_head = mining_module().TOWER_HEAD
    hits = Counter()
    spans = {}
    for c in columns:
        if not c.get("memo"):
            continue
        for m in tower_head.finditer(c["prop"]):
            expr = m.group(0)
            hits[expr] += 1
            spans[expr] = int(m.group(1))
    min_hits = 1 if use_memo else 2
    shared = [(expr, f"smShared{idx}", spans[expr]) for idx, (expr, cnt) in enumerate(hits.items()) if cnt >= min_hits]
    if not shared:
        defs = "".join(
            f"def localCell{i} (xs : Segs) (i : Nat) : Bool :=\n"
            f"  letI : Decidable ({c['prop']}) := by first | infer_instance | split <;> infer_instance\n"
            f"  decide ({c['prop']})\n\n"
            for i, c in enumerate(columns)
        )
        cells = ", ".join(f"({c['span'][1]}, localCell{i})" for i, c in enumerate(columns))
        return defs + f"def localCells : Array (Nat × (Segs → Nat → Bool)) := #[{cells}]\n", "cells"
    if not use_memo:
        lines = ["def localMask (n : Nat) (xs : Segs) (i : Nat) : Nat :="]
        for expr, var, w in shared:
            lines.append(f"  let {var} : Option Nat := if i + {w} ≤ n then {expr} else none")
        lines.append("  let acc : Nat := 0")
        for c in columns:
            prop = c["prop"]
            if c.get("memo"):
                for expr, var, _ in shared:
                    prop = prop.replace(expr, var)
            hi = c["span"][1]
            lines.append(
                f"  let acc := (acc <<< 1) ||| (if i + {hi} ≤ n then "
                f"(letI : Decidable ({prop}) := (by first | infer_instance | split <;> infer_instance); "
                f"if decide ({prop}) then 1 else 0) else 0)"
            )
        lines.append("  acc\n")
        return "\n".join(lines), "mask"
    lines = ["def makeLocalMaskIO : IO (Array Nat → Nat → Segs → Nat → IO Nat) := do"]
    for _, var, _ in shared:
        lines.append(f"  let {var}Cache ← IO.mkRef ({{}} : Std.HashMap (Nat × Nat) (Option Nat))")
    lines.append("  return fun key n xs i => do")
    for expr, var, w in shared:
        lines.append(
            f"    let {var} : Option Nat ← if i + {w} ≤ n then "
            f"memoTower {var}Cache (i, denseSliceCode key i {w}) (fun _ => {expr}) else pure none"
        )
    lines.append("    let acc : Nat := 0")
    for c in columns:
        prop = c["prop"]
        if c.get("memo"):
            for expr, var, _ in shared:
                prop = prop.replace(expr, var)
        hi = c["span"][1]
        lines.append(
            f"    let acc := (acc <<< 1) ||| (if i + {hi} ≤ n then "
            f"(letI : Decidable ({prop}) := (by first | infer_instance | split <;> infer_instance); "
            f"if decide ({prop}) then 1 else 0) else 0)"
        )
    lines.append("    return acc\n")
    return "\n".join(lines), "io"


def object_table(lean, modules, columns, counts, path):
    header = (
        lean_start(modules)
        + "set_option linter.unusedTactic false\nset_option linter.unreachableTactic false\n"
    )
    large = [n for n in counts if n >= 7]
    eval_src, mode = _local_mask_source(columns, use_memo=bool(large))
    names = ", ".join(packed(c["backed_by"]) for c in columns)
    backing_cmd = f"""run_cmd
  let env ← getEnv
  let names : List String := [{names}]
  liftM (IO.println (toJson (names.map fun name =>
    match env.find? name.toName with
    | some (.thmInfo _) => true
    | _ => false)).compress)
"""
    if not large:
        body = "".join(
            (f"  writeLocalMaskRows {n} {count} localMask\n" if mode == "mask"
             else f"  writeLocalRows {n} {count} localCells\n")
            for n, count in counts.items()
        )
        src = header + eval_src + backing_cmd + f"def main : IO Unit := do\n{body}"
        with path.open("w+b") as output:
            lean.lean(src, execute=True, output=output)
            output.seek(0)
            backing = json.loads(output.readline())
    else:
        # 大长度按首价位分至多 4 片并行跑，按字典序拼回，与单进程逐字节相同。
        if mode == "cells":
            eval_src += (
                "\ndef localMask (n : Nat) (xs : Segs) (i : Nat) : Nat :=\n"
                "  localCells.foldl (init := (0 : Nat)) fun acc (hi, cell) =>\n"
                "    (acc <<< 1) ||| (if i + hi ≤ n && cell xs i then 1 else 0)\n"
            )
        small = [(n, c) for n, c in counts.items() if n < 7]
        init_line = "  let localMask ← makeLocalMaskIO\n" if mode == "io" else ""
        rows_fn = "writeLocalMaskRowsIO" if mode == "io" else "writeLocalMaskRows"
        range_fn = "writeLocalMaskRangeIO" if mode == "io" else "writeLocalMaskRange"
        tasks = []
        if small:
            body = init_line + "".join(f"  {rows_fn} {n} {c} localMask\n" for n, c in small)
            tasks.append(("small", True, body))
        for n in large:
            total_first = n + 1
            workers = min(4, total_first)
            for w in range(workers):
                lo_a = (w * total_first) // workers
                hi_a = ((w + 1) * total_first) // workers
                if lo_a < hi_a:
                    body = init_line + f"  {range_fn} {n} {lo_a} {hi_a} localMask\n"
                    tasks.append((f"n{n}_{w}", not tasks, body))
        with tempfile.TemporaryDirectory(prefix=".shard-", dir=path.parent) as sdir:
            sroot = Path(sdir)

            def run_shard(item):
                tag, emit_back, body = item
                shard_path = sroot / f"{tag}.tsv"
                src = header + eval_src + (backing_cmd if emit_back else "") + f"def main : IO Unit := do\n{body}"
                with shard_path.open("w+b") as sink:
                    lean.lean(src, execute=True, output=sink)
                return shard_path, emit_back

            with ThreadPoolExecutor(max_workers=4) as pool:
                parts = list(pool.map(run_shard, tasks))
            backing = None
            with path.open("wb") as merged:
                for shard_path, emit_back in parts:
                    with shard_path.open("rb") as src_f:
                        if emit_back:
                            first_line = src_f.readline()
                            backing = json.loads(first_line)
                            merged.write(first_line)
                        shutil.copyfileobj(src_f, merged)
        if backing is None:
            raise ValueError("未能读取对象表背书核对行")
    for col, flag in zip(columns, backing, strict=True):
        col["backed"] = flag


DEFAULT_PROBE_MS = (20_000, 20_000, 20_000, 60_000)


def mine(lean, span, local, max_premises, min_support, out, *, raw=False, probe_ms=DEFAULT_PROBE_MS, extra=()):
    mod = mining_module()
    locals_ = (local,) if isinstance(local, (str, Path)) else tuple(local)
    columns = mod.load_local(locals_)
    for c in columns:
        if c["backed_by"]:
            qname(c["backed_by"])
    extra = tuple(dict.fromkeys(map(module_name, extra)))
    base = lean.main_commit()
    modules = lean.imports((*BACKING_IMPORTS, "Chan.Proofs.SameLevelSearchLead", "ChanLabTools.MineProbe", *extra))
    counts = {n: order_type_count(n) for n in range(span[0], span[1]+1)}
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    table = out / "objects.tsv"
    start = time.monotonic()
    with tempfile.TemporaryDirectory(prefix=".mine-", dir=out) as scratch:
        tmp = Path(scratch) / table.name
        object_table(lean, modules, columns, counts, tmp)
        patterns = mod.read_objects(tmp, counts, len(columns))
        tmp.replace(table)
    build_seconds = time.monotonic() - start
    start = time.monotonic()
    mining = mod.Mining(columns, patterns)
    qualified, always = mining.qualify(max_premises, min_support)
    rows = mining.display(qualified)
    if raw:
        statements_rows = rows
    else:
        classes, statements_rows, canonical = mod.Reduction(mining, qualified).reduce(rows, min_support)
        put_json(classes, out / "classes.json")
        for row in rows:
            row.update(exact_theorems=[], probe=None, probe_timeouts=[], trivial=False)
    mining_seconds = time.monotonic() - start
    put_json(always, out / "always.json")
    cand_imports = tuple(dict.fromkeys((*BACKING_IMPORTS, "Chan.Proofs.SameLevelSearchLead", *extra)))
    candidate_program = imports(cand_imports) + (
        "\nopen Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Level\n"
        "set_option autoImplicit false\nuniverse u\n\n")
    statements = candidate_program + "\n\n".join(row["lean"] for row in statements_rows) + "\n"
    if raw:
        lean.lean(statements)
    (out / "Candidates.lean").write_text(statements, encoding="utf-8")
    start = time.monotonic()
    if raw:
        probe_candidates(lean, candidate_program, rows)
    else:
        probe_candidates(lean, candidate_program, statements_rows, probe_ms)
        with (out / "basis.jsonl").open("w", encoding="utf-8") as sink:
            for row in statements_rows:
                sink.write(packed(row) + "\n")
    proof_seconds = time.monotonic() - start
    with (out / "candidates.jsonl").open("w", encoding="utf-8") as sink:
        for row in rows:
            sink.write(packed(row) + "\n")
    summary = dict(main_commit=base, objects_by_length={n: n*c for n, c in counts.items()},
                   shapes_by_length=counts, attributes=len(columns), literals=2*len(columns),
                   backed_attributes=sum(c["backed"] for c in columns),
                   candidate_counts=dict(Counter(r["type"] for r in rows)), candidates=len(rows),
                   trivial=sum(r["trivial"] for r in statements_rows),
                   exact_mainline=sum(bool(r["exact_theorems"]) for r in statements_rows),
                   backed=sum(r["backed"] for r in rows), always=len(always),
                   table_bytes=table.stat().st_size, object_seconds=round(build_seconds, 3),
                   mining_seconds=round(mining_seconds, 3), probe_seconds=round(proof_seconds, 3))
    if not raw:
        basis_counts = Counter("equivalence" if r["kind"] == "equivalence"
                               else f"implication_{len(r['premises'])}" for r in statements_rows)
        summary.update(equivalence_classes=len(classes["classes"]) + len(classes["direction_alternation"]["classes"]),
                       canonical_implications=canonical,
                       canonical_rules=canonical + basis_counts["equivalence"],
                       basis=len(statements_rows),
                       basis_counts={k: basis_counts[k] for k in ("equivalence", "implication_1", "implication_2")},
                       probe_counts=dict(Counter(r["probe"] for r in statements_rows if r["probe"])),
                       probe_budgets_ms=dict(zip(("decide", "simp", "intro_simp_all", "exact?"), probe_ms)))
    put_json(summary, out / "summary.json")
    return summary


def probe_candidates(lean, program, rows, probe_ms=None):
    def classify(batch):
        src = "import ChanLabTools.MineProbe\n" + program
        if probe_ms:
            src += "set_option maxHeartbeats 0 in\nrun_cmd ChanLabTools.MineProbe.warmup\n\n"
        src += "\n\n".join(row["lean"] for row in batch) + "\n\n"
        entry = "classifyTimed" if probe_ms else "classify"
        limits = (" " + " ".join(map(str, probe_ms))) if probe_ms else ""
        src += "".join(f"run_cmd ChanLabTools.MineProbe.{entry} `{row['id']}{limits}\n" for row in batch)
        data = [json.loads(line) for line in lean.lean(src).splitlines()]
        for row, hit in zip(batch, data, strict=True):
            if row["id"] != hit.pop("id"):
                raise ValueError("探针结果与候选名称不符")
            hit["probe"] = hit["probe"] or None
            hit["trivial"] = hit["probe"] is not None
            row.update(hit)

    if probe_ms:
        classify(rows)
    else:
        with ThreadPoolExecutor(max_workers=4) as pool:
            list(pool.map(classify, (rows[i:i+64] for i in range(0, len(rows), 64))))


def require(ok, message):
    if not ok:
        raise ValueError(f"自测失败：{message}")
    print(f"小模型自测通过：{message}")


def reduction_selftest(mod):
    """同一张对象表核对代表星、变形合并、派生链和边界。"""
    columns = []
    names = "A B C E F G U D V W S T".split()
    for i in range(4):
        for name in names:
            dual = {"U": "D", "D": "U", "V": "W", "W": "V"}.get(name, name)
            columns.append(dict(id=f"{name}+{i}", dual=f"{dual}+{i}", prop="True", backed=True,
                                priority=names.index(name), span=[i, i+1]))

    # 相邻偏移轮换相位，不复制文字真值；两侧对偶各有实测支持。
    def local(i, j):
        a = (j // (4 ** i)) % 4
        x = (j * (i+1) + i) % 7
        y = (j // (3+i)) % 3
        z = (j // (7+i)) % 3
        v = (j // (5+i)) % 5
        truth = set("CBA"[:a]) | (set("EFG") if x < 3 else set())
        truth |= set(("V", "UV", "")[y] + ("W", "DW", "")[z])
        if v in (0, 1):
            truth.add("S")
        if v == 0 or (i == 3 and v in (1, 2)):
            truth.add("T")
        return truth

    values = [sum(1 << (len(columns)-1-k) for k, col in enumerate(columns)
                  if col["id"].split("+")[0] in local(k//len(names), j)) for j in range(256)]
    patterns = {n: Counter((n, value) for value in values) for n in (5, 6)}
    miner = mod.Mining(columns, patterns)
    # 只把待验的成立规则送入规范形，等价类仍遍历整张对象表。
    selected = ([("A", "B", i) for i in range(4)]
                + [("B", "C", 0), ("A", "C", 0), ("U", "V", 0), ("D", "W", 0), ("S", "T", 3)])
    qualified = {}
    raw = []
    for a, b, i in selected:
        p, y = (miner.index[f"{a}+{i}"],), miner.index[f"{b}+{i}"]
        counts = miner.evaluate(p, y)
        if not counts or len(counts) != 2 or min(counts.values()) <= 0:
            raise ValueError("自测表缺少指定的成立规则")
        qualified[p, y] = counts
        raw.append(miner.render(p, y, "implication", counts))
    reducer = mod.Reduction(miner, qualified)
    classes, basis, _ = reducer.reduce(raw, 4)
    by_id = {r["id"]: r for r in basis}
    eq = [r for r in basis if r["kind"] == "equivalence" and r["premises"] == ["E+0"]]
    require(any(c["members"] == ["E+0", "F+0", "G+0"] for c in classes["classes"])
            and {r["conclusion"] for r in eq} == {"F+0", "G+0"},
            "约简三成员等价类只出两条等价式")
    require(len({r["canonical_id"] for r in raw[:4]}) == 1 and by_id[raw[0]["canonical_id"]]["merged"] == 4,
            "约简四个平移副本共享一条规范形")
    require(raw[6]["canonical_id"] == raw[7]["canonical_id"] and by_id[raw[6]["canonical_id"]]["merged"] == 2,
            "约简上下对偶只出一条")
    require(raw[5]["canonical_id"] not in by_id
            and set(raw[5]["derived_from"]) == {raw[0]["canonical_id"], raw[4]["canonical_id"]},
            "约简推理删除传递蕴含并指向两条前提规则")
    require(miner.evaluate((miner.index["S+0"],), miner.index["T+0"]) is None
            and by_id[raw[-1]["canonical_id"]]["shift_only"],
            "约简不合并有反例的平移，原偏移仍在")


def constant_literals_selftest(mod):
    """手造两个恒真文字和一个恒假文字，核对常值文字仅入 always 且不进等价类与基。"""
    names = ("T1", "T2", "F1", "A", "B", "C")
    columns = [
        dict(id=name, prop="True", backed=True, span=[0, 2 if name == "T2" else 1])
        for name in names
    ]

    def bits(active):
        return sum(1 << (len(names) - 1 - k) for k, name in enumerate(names) if name in active)

    # T1、T2 恒真，F1 恒假（!F1 恒真）；仅 A -> B 成立，A/B/C 互不等价，C 不推出 B。
    # 在剩余段数为 1 时 T2 越界，仅 T1/F1/A/B/C 适用；其余行 T2 适用且恒真。
    patterns = {
        5: Counter({
            (5, bits({"T1", "T2", "A", "B"})): 4,
            (5, bits({"T1", "T2", "A", "B", "C"})): 4,
            (5, bits({"T1", "T2", "B"})): 4,
            (5, bits({"T1", "T2", "B", "C"})): 4,
            (5, bits({"T1", "T2", "C"})): 4,
            (5, bits({"T1", "T2"})): 4,
            (1, bits({"T1", "C"})): 4,
        }),
        6: Counter({
            (6, bits({"T1", "T2", "A", "B"})): 4,
            (6, bits({"T1", "T2", "A", "B", "C"})): 4,
            (6, bits({"T1", "T2", "B"})): 4,
            (6, bits({"T1", "T2", "B", "C"})): 4,
            (6, bits({"T1", "T2", "C"})): 4,
            (6, bits({"T1", "T2"})): 4,
        }),
    }
    mining = mod.Mining(columns, patterns)
    qualified, always = mining.qualify(2, 4)
    rows = mining.display(qualified)
    classes, basis, _ = mod.Reduction(mining, qualified).reduce(rows, 4)

    always_lits = [r["literal"] for r in always]
    const_all = {"T1", "!T1", "T2", "!T2", "F1", "!F1"}
    class_lits = {
        lit
        for group in (*classes["classes"], *classes["direction_alternation"]["classes"])
        for lit in group["members"]
    }
    basis_lits = {lit for r in basis for lit in (*r["premises"], r["conclusion"])}
    basis_pairs = {(tuple(r["premises"]), r["conclusion"]) for r in basis}
    require(
        set(always_lits) == {"T1", "T2", "!F1"} and len(always_lits) == 3,
        "常值文字仅将恒真项与恒假项之否定不重复列入 always.json",
    )
    require(
        not (class_lits & const_all) and not (basis_lits & const_all),
        "常值文字不出现在 classes.json 与 basis.jsonl 中",
    )
    require(
        basis_pairs <= {(("A",), "B"), (("!B",), "!A")} and len(basis_pairs) == 1,
        "排除常值文字后仍保留非平凡蕴含",
    )

    # 直接向约简喂入含恒假前件和含恒真前件的规则，核对恒假空真丢掉、恒真删去再判。
    idx = mining.index
    injected_q = dict(qualified)
    injected_rows = [
        mining.render((idx["F1"],), idx["B"], "implication", {5: 4, 6: 4}),
        mining.render((idx["F1"], idx["C"]), idx["B"], "implication", {5: 4, 6: 4}),
        mining.render((idx["T2"], idx["C"]), idx["B"], "implication", {5: 4, 6: 4}),
        mining.render((idx["T1"], idx["A"]), idx["B"], "implication", {5: 4, 6: 4}),
    ]
    injected_q[(idx["F1"],), idx["B"]] = {5: 4, 6: 4}
    injected_q[(idx["F1"], idx["C"]), idx["B"]] = {5: 4, 6: 4}
    injected_q[(idx["T2"], idx["C"]), idx["B"]] = {5: 4, 6: 4}
    injected_q[(idx["T1"], idx["A"]), idx["B"]] = {5: 4, 6: 4}
    _, injected_basis, _ = mod.Reduction(mining, injected_q).reduce(injected_rows, 4)
    injected_pairs = {(tuple(r["premises"]), r["conclusion"]) for r in injected_basis}
    require(
        injected_pairs <= {(("A",), "B"), (("!B",), "!A")} and len(injected_pairs) == 1
        and not any(lit in const_all for r in injected_basis for lit in (*r["premises"], r["conclusion"])),
        "约简丢弃含恒假前件的空真规则，并将恒真前件删去后重判",
    )


def unqualified_constant_selftest(mod):
    """只在一种长度上适用的常值文字照样写进 always.json，qualified 为假，不进等价类与基。"""
    names = ("L6", "A", "B", "C")
    columns = [dict(id=name, prop="True", backed=True, span=[0, 6 if name == "L6" else 1]) for name in names]

    def bits(active):
        return sum(1 << (len(names) - 1 - k) for k, name in enumerate(names) if name in active)

    # L6 的窗口只容得下 6 段折线的起点，在那里恒假；A -> B 在两种长度上成立。
    shapes = ({"A", "B"}, {"A", "B", "C"}, {"B"}, {"B", "C"}, {"C"}, set())
    patterns = {n: Counter({(n, bits(shape)): 4 for shape in shapes}) for n in (5, 6)}
    mining = mod.Mining(columns, patterns)
    qualified, always = mining.qualify(2, 4)
    rows = mining.display(qualified)
    classes, basis, _ = mod.Reduction(mining, qualified).reduce(rows, 4)
    with tempfile.TemporaryDirectory(prefix="sm-always-") as tmp:
        path = Path(tmp) / "always.json"
        put_json(always, path)
        written = {r["literal"]: r for r in json.loads(path.read_text(encoding="utf-8"))}
    class_lits = {
        lit
        for group in (*classes["classes"], *classes["direction_alternation"]["classes"])
        for lit in group["members"]
    }
    basis_lits = {lit for r in basis for lit in (*r["premises"], r["conclusion"])}
    row = written.get("!L6", {})
    require(
        set(written) == {"!L6"} and row.get("qualified") is False
        and row.get("support") == 24 and row.get("support_by_length") == {"5": 0, "6": 24}
        and not ({"L6", "!L6"} & (class_lits | basis_lits))
        and len(basis) == 1
        and {(tuple(r["premises"]), r["conclusion"]) for r in basis} <= {(("A",), "B"), (("!B",), "!A")},
        "单一长度适用的常值文字列入 always.json 且 qualified 为假，不进 classes.json 与 basis.jsonl",
    )


def mine_selftest(lean, d):
    mod = mining_module()
    reduction_selftest(mod)
    constant_literals_selftest(mod)
    unqualified_constant_selftest(mod)
    names = ("A", "B", "C", "E", "F", "G", "R", "U")
    columns = [dict(id=name, prop="True", backed=True, span=[0, 4 if name == "G" else 1]) for name in names]

    def bits(letters):
        return sum(1 << (len(names)-1-k) for k, name in enumerate(names) if name in letters)

    # A ⊆ B ⊆ C，E 和 F 同真值；U 恒真。G 只在 4 段适用。
    rows = ((4, "ABCUG"), (4, "BCUEF"), (4, "CU"), (4, "U"), (1, "RUCEFG"))
    patterns = {n: Counter({(n, bits(letters)): w for w, letters in rows}) for n in (3, 4)}
    mining = mod.Mining(columns, patterns)
    found, always = mining.find(2, 4)
    relations = {(tuple(r["premises"]), r["conclusion"], r["type"]) for r in found}
    check = lambda p, y: mining.evaluate(tuple(mining.index[x] for x in p), mining.index[y])
    require(sum(check(("A", "!B"), "U").values()) == 0
            and not any(p in (("!B", "A"), ("!A", "A")) for p, _, _ in relations),
            "挖掘排除空真前件和矛盾前件")
    require(check(("R",), "C") == {3: 1, 4: 1}
            and not any(p == ("R",) and y == "C" for p, y, _ in relations)
            and check(("G",), "C") == {3: 0, 4: 5}
            and not any(p == ("G",) for p, _, _ in relations),
            "挖掘排除支持不足或只支持一个长度，不把越界记为否定")
    require(check(("A", "B"), "C") == {3: 4, 4: 4}
            and (("A", "B"), "C", "implication") not in relations
            and not any(y == "U" for _, y, _ in relations) and any(r["literal"] == "U" for r in always),
            "挖掘排除非极小前件，恒真后件独列")
    require((("B",), "C", "implication") in relations
            and (("!C",), "!B", "implication") not in relations
            and (("E",), "F", "equivalence") in relations
            and not any(p in (("!E",), ("!F",)) and y in ("!E", "!F") for p, y, _ in relations),
            "挖掘保留非平凡蕴含、逆否去重、等价合并")

    # 核对长度 3..5 的实际候选，等价可以任一方向呈现。
    def normalized(r):
        p, y, kind = tuple(r["premises"]), r["conclusion"], r["type"]
        return (tuple(sorted((*p, y))) if kind == "equivalence"
                else tuple(sorted((*p, y[1:] if y.startswith("!") else "!" + y))))
    a, b = d / "mine-a", d / "mine-b"
    mine(lean, (3, 5), LOCAL, 2, 20, a, probe_ms=(100, 100, 100, 200))
    mine(lean, (3, 5), LOCAL, 2, 20, b, probe_ms=(100, 100, 100, 200))
    left, right = (path.joinpath("candidates.jsonl").read_bytes().splitlines() for path in (a, b))
    require(left == right, "真实候选和约简路径逐字节一致")
    comparable = {normalized(json.loads(row)) for row in left}
    require({("EndOverlap+0", "Triple+0"), ("Seed+0", "Window3+0"),
             ("!Seed+0", "!Seed+1")} <= comparable, "真实出题找回三条校准规律")
    probes = [json.loads(line) for line in (a / "basis.jsonl").read_text().splitlines()]
    require(bool(probes) and all(r["probe_ms"] for r in probes), "真实基声明经过同进程类型检查和实测探针")
    real_always_rows = json.loads((a / "always.json").read_text())
    require(all(type(r.get("qualified")) is bool for r in real_always_rows),
            "真实 3..5 挖掘的 always.json 每条带布尔 qualified")
    real_always = {r["literal"] for r in real_always_rows}
    real_consts = real_always | {mod.opposite(lit) for lit in real_always}
    real_classes = json.loads((a / "classes.json").read_text())
    real_class_lits = {
        lit
        for group in (*real_classes["classes"], *real_classes["direction_alternation"]["classes"])
        for lit in group["members"]
    }
    real_basis_lits = {lit for r in probes for lit in (*r["premises"], r["conclusion"])}
    require(bool(real_always) and not (real_class_lits & real_consts) and not (real_basis_lits & real_consts),
            "真实 3..5 挖掘的常值文字均不出现在 classes.json 与 basis.jsonl 中")
    baseline_header = imports((*BACKING_IMPORTS, "Chan.Proofs.SameLevelSearchLead")) + (
        "\nopen Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Level\n"
        "set_option autoImplicit false\nuniverse u\n\n")
    require(
        (a / "objects.tsv").read_bytes() == (b / "objects.tsv").read_bytes()
        and (a / "always.json").read_bytes() == (b / "always.json").read_bytes()
        and (a / "classes.json").read_bytes() == (b / "classes.json").read_bytes()
        and (a / "Candidates.lean").read_bytes() == (b / "Candidates.lean").read_bytes()
        and (a / "Candidates.lean").read_text(encoding="utf-8").startswith(baseline_header),
        "不传新选项时输出逐字节一致且 Candidates.lean 保持基线文件头",
    )
    c_cli = d / "mine-cli-default"
    lean.run(
        sys.executable, "-I", str(LAB / "tools" / "sm.py"), "mine",
        "--len", "3..5", "--out", str(c_cli),
        "--decide-seconds", "0.1", "--simp-seconds", "0.1", "--intro-seconds", "0.1", "--exact-seconds", "0.2",
    )
    strip_probe = lambda p: [
        {k: v for k, v in json.loads(line).items()
         if k not in ("probe_ms", "probe_timeouts", "probe", "trivial", "exact_theorems")}
        for line in p.read_text(encoding="utf-8").splitlines()
    ]
    require(
        all((a / fn).read_bytes() == (c_cli / fn).read_bytes()
            for fn in ("objects.tsv", "always.json", "classes.json", "Candidates.lean", "candidates.jsonl"))
        and strip_probe(a / "basis.jsonl") == strip_probe(c_cli / "basis.jsonl"),
        "命令行不传 --import 与 --local 时对象表、基与 Candidates.lean 与默认基线逐字节一致",
    )
    tower_selftest(lean, mod, d)


def tower_selftest(lean, mod, d):
    """核对 --import、重复 --local 正反例、Type 0 宇宙陈述以及塔属性与 TowerEval 对齐。"""
    # 反例 1：重复 --local 含重名属性报错（同文件重复及跨文件重名）。
    dup_err = ""
    try:
        mine(lean, (3, 4), (LOCAL, LOCAL), 2, 20, d / "mine-dup-same", probe_ms=(100, 100, 100, 200))
    except ValueError as err:
        dup_err = str(err)
    dup_file = d / "dup-local.json"
    dup_file.write_text(packed([json.loads(LOCAL.read_bytes())[0]]), encoding="utf-8")
    dup_err2 = ""
    try:
        mine(lean, (3, 4), (LOCAL, dup_file), 2, 20, d / "mine-dup-cross", probe_ms=(100, 100, 100, 200))
    except ValueError as err:
        dup_err2 = str(err)
    require("重复" in dup_err and "重复" in dup_err2, "重复 --local 遇重名属性报错")

    # 反例 2：--import 指定缺失模块报错。
    missing_err = ""
    try:
        mine(lean, (3, 4), (LOCAL,), 2, 20, d / "mine-missing-mod",
             probe_ms=(100, 100, 100, 200), extra=("ChanLab.Proved.Tower.NoSuchModule",))
    except ValueError as err:
        missing_err = str(err)
    require(bool(missing_err), "--import 指定不存在模块时报错")

    # 正例 1：--import 研究库模块 + 重复 --local（local.json + tower.json）全列拼接与背书核验。
    mt = d / "mine-tower"
    summary = mine(lean, (3, 5), (LOCAL, TOWER), 2, 20, mt,
                   probe_ms=(100, 100, 100, 200), extra=(TOWER_BACKING,))
    local_cols = mod.load_local(LOCAL)
    tower_cols = mod.load_local(TOWER)
    cand_text = (mt / "Candidates.lean").read_text(encoding="utf-8")
    lean.lean(cand_text)
    require(
        summary["attributes"] == len(local_cols) + len(tower_cols)
        and summary["backed_attributes"] == sum(1 for c in local_cols if c["backed_by"]) + len(tower_cols)
        and f"import {TOWER_BACKING}\n" in cand_text,
        "--import 与重复 --local 拼接全部属性、核验研究库背书并通过 Candidates.lean 类型检查",
    )

    # 正例 2：含 Type 0（noCapRule）与 Type u 属性混合在 5..6 上生成候选，均通过类型检查与探针。
    by_id_loc = {c["id"]: c for c in json.loads(LOCAL.read_bytes())}
    by_id_tow = {c["id"]: c for c in json.loads(TOWER.read_bytes())}
    u0_loc = d / "u0-loc.json"
    u0_tow = d / "u0-tow.json"
    u0_loc.write_text(packed([by_id_loc[k] for k in ("Seed+0", "ExtendsWith+0", "Break4Up+0", "Break4Down+0")]),
                      encoding="utf-8")
    u0_tow.write_text(packed([by_id_tow[k] for k in ("CarryHasW4+0", "NoCapHasW5+0", "NoCapStableW5+0")]),
                      encoding="utf-8")
    mu0 = d / "mine-u0"
    mine(lean, (5, 6), (u0_loc, u0_tow), 2, 20, mu0,
         probe_ms=(100, 100, 100, 200), extra=(TOWER_BACKING,))
    u0_cand = (mu0 / "Candidates.lean").read_text(encoding="utf-8")
    lean.lean(u0_cand)
    u0_basis = [json.loads(line) for line in (mu0 / "basis.jsonl").read_text(encoding="utf-8").splitlines()]
    require(
        "∀ {P : Type}" in u0_cand and bool(u0_basis) and all(r["probe_ms"] for r in u0_basis),
        "noCapRule 对应的 Type 0 候选以 P : Type 渲染并通过类型检查与探针",
    )

    # 反例 3（#2687 验收）：只有声明 memo 的属性参与塔首元共享与缓存。内层重绑定 i 的未背书属性
    # 与同义的直接写法逐对象相同；声明 memo 的属性与不声明的同一写法逐对象相同。6 段走 let 共享，7 段走缓存。
    shadow_rows = [
        {"id": "ShadowNext+0", "lean": "fun xs i => decide ((fun i => ((ChanLab.Tower.walkRow noCapRule 0 "
         "((xs.drop i).take 5) [] 0).head?.isSome && (i == i))) (i+1) = true)", "span": [0, 6],
         "backed_by": "", "dual": "ShadowNext+0", "universe": 0, "note": "位置 i+1 起 5 段窗口有第一块，内层重绑定 i。"},
        {"id": "DirectNext+0", "lean": "fun xs i => decide ((ChanLab.Tower.walkRow noCapRule 0 "
         "(((xs.drop 1).drop i).take 5) [] 0).head?.isSome = true)", "span": [0, 6],
         "backed_by": "", "dual": "DirectNext+0", "universe": 0, "note": "同一命题的直接写法。"},
        by_id_tow["NoCapHasW5+0"],
        {**by_id_tow["NoCapHasW5+0"], "id": "NoCapHasW5Plain+0", "dual": "NoCapHasW5Plain+0", "memo": False},
    ]
    shadow = d / "shadow.json"
    shadow.write_text(packed(shadow_rows), encoding="utf-8")
    shadow_cols = mod.load_local(shadow)
    shadow_table = d / "shadow-objects.tsv"
    object_table(lean, lean.imports((*BACKING_IMPORTS, TOWER_BACKING)), shadow_cols,
                 {n: order_type_count(n) for n in (6, 7)}, shadow_table)
    width = len(shadow_cols)
    bit = {c["id"]: 1 << (width - 1 - k) for k, c in enumerate(shadow_cols)}
    checked = differ = 0
    with shadow_table.open(encoding="utf-8") as src:
        next(src)
        for line in src:
            size, _, masks = line.rstrip("\n").split("\t")
            for i, m in enumerate(map(int, masks.split())):
                if i + 6 <= int(size):
                    checked += 1
                    differ += (bool(m & bit["ShadowNext+0"]) != bool(m & bit["DirectNext+0"])
                               or bool(m & bit["NoCapHasW5+0"]) != bool(m & bit["NoCapHasW5Plain+0"]))
    require(checked > 0 and differ == 0, "未声明 memo 的属性不被共享或缓存，memo 与直接求值逐对象相同")
    # 第二轮验收的绕过：依赖箭头与 letI 重绑定 i、xs。memo 按白名单校验，这些写法在载入时就报错。
    # 第三轮验收的绕过：塔首元窗口大于 span 上界，载入时报错。
    head5 = "(ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 5) [] 0).head?.isSome = true"
    bypasses = [
        shadow_rows[0]["lean"],
        f"fun xs i => decide ((i : Fin 2) → {head5})",
        f"fun xs i => decide (letI i : Nat := i + 1; {head5})",
        f"fun xs i => decide (letI xs := xs.drop 1; {head5})",
    ]
    memo_errors = []
    bad_rows = [*({"lean": t} for t in bypasses), {"lean": shadow_rows[1]["lean"]},
                {"lean": f"fun xs i => decide ({head5})", "span": [0, 4]}]
    for k, change in enumerate(bad_rows):
        bad_file = d / f"bad-memo-{k}.json"
        bad_file.write_text(packed([{**shadow_rows[1], "id": "BadMemo+0", "dual": "BadMemo+0",
                                     **change, "memo": True}]), encoding="utf-8")
        try:
            mod.load_local(bad_file)
        except ValueError as err:
            memo_errors.append(str(err))
    require(len(memo_errors) == len(bad_rows)
            and all("只允许比较" in e for e in memo_errors[:len(bypasses)])
            and "没有可共享" in memo_errors[len(bypasses)] and "超出 span" in memo_errors[-1],
            "memo 属性须含塔首元，塔首元之外只许比较、字面量与逻辑连接，窗口不超过 span 上界")

    # 手算折线核对：objects.tsv 中 CarryHasW4+0 在位置 0 的取值与 ChanLabTools.TowerEval 打印一致。
    all_cols = [*local_cols, *tower_cols]
    carry4_idx = next(i for i, c in enumerate(all_cols) if c["id"] == "CarryHasW4+0")
    bit_pos = len(all_cols) - 1 - carry4_idx
    found_bits = {}
    targets = {"[0,2,1,4,3,5]", "[0,1,0,1,0,1]"}
    with (mt / "objects.tsv").open(encoding="utf-8") as src:
        next(src)
        for line in src:
            size, key, masks = line.rstrip("\n").split("\t")
            if size == "5" and key in targets:
                m0 = int(masks.split()[0])
                found_bits[key] = bool(m0 & (1 << bit_pos))
    eval_src = (
        "import ChanLabTools.TowerEval\n"
        "def main : IO Unit := do\n"
        "  ChanLabTools.TowerEval.printTower \"carry\" [0, 2, 1, 4, 3]\n"
        "  ChanLabTools.TowerEval.printTower \"carry\" [0, 1, 0, 1, 0]\n"
    )
    eval_out = lean.lean(eval_src, execute=True)
    require(
        found_bits == {"[0,2,1,4,3,5]": True, "[0,1,0,1,0,1]": False}
        and "L1: [0, 3]" in eval_out and "（空塔，0 层）" in eval_out,
        "手算折线上 CarryHasW4+0 的对象表取值与 ChanLabTools.TowerEval 打印一致",
    )

    # 新首元 widerConfirmedRow：memo 与非 memo 副本在长度 6、7 上对象表逐字节相同。
    wider_raw = json.loads(TOWER_WIDER.read_bytes())
    wider_memo_file = d / "wider-memo.json"
    wider_plain_file = d / "wider-plain.json"
    wider_subset = [r for r in wider_raw if r["id"] in ("WiderConfW4+0", "WiderConfW7+0", "WiderOnlyW7+0")]
    wider_memo_file.write_text(packed(wider_subset), encoding="utf-8")
    wider_plain_file.write_text(
        packed([{**r, "memo": False} for r in wider_subset]), encoding="utf-8"
    )
    wider_memo_cols = mod.load_local(wider_memo_file)
    wider_plain_cols = mod.load_local(wider_plain_file)
    wider_mods = lean.imports((*BACKING_IMPORTS, TOWER_BACKING, TOWER_WIDER_BACKING))
    for n_check in (6, 7):
        t_memo = d / f"wider-memo-n{n_check}.tsv"
        t_plain = d / f"wider-plain-n{n_check}.tsv"
        object_table(lean, wider_mods, wider_memo_cols, {n_check: order_type_count(n_check)}, t_memo)
        object_table(lean, wider_mods, wider_plain_cols, {n_check: order_type_count(n_check)}, t_plain)
        require(
            t_memo.read_bytes() == t_plain.read_bytes()
            and all(c["backed"] for c in wider_memo_cols),
            f"widerConfirmedRow 新首元在长度 {n_check} 上 memo 与非 memo 对象表逐字节相同且背书全绿",
        )
    # 新首元白名单同样拦截绑定绕过与超 span 窗口。
    wider_head = "(ChanLab.Tower.widerConfirmedRow 0 ((xs.drop i).take 5)).head?.isSome = true"
    for idx_b, (bad_lean, bad_span, want_msg) in enumerate((
        (f"fun xs i => decide (letI i : Nat := i + 1; {wider_head})", [0, 6], "只允许比较"),
        (f"fun xs i => decide ({wider_head})", [0, 4], "超出 span"),
    )):
        bf = d / f"bad-wider-memo-{idx_b}.json"
        bf.write_text(packed([{
            "id": "BadWiderMemo+0", "lean": bad_lean, "span": bad_span,
            "backed_by": TOWER_WIDER_BACKING + ".widerConfirmedRow_mapEmb",
            "dual": "BadWiderMemo+0", "memo": True, "note": "新首元 memo 校验反例。",
        }]), encoding="utf-8")
        bad_err = ""
        try:
            mod.load_local(bf)
        except ValueError as err:
            bad_err = str(err)
        require(want_msg in bad_err, f"widerConfirmedRow memo 校验拦截违规写法（{want_msg}）")

    # 新首元手算折线核对：WiderConfW4+0 在 4 段手算折线上的对象表取值与 #eval 打印一致。
    all_wider_cols = mod.load_local(TOWER_WIDER)
    wider_t4 = d / "wider-n4.tsv"
    object_table(lean, wider_mods, all_wider_cols, {4: order_type_count(4)}, wider_t4)
    w4_idx = next(i for i, c in enumerate(all_wider_cols) if c["id"] == "WiderConfW4+0")
    w4_bit = len(all_wider_cols) - 1 - w4_idx
    w4_found = {}
    w4_targets = {"[0,2,1,4,3]", "[0,1,0,1,0]"}
    with wider_t4.open(encoding="utf-8") as src:
        next(src)
        for line in src:
            size, key, masks = line.rstrip("\n").split("\t")
            if size == "4" and key in w4_targets:
                m0 = int(masks.split()[0])
                w4_found[key] = bool(m0 & (1 << w4_bit))
    wider_eval_src = (
        f"import {TOWER_WIDER_BACKING}\n"
        "import Chan.Proofs.CanonicalTowerExistence\n"
        "open ChanLab.Tower Chan.Proofs.CanonicalTower\n"
        "#eval widerConfirmedRow 0 (prices [0, 2, 1, 4, 3])\n"
        "#eval widerConfirmedRow 0 (prices [0, 1, 0, 1, 0])\n"
    )
    wider_eval_out = lean.lean(wider_eval_src)
    require(
        w4_found == {"[0,2,1,4,3]": True, "[0,1,0,1,0]": False}
        and all(c["backed"] for c in all_wider_cols)
        and "[3]" in wider_eval_out and "[]" in wider_eval_out,
        "手算折线上 WiderConfW4+0 的对象表取值与 #eval 打印一致",
    )

    # 分片失败诊断：长度 7 分片编译报错时，报出该分片的 Lean 原始诊断（不被读取错误覆盖）。
    shard_fail_file = d / "shard-fail-7.json"
    shard_fail_file.write_text(packed([{
        "id": "ShardFail7+0",
        "lean": "fun xs i => decide (smShardDiagSentinel7 xs i = true)",
        "span": [0, 7],
        "backed_by": "",
        "dual": "ShardFail7+0",
        "note": "仅在长度 7 分片自测触发 Lean 原始编译诊断。",
    }]), encoding="utf-8")
    shard_fail_cols = mod.load_local(shard_fail_file)
    shard_fail_err = ""
    try:
        object_table(lean, lean.imports(BACKING_IMPORTS), shard_fail_cols,
                     {7: order_type_count(7)}, d / "shard-fail-7.tsv")
    except ValueError as err:
        shard_fail_err = str(err)
    require(
        "smShardDiagSentinel7" in shard_fail_err and "Unknown identifier" in shard_fail_err,
        "长度 7 分片失败时报错包含 Lean 原始诊断",
    )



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
        full = write_table(lean, 3, VOCAB, d / "default-vocab.jsonl")
        require(all(c["backed"] for c in full["columns"]), "默认词汇表全部有主线定理背书")
        mine_selftest(lean, d)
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
        report = d / "drop.jsonl"
        drop(trial, (DROP_SAMPLES,), None, (1, 3), 120, report, "DropSelftest")
        header, *rows = map(json.loads, report.read_bytes().splitlines())
        by_short = {r["theorem"].rsplit(".", 1)[-1]: r for r in rows}
        require(by_short["unused"]["status"] == "redundant"
                and by_short["invisible"]["private"] and by_short["invisible"]["status"] == "redundant"
                and any(r["reason"] == "dependent_premise" for r in rows if r["theorem"].endswith(".dependent"))
                and sum(r["theorem"].endswith(".classBinder") for r in rows) == 1,
                "去前提识别私有定理与未用前提，保留依赖绑定，排除类型类")
        a, b, c, d_used = (by_short[n] for n in ("A", "B", "C", "D"))
        require(all(r["status"] == "redundant" and r["group"] == f"{a['theorem']}#{a['premise']['index']}"
                    for r in (a, b, c)) and a["via"] is None
                and all(row["via"] == [dict(callee=callee["theorem"],
                                            index=callee["premise"]["index"],
                                            premise=callee["premise"]["name"])]
                        and row["emit_detail"].startswith("跳过空传前提")
                        for row, callee in ((b, a), (c, b)))
                and d_used["status"] != "redundant"
                and by_short["rewritten"]["status"] != "redundant"
                and header["counts"]["redundant_forwarded"] == 2,
                "直接未用沿两层调用传播，空传不入库，有其他用法或先改写的前提不报空传")
        trial.build(DROP_SAMPLES + "Removed")
        require(True, "整组删参的对照夹具通过严格构建")
        focused = d / "drop-focused.jsonl"
        drop(trial, (DROP_SAMPLES,), c["theorem"], (1, 3), 120, focused)
        _, focused_row = map(json.loads, focused.read_bytes().splitlines())
        require(focused_row["group"] == a["group"] and focused_row["via"] == c["via"],
                "只输出 C 时仍沿所选模块的调用链判定")
        hit = by_short["essential"]["witness"]
        require(by_short["essential"]["status"] == "necessary" and hit["key"] == [0, 1]
                and hit["args"] == [1] and (d / hit["file"]).is_file(), "必要前提的最小见证通过内核")
        by_name = {r["premise"]["name"]: r["witness"]["args"] for r in rows if r["theorem"].endswith(".both")}
        require(by_name == {"hi": [1, 0], "hj": [0, 1]}, "必要性逐一保留其余前提")
        require(by_short["indirect"]["status"] == "undecided" and by_short["indirect"]["searched"]["max_len"] == 3
                and by_short["wrongShape"]["reason"] == "shape_price"
                and by_short["noDecision"]["reason"] == "decidable", "区分未决、形状不支持与实例不支持")
        require(header["emitted"] >= 3 and all(any((isolated / "ChanLab" / lane / "DropSelftest").glob("*.lean"))
                for lane in ("Proved", "Refuted", "Open")), "三种去前提条目在隔离包完成入库")
        admit = trial.run(sys.executable, "-I", "tools/lab.py", "admit", "--check")
        require("LAB GREEN OK" in admit, "隔离包去前提入库复查通过")
        plain = d / "drop-plain.jsonl"
        drop(trial, (DROP_SAMPLES,), None, (1, 3), 120, plain)
        original = plain.read_bytes()
        drop(trial, (DROP_SAMPLES,), None, (1, 3), 120, plain)
        require(plain.read_bytes() == original, "同一去前提输入逐字节一致")
        limited = d / "drop-timeout.jsonl"
        drop(trial, (DROP_SAMPLES,), f"{DROP_SAMPLES}.indirect", (1, 3), 0.001, limited)
        limited_header, limited_row = map(json.loads, limited.read_bytes().splitlines())
        require(not limited_header["exhaustive"] and limited_row["reason"] == "timeout"
                and limited_row["status"] == "undecided", "超时保留未决状态，不冒充穷举")
    return dict(selftest="通过")


def positive_seconds(text):
    value = float(text)
    if not 0 < value < float("inf"):
        raise argparse.ArgumentTypeError("超时秒数须为正有限数")
    return value


def main():
    parser = argparse.ArgumentParser(description="共端折线序型真值表、证伪、分离、去前提与出题")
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
    drop_parser = cmds.add_parser("drop", help="逐前提查证明是否使用，并在指定模块中搜必要性反例")
    drop_parser.add_argument("--module", action="append", default=[], dest="modules", metavar="模块")
    drop_parser.add_argument("--theorem", metavar="定理全名")
    drop_parser.add_argument("--len", type=bounds, default=(1, 7))
    drop_parser.add_argument("--timeout", type=positive_seconds, default=120.0, metavar="秒")
    drop_parser.add_argument("--out", type=Path, required=True)
    drop_parser.add_argument("--emit", metavar="主题")
    drop_parser.add_argument("--timings", type=Path, metavar="耗时文件")
    mining = cmds.add_parser("mine", help="从局部对象真值发掘 Lean 命题")
    mining.add_argument("--len", type=bounds, required=True)
    mining.add_argument("--local", action="append", type=Path, default=[],
                        help="局部属性文件，可重复并按顺序拼接")
    mining.add_argument("--import", action="append", default=[], dest="modules",
                        metavar="模块", help="显式指定要导入的 Lean 模块，可重复")
    mining.add_argument("--max-premises", type=length, default=2)
    mining.add_argument("--min-support", type=length, default=20)
    mining.add_argument("--out", type=Path, required=True)
    mining.add_argument("--raw", action="store_true", help="保留原出题和探针行为，不约简")
    for label, ms in zip(("decide", "simp", "intro", "exact"), DEFAULT_PROBE_MS):
        mining.add_argument(f"--{label}-seconds", type=positive_seconds, default=ms/1000, metavar="秒")
    cmds.add_parser("selftest", help="运行序型、谓词、见证、去前提、出题与入库夹具")
    args = parser.parse_args()

    try:
        lean = Lean()
        if args.cmd == "table":
            header = write_table(lean, args.len, args.vocab, args.out, args.modules)
            put_json(dict(out=str(args.out), row_count=header["row_count"], evidence=header["evidence"]))
        elif args.cmd == "drop":
            header = drop(lean, args.modules, args.theorem, args.len, args.timeout, args.out,
                          args.emit, args.timings)
            put_json(dict(out=str(args.out), counts=header["counts"]))
        elif args.cmd == "mine":
            locals_ = tuple(args.local) if args.local else (LOCAL,)
            put_json(mine(lean, args.len, locals_, args.max_premises, args.min_support, args.out,
                          raw=args.raw, probe_ms=tuple(max(1, round(seconds * 1000)) for seconds in
                              (args.decide_seconds, args.simp_seconds, args.intro_seconds, args.exact_seconds)),
                          extra=args.modules))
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
