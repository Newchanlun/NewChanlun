"""生成 NT-17 的内核计算分片；输入只有控制价公式，不读取运行结果。"""
from argparse import ArgumentParser
from fractions import Fraction
from pathlib import Path

PREFIX = "ChanLab.Proved.Signal.NT17Technical"
NS = "ChanLab.Signal.NT17Technical.Proof"


def nine(a, b, end):
    return [a, b] * 4 + [end]


def line(a, b, n):
    return [a + Fraction(b - a, n) * i for i in range(n)]


def quotes():
    body = (nine(26, 40, 30) + nine(38, 28, 36) + nine(26, 40, 29)
            + [30, 26, 30, 4, 27, 5, 8] + nine(5, 10, 7)
            + nine(12, 6, 9) + nine(5, 10, 8))
    history = ([40] + body + [28, 3, 6, 3, 6, 3, 6, 3, 6, 2]
               + [42 - min(p, 39) for p in body + nine(28, 7, 11)] + [32])
    q = [39] + line(39, 40, 3)
    for a, b in zip(history, history[1:]):
        delta = Fraction(1 if a < b else -1, 16)
        x, y = b - 2 * delta, b - 3 * delta
        q += line(a, x, 4) + line(x, y, 4) + line(y, b, 4)
    return q + [32, 32 - Fraction(1, 16)]


def rat(x):
    return str(x.numerator) if x.denominator == 1 else f"(mkRat {x.numerator} {x.denominator})"


def literal(items):
    return "[" + ", ".join(items) + "]"


def chunks(name, typ, items, size):
    names = []
    for i in range(0, len(items), size):
        chunk = f"{name}{i // size}"
        names.append(chunk)
        yield f"def {chunk} : List {typ} := {literal(items[i:i + size])}"
    yield f"def {name} : List {typ} := " + " ++ ".join(names)


def data():
    q = quotes()
    yield "def s (i : Nat) (v : ℚ) := MergedBar.singleton (point v) i"
    yield "def bInit : MergedBar ℚ := ⟨point 39, ⟨0,1,by decide⟩,0,0⟩"
    bars = ["bInit"] + [f"s {i} {rat(q[i])}" for i in range(2, len(q))]
    yield from chunks("bars", "(MergedBar ℚ)", bars, 36)
    for i in range(427):
        c = 4 + 4*i
        k = "top" if i % 2 == 0 else "bottom"
        yield (f"def f{i} : LocalFractal ℚ := ⟨{c-2}, {bars[c-2]}, {bars[c-1]},"
               f" {bars[c]}, .{k}, by decide +kernel⟩")
    yield from chunks("fs", "(LocalFractal ℚ)", [f"f{i}" for i in range(427)], 30)


def edges():
    yield """-- 每份后缀携带与前一个分型可连的证明；只导出全链。
private abbrev Suffix (a : LocalFractal ℚ) :=
  {xs : List (LocalFractal ℚ) // (a :: xs).IsChain (ValidPenPair oldPenRule bars)}
private def prepend (a b : LocalFractal ℚ) (xs : Suffix b)
    (edge : ValidPenPair oldPenRule bars a b) : Suffix a :=
  ⟨b :: xs.val, List.isChain_cons_cons.mpr ⟨edge, xs.property⟩⟩
private def suffix426 : Suffix f426 := ⟨[], List.isChain_singleton _⟩"""
    for i in reversed(range(426)):
        yield f"private def suffix{i} := prepend f{i} f{i+1} suffix{i+1} (by decide +kernel)"
    yield "theorem fullChain : fs.IsChain (ValidPenPair oldPenRule bars) := suffix0.property"


def pieces():
    yield "def r0 : RetainedFractal ℚ := ⟨f0,none,by simp⟩"
    for i in range(426):
        yield (f"def r{i+1} : RetainedFractal ℚ := ⟨f{i+1},some f{i},"
               "by simp only [Option.mem_some_iff]; rintro _ rfl; decide +kernel⟩")
        yield f"def p{i} : Pen ℚ := ⟨r{i},r{i+1},rfl⟩"
    yield "def ps426 : List (Pen ℚ) := []"
    for i in reversed(range(426)):
        yield f"def ps{i} := p{i} :: ps{i+1}"
    for i in range(142):
        a = 3*i
        reason = "(some .noGap)" if i < 141 else "none"
        yield (f"def g{i} : Segment ℚ := (segmentOfPens {a} {reason} "
               f"[p{a},p{a+1},p{a+2}]).get (by decide +kernel)")
    yield "def gs142 : List (Segment ℚ) := []"
    for i in reversed(range(142)):
        yield f"def gs{i} := g{i} :: gs{i+1}"


def trace():
    yield "theorem fullTrace : segmentTrace .main ps0 0 = gs0 := by"
    yield "  change segmentTrace.walkMain ps0 (0 + ·) ps0 426 = gs0"
    for i in range(141):
        a = 3*i
        prefix = literal([f"p{x}" for x in range(a, a+6)])
        yield (f"  refine (walk_step ps0 ps{a} ps{a+3} {a} {425-i} 2 p{a+3} g{i}\n"
               f"    (firstPrefix (r := ps{a+6}) (l := {prefix}) (by decide +kernel)) rfl rfl).trans\n"
               f"    (congrArg (g{i} :: ·) ?_)")
    yield "  decide +kernel"


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--out", required=True, type=Path, help="输出目录")
    dest = cli.parse_args().out
    dest.mkdir(exist_ok=True, parents=True)
    for name, imports, gen in [
        ("Data", ["Tape"], data), ("Edges", ["Proof.Data"], edges),
        ("Pieces", ["Proof.Data"], pieces), ("Trace", ["Proof.Pieces", "Proof.Walk"], trace),
    ]:
        lines = ["module", *[f"public import {PREFIX}.{m}" for m in imports],
                 "", "/-! 由 tools/nt17/generate.py 生成。 -/", "@[expose] public section",
                 f"namespace {NS}", "open Chan.Defs Chan.Defs.Order Chan.Defs.Base Chan.Defs.Alt",
                 "set_option maxRecDepth 200000", "set_option maxHeartbeats 0", "",
                 *gen(), "", f"end {NS}"]
        (dest / f"{name}.lean").write_text("\n".join(lines) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
