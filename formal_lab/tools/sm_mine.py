"""局部对象表的计数、极小蕴含和命题渲染，不执行价格谓词。"""

from collections import Counter
from itertools import combinations
import json
import re


def load_local(path):
    rows = json.loads(path.read_bytes())
    if not isinstance(rows, list) or not rows:
        raise ValueError("局部词汇须为非空 JSON 数组")
    seen = set()
    for row in rows:
        if not isinstance(row, dict) or set(row) != {"id", "lean", "span", "backed_by", "note"}:
            raise ValueError("局部属性字段错误")
        span = row["span"]
        if (not isinstance(span, list) or len(span) != 2
                or not all(type(x) is int for x in span) or not 0 <= span[0] < span[1]):
            raise ValueError("局部属性须使用非负的左闭右开窗口")
        if not all(isinstance(row[k], str) for k in ("id", "lean", "backed_by", "note")):
            raise ValueError("局部属性名称、Lean 项、背书和注释须为字符串")
        name = row["id"]
        if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_+]*", name) or name in seen:
            raise ValueError(f"局部属性名称无效或重复：{name}")
        match = re.fullmatch(r"\s*fun\s+xs\s+i\s*=>\s*decide\s*\((.+)\)\s*", row["lean"], re.S)
        if not match:
            raise ValueError(f"{name} 的 Lean 项须写作 fun xs i => decide (命题)")
        row["prop"] = match[1]
        seen.add(name)
    return rows


def read_objects(path, counts, width):
    """同长度的（剩余段数，真值位图）相同即可合并，保留原对象重数。"""
    patterns = {n: Counter() for n in counts}
    shapes = Counter()
    with path.open(encoding="utf-8") as source:
        next(source)  # 背书检查行；由建表端核对。
        for line in source:
            size, _, masks = line.rstrip("\n").split("\t")
            n = int(size)
            values = list(map(int, masks.split()))
            if n not in patterns or len(values) != n or any(not 0 <= v < 1 << width for v in values):
                raise ValueError("对象表的长度或位图不匹配")
            shapes[n] += 1
            patterns[n].update((n-i, v) for i, v in enumerate(values))
    if dict(shapes) != counts:
        raise ValueError("对象表的序型计数不匹配")
    return patterns


class LengthRows:
    """用整数位集作交与反例检查，计数时才恢复每种真值行的重数。"""

    def __init__(self, columns, patterns):
        size = len(patterns)
        width = (size + 7) // 8
        literals = [bytearray(width) for _ in range(2 * len(columns))]
        planes = [bytearray(width) for _ in range(max(patterns.values(), default=0).bit_length())]
        for j, ((remaining, values), weight) in enumerate(patterns.items()):
            pos, bit = j // 8, 1 << (j % 8)
            for k, col in enumerate(columns):
                if col["span"][1] <= remaining:
                    neg = not bool(values & (1 << (len(columns)-1-k)))
                    literals[2*k+neg][pos] |= bit
            for k, plane in enumerate(planes):
                if weight & (1 << k):
                    plane[pos] |= bit
        self.literals = tuple(int.from_bytes(v, "little") for v in literals)
        self.planes = tuple(int.from_bytes(v, "little") for v in planes)
        self.all = (1 << size) - 1

    def weight(self, mask):
        return sum((mask & plane).bit_count() << k for k, plane in enumerate(self.planes))


class Mining:
    def __init__(self, columns, patterns):
        self.columns = columns
        self.names = tuple(lit for col in columns for lit in (col["id"], "!" + col["id"]))
        self.index = {name: i for i, name in enumerate(self.names)}
        self.tables = {n: LengthRows(columns, rows) for n, rows in sorted(patterns.items(), reverse=True)}

    def evaluate(self, premises, target):
        """None 表示有反例；否则给出逐长度支持（含零）。"""
        return self._supports(self._intersect(premises), target)

    def _intersect(self, premises):
        result = []
        for table in self.tables.values():
            mask = table.all
            for p in premises:
                mask &= table.literals[p]
            result.append(mask)
        return result

    def _supports(self, masks, target):
        applicable = []
        for (n, table), mask in zip(self.tables.items(), masks):
            if mask & table.literals[target ^ 1]:
                return None
            applicable.append((n, table, mask & table.literals[target]))
        return {n: table.weight(mask) for n, table, mask in reversed(applicable)}

    def render(self, premises, target, kind, supports):
        premises = sorted(self.names[p] for p in premises)
        name = self.names[target]
        cols = [self.columns[self.index[x]//2] for x in (*premises, name)]
        span = [min(c["span"][0] for c in cols), max(c["span"][1] for c in cols)]
        ident = "sm_" + ("iff_" if kind == "equivalence" else "implies_") + "_to_".join(
            "_and_".join(self._lean_id(x) for x in group) for group in (premises, [name]))
        lhs = " ∧ ".join(self._prop(x) for x in premises)
        rhs = self._prop(name)
        body = f"{lhs} → {rhs}" if kind == "implication" else f"({lhs} ↔ {rhs})"
        lean = (f"def {ident} : Prop :=\n"
                "  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),\n"
                f"    i + {span[1]} ≤ z.val.items.length →\n"
                f"    let xs := z.val.items\n    {body}")
        return dict(id=ident, premises=premises, conclusion=name, type=kind, support=sum(supports.values()),
                    support_by_length=supports, backed=all(c["backed"] for c in cols), span=span, lean=lean)

    @staticmethod
    def _lean_id(literal):
        # 固定转义使自定义名称里的下划线、加号也不会和连接符冲突。
        return ("n" if literal.startswith("!") else "p") + literal.lstrip("!").replace("_", "_u").replace("+", "_p")

    def _prop(self, literal):
        prop = self.columns[self.index[literal]//2]["prop"]
        neg = "¬ " if literal.startswith("!") else ""
        return f"({neg}({prop}))"

    def find(self, max_premises, min_support):
        universe = range(len(self.names))
        constants = {}
        for y in universe:
            counts = self.evaluate((), y)
            if counts and sum(counts.values()):
                constants[y] = counts
        always = [dict(literal=self.names[y], support=sum(counts.values()), support_by_length=counts,
                       backed=self.columns[y//2]["backed"]) for y, counts in constants.items()]
        # 比较真子集时不用支持门槛，否则低频的充分条件会被误报为非极小规律。
        valid = {}
        qualified = {}
        for k in range(1, min(max_premises, len(self.columns)) + 1):
            for p in combinations(universe, k):
                if any(x ^ 1 in p for x in p):
                    continue
                masks = self._intersect(p)
                if not any(masks):
                    continue
                smaller = set().union(*(valid.get(sub, ()) for j in range(1, k)
                                        for sub in combinations(p, j)))
                for y in universe:
                    if y in p or y ^ 1 in p or y in constants or y in smaller:
                        continue
                    counts = self._supports(masks, y)
                    if counts is None or not sum(counts.values()):
                        continue
                    valid.setdefault(p, set()).add(y)
                    if sum(counts.values()) >= min_support and sum(v > 0 for v in counts.values()) >= 2:
                        qualified[p, y] = counts

        # 双向资格按各自的前件判断；同一交集上的支持相等。
        # 先合并等价，再消掉同组的双否定表达，避免先删逆否式使等价丢一边。
        equiv = {}
        paired = set()
        for p, y in qualified:
            if len(p) == 1 and ((y,), p[0]) in qualified:
                a, b = p[0], y
                clause_pair = frozenset((self._clause(p, y), self._clause((y,), a)))
                orient = tuple(sorted((a, b), key=lambda x: (x % 2, self.names[x])))
                if clause_pair not in equiv or self._preference(*orient) < self._preference(*equiv[clause_pair]):
                    equiv[clause_pair] = orient
                paired.update(clause_pair)
        result = [self.render((a,), b, "equivalence", qualified[(a,), b]) for a, b in equiv.values()]

        implications = {}
        for p, y in qualified:
            clause = self._clause(p, y)
            if clause in paired:
                continue
            prev = implications.get(clause)
            pref = self._preference(*p, y)
            if prev is None or pref < self._preference(*prev[0], prev[1]):
                implications[clause] = p, y
        result.extend(self.render(p, y, "implication", qualified[p, y]) for p, y in implications.values())
        return sorted(result, key=lambda row: (-row["support"], row["premises"], row["conclusion"], row["type"])), always

    @staticmethod
    def _clause(premises, target):
        return tuple(sorted((*premises, target ^ 1)))

    def _preference(self, *rule):
        p, y = rule[:-1], rule[-1]
        return any(x % 2 for x in p), tuple(sorted(self.names[x] for x in p)), self.names[y]
