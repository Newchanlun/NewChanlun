"""局部对象表的计数、极小蕴含和命题渲染，不执行价格谓词。"""

from collections import Counter
from itertools import combinations
import json
import re


# 可共享的塔首元：三条规则在窗口 (xs.drop i).take w 上的 walkRow 或 confirmedRow 首元，
# 以及默认九段规则更宽确认行 widerConfirmedRow 的首元。
TOWER_HEAD = re.compile(
    r"\(ChanLab\.Tower\.(?:"
    r"(?:walkRow|confirmedRow)\s+"
    r"(?:\(carryNineRule CarryNineParams\.default\)|noCapRule|\(sameLevelRule 0 \(carryNineRule CarryNineParams\.default\)\))"
    r"|widerConfirmedRow)"
    r"\s+0\s+\(\(xs\.drop i\)\.take (\d+)\)(?:\s+\[\]\s+0)?\)\.head\?",
    re.ASCII,
)
# memo 属性按文本共享塔首元，与逐对象直接求值取值相同，靠三条：
# 一、命题去掉塔首元后只剩比较、字面量与逻辑连接（白名单），这些记号不能绑定变量，也不提 xs、i，
#     于是共享的塔首元（walkRow、confirmedRow、widerConfirmedRow）里的 xs 与 i 必是外层的对象与位置；
# 二、塔首元窗口不超过 span 上界（且不超过 14），外层守卫 i + span 上界 ≤ n 成立时共享变量的守卫
#     i + w ≤ n 也成立，共享值就是塔首元本身；
# 三、缓存键是（位置，窗口稠密序型）：同键的两段窗口每段 source 相同、价位只差一个严格保序映射，
#     由 ChanLab.Tower.walkRow_mapEmb、confirmedRow_mapEmb 与 widerConfirmedRow_mapEmb 一族定理，
#     新旧首元的取值都只依赖窗口的稠密序型（与同位置下的 source），因而取值相同。
MEMO_REST = re.compile(
    r"(?:\s*(?:\x00|\.isSome|\.isNone|some|none|true|false|\d+|=|≠|∧|∨|¬|&&|\|\||!|\(|\)))*\s*",
    re.ASCII,
)


def load_local(paths):
    if not isinstance(paths, (list, tuple)):
        paths = (paths,)
    if not paths:
        raise ValueError("局部词汇须至少提供一个文件")
    rows = []
    seen = set()
    for path in paths:
        part = json.loads(path.read_bytes())
        if not isinstance(part, list) or not part:
            raise ValueError("局部词汇须为非空 JSON 数组")
        for row in part:
            if (not isinstance(row, dict) or not {"id", "lean", "span", "backed_by", "note"} <= set(row)
                    or set(row) - {"id", "lean", "span", "backed_by", "note", "priority", "dual", "universe", "memo"}):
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
            if type(row.setdefault("priority", 0)) is not int or not isinstance(row.setdefault("dual", name), str):
                raise ValueError(f"{name} 的优先级须为整数，对偶须为文字名")
            uni = row.setdefault("universe", "u")
            if type(uni) is bool or uni not in ("u", 0):
                raise ValueError(f"{name} 的 universe 须为 \"u\" 或 0")
            if type(row.setdefault("memo", False)) is not bool:
                raise ValueError(f"{name} 的 memo 须为布尔值")
            if row["memo"]:
                if "\x00" in row["prop"]:
                    raise ValueError(f"{name} 声明 memo，但命题不能含空字节")
                heads = [int(m[1]) for m in TOWER_HEAD.finditer(row["prop"])]
                if not heads:
                    raise ValueError(f"{name} 声明 memo，但命题里没有可共享的塔首元")
                if max(heads) > 14:
                    raise ValueError(f"{name} 的塔窗口超出稠密编码的 4 位排名")
                if max(heads) > span[1]:
                    raise ValueError(f"{name} 声明 memo，但塔首元窗口 {max(heads)} 超出 span 上界 {span[1]}")
                if not MEMO_REST.fullmatch(TOWER_HEAD.sub("\x00", row["prop"])):
                    raise ValueError(f"{name} 声明 memo，但塔首元之外只允许比较、字面量与逻辑连接")
            seen.add(name)
            rows.append(row)
    dual = {c["id"]: c["dual"] for c in rows}
    for name, other in dual.items():
        inverse = dual.get(other.lstrip("!"))
        if inverse is not None and other.startswith("!"):
            inverse = inverse[1:] if inverse.startswith("!") else "!" + inverse
        if inverse != name:
            raise ValueError(f"{name} 的对偶未成对")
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
        ptype = "Type" if any(c.get("universe") == 0 for c in cols) else "Type u"
        lean = (f"def {ident} : Prop :=\n"
                f"  ∀ {{P : {ptype}}} [LinearOrder P] (z : Zigzag P) (i : Nat),\n"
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
        qualified, always = self.qualify(max_premises, min_support)
        return self.display(qualified), always

    def constants(self, min_support):
        """全部常值文字：在自身全部适用对象上取值恒定。qualified 标明支持数与长度覆盖是否达到门槛。"""
        always_true = {}
        for y in range(len(self.names)):
            counts = self.evaluate((), y)
            if counts is not None and sum(counts.values()):
                always_true[y] = counts
        always_false = {y ^ 1 for y in always_true}
        always = [dict(literal=self.names[y], support=sum(counts.values()), support_by_length=counts,
                       backed=self.columns[y//2]["backed"],
                       qualified=sum(counts.values()) >= min_support and sum(v > 0 for v in counts.values()) >= 2)
                  for y, counts in always_true.items()]
        return always_true, always_false, always

    def qualify(self, max_premises, min_support):
        always_true, always_false, always = self.constants(min_support)
        # 常值文字不论是否达到门槛，都不作前件或后件。
        const_lits = set(always_true) | always_false
        active = [x for x in range(len(self.names)) if x not in const_lits]
        # 比较真子集时不用支持门槛，否则低频的充分条件会被误报为非极小规律。
        valid = {}
        qualified = {}
        for k in range(1, min(max_premises, len(self.columns)) + 1):
            for p in combinations(active, k):
                if any(x ^ 1 in p for x in p):
                    continue
                masks = self._intersect(p)
                if not any(masks):
                    continue
                smaller = set().union(*(valid.get(sub, ()) for j in range(1, k)
                                        for sub in combinations(p, j)))
                for y in active:
                    if y in p or y ^ 1 in p or y in smaller:
                        continue
                    counts = self._supports(masks, y)
                    if counts is None or not sum(counts.values()):
                        continue
                    valid.setdefault(p, set()).add(y)
                    if sum(counts.values()) >= min_support and sum(v > 0 for v in counts.values()) >= 2:
                        qualified[p, y] = counts

        return qualified, always

    def display(self, qualified):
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
        return sorted(result, key=lambda row: (-row["support"], row["premises"], row["conclusion"], row["type"]))

    @staticmethod
    def _clause(premises, target):
        return tuple(sorted((*premises, target ^ 1)))

    def _preference(self, *rule):
        p, y = rule[:-1], rule[-1]
        return any(x % 2 for x in p), tuple(sorted(self.names[x] for x in p)), self.names[y]


def opposite(name):
    return name[1:] if name.startswith("!") else "!" + name


def rule(premises, conclusion):
    return tuple(sorted(set(premises))), conclusion


def forms(key):
    """同一析取式的全部定向，含两个双前件逆否。"""
    premises, conclusion = key
    for i, literal in enumerate(premises):
        yield rule((*premises[:i], *premises[i+1:], opposite(conclusion)), opposite(literal))
    yield key


class Reduction:
    def __init__(self, mining, qualified):
        self.mine = mining
        self.qualified = {rule((mining.names[p] for p in ps), mining.names[y]): counts
                          for (ps, y), counts in qualified.items()}
        self.columns = {c["id"]: c for c in mining.columns}
        self.parts = {name: self._parts(name) for name in mining.names}
        self.offsets = sorted({i for _, i in self.parts.values()})
        self.by_position = {(root, i): name for name, (root, i) in self.parts.items()}
        self.duals = {}
        for name, col in self.columns.items():
            dual = col.get("dual", name)
            self.duals[name] = dual
            self.duals[opposite(name)] = opposite(dual)
        self.reps = {}
        self.inferences = {}
        self.always_true = set()
        self.always_false = set()
        self.const_names = set()

    @staticmethod
    def _parts(name):
        root, sep, offset = name.rpartition("+")
        return (root, int(offset)) if sep and offset.isdecimal() else (name, 0)

    def preference(self, name):
        c = self.columns[name.lstrip("!")]
        return not c["backed"], name.startswith("!"), c.get("priority", 0), self.parts[name][1], name

    def guard(self, key):
        p, y = key
        return max(self.columns[x.lstrip("!")]["span"][1] for x in (*p, y))

    def measure(self, key):
        p, y = key
        idx = self.mine.index
        return self.mine.evaluate(tuple(idx[x] for x in p), idx[y])

    def shift(self, key, amount):
        p, y = key
        shifted = [self.by_position.get((root, i + amount)) for root, i in map(self.parts.get, (*p, y))]
        return rule(shifted[:-1], shifted[-1]) if None not in shifted else None

    def dual(self, key):
        p, y = key
        return rule((self.duals[x] for x in p), self.duals[y])

    def start(self, key):
        return min(self.parts[x][1] for x in (*key[0], key[1]))

    def variants(self, key):
        return set(forms(key)) | set(forms(self.dual(key)))

    def render(self, key, kind, counts, merged=1, shift_only=False):
        p, y = key
        idx = self.mine.index
        row = self.mine.render(tuple(idx[x] for x in p), idx[y], kind, counts)
        row["kind"] = row.pop("type")
        return dict(row, merged=merged, shift_only=shift_only)

    def register(self, key, ident, *, fixed_offset=False):
        for offset in ([self.start(key)] if fixed_offset else self.offsets):
            placed = self.shift(key, offset-self.start(key))
            if placed is None:
                continue
            for instance in sorted(self.variants(placed)):
                if any(x in self.const_names for x in (*instance[0], instance[1])):
                    continue
                # 同一规则的逆否无需同样的支持门槛。平移、对偶仍须过对象表，
                # 且不能把比当前目标更宽的窗口用到较窄窗口上。
                counts = self.measure(instance)
                if counts is not None and any(counts.values()):
                    self.inferences.setdefault(instance, (self.guard(instance), ident))

    def trace(self, key):
        premises, target = key
        facts = {x: frozenset() for x in premises}
        guard = self.guard(key)
        changed = True
        while changed:
            changed = False
            for x in facts:
                if opposite(x) in facts:
                    return sorted(facts[x] | facts[opposite(x)]), True
            for (ps, y), (need, ident) in self.inferences.items():
                if need <= guard and y not in facts and all(x in facts for x in ps):
                    facts[y] = frozenset({ident}).union(*(facts[x] for x in ps))
                    changed = True
        return (sorted(facts[target]), False) if target in facts else (None, False)

    def _load_constants(self, min_support):
        always_true_idx, always_false_idx, _ = self.mine.constants(min_support)
        self.always_true = {self.mine.names[x] for x in always_true_idx}
        self.always_false = {self.mine.names[x] for x in always_false_idx}
        self.const_names = self.always_true | self.always_false

    def _clean_rule(self, key, min_support):
        """常值文字不作前件或后件：前件含恒假空真丢掉，含恒真则删去后再判断。"""
        premises, target = key
        if target in self.const_names or any(x in self.always_false for x in premises):
            return None, None
        if any(x in self.always_true for x in premises):
            stripped = tuple(x for x in premises if x not in self.always_true)
            if not stripped:
                return None, None
            cleaned = rule(stripped, target)
            counts = self.measure(cleaned)
            if (counts is None or sum(counts.values()) < min_support
                    or sum(v > 0 for v in counts.values()) < 2):
                return None, None
            return cleaned, counts
        return key, None

    def equivalences(self, min_support):
        self._load_constants(min_support)
        names = [n for n in sorted(self.mine.names, key=self.preference) if n not in self.const_names]
        edges = {}
        for a, b in combinations(names, 2):
            counts = self.measure(rule((a,), b))
            if (counts is not None and sum(counts.values()) >= min_support
                    and sum(v > 0 for v in counts.values()) >= 2
                    and self.measure(rule((b,), a)) is not None):
                edges[frozenset((a, b))] = counts

        # 适用域交集上的相等不保证传递：每组内逐对核验，不用并查集。
        # 有不传递的边时，允许组重叠；第一组提供该文字的替换候选。
        remaining = set(edges)
        groups = []
        for i, a in enumerate(names):
            while any(frozenset((a, b)) in remaining for b in names[i+1:]):
                members = [a]
                for b in names[i+1:]:
                    if (all(frozenset((m, b)) in edges for m in members)
                            and any(frozenset((m, b)) in remaining for m in members)):
                        remaining.difference_update(frozenset((m, b)) for m in members)
                        members.append(b)
                for m in members:
                    self.reps.setdefault(m, a)
                groups.append(members)

        classes, basis, directions = [], [], []
        direction_edges, emitted = [], set()
        for a, *rest in groups:
            members = [a, *rest]
            common = min(members, key=lambda n: (-self.guard(((), n)), self.preference(n)))
            counts = self.measure(rule(tuple(members), common))
            item = dict(representative=a, members=members, support=sum(counts.values()),
                        support_by_length=counts, backed=all(self.columns[x.lstrip("!")]["backed"] for x in members))
            if all(self.parts[n][0].lstrip("!") == "Up" for n in members) and len({self.parts[n][1] for n in members}) > 1:
                directions.append(item)
                direction_edges.extend((a, b) for b in rest)
                continue
            classes.append(item)
            for b in rest:
                pair = frozenset((a, b))
                # ¬a ↔ ¬b 是同一条等价律的经典写法。
                if pair in emitted or frozenset((opposite(a), opposite(b))) in emitted:
                    continue
                emitted.add(pair)
                basis.append(self.render(rule((a,), b), "equivalence", edges[pair]))
        for row in basis:
            a, b = row["premises"][0], row["conclusion"]
            # 类星只代表所列位置，不假定等价式也可无条件左移。
            self.register(rule((a,), b), row["id"], fixed_offset=True)
            self.register(rule((b,), a), row["id"], fixed_offset=True)
        direction = None
        if direction_edges:
            a, b = min(direction_edges, key=lambda ab: (
                abs(self.parts[ab[0]][1]-self.parts[ab[1]][1]),
                self.preference(ab[0]), self.preference(ab[1])))
            direction = dict(id="direction_alternation", premises=[a], conclusion=b,
                             support=sum(edges[frozenset((a, b))].values()))
            self.register(rule((a,), b), direction["id"])
            self.register(rule((b,), a), direction["id"])
        return dict(classes=classes, direction_alternation=dict(classes=directions, relation=direction)), basis

    def replace(self, key):
        p, y = key
        return rule((self.reps.get(x, x) for x in p), self.reps.get(y, y))

    def canonical(self, original):
        replaced = self.replace(original)
        if self.guard(replaced) > self.guard(original):
            replaced = original
        variants = self.variants(replaced)
        zero = {self.shift(k, -self.start(k)) for k in variants}
        choices = zero & self.qualified.keys()
        if choices:
            return min(choices), False
        # 没有合格的零偏移写法。尤其不能把实测反例的平移当作规则使用。
        choices = {k for k in variants if self.start(k) == self.start(replaced)} & self.qualified.keys()
        key = min(choices) if choices else original
        return key, self.start(key) > 0

    def reduce(self, rows, min_support):
        self._load_constants(min_support)
        cleaned_qualified = {}
        for qkey, qcounts in self.qualified.items():
            ckey, ccounts = self._clean_rule(qkey, min_support)
            if ckey is not None:
                cleaned_qualified[ckey] = ccounts if ccounts is not None else qcounts
        self.qualified = cleaned_qualified
        classes, basis = self.equivalences(min_support)
        groups = {}
        eq_by_pair = {}
        eq_merged = Counter()
        for eq in basis:
            a, b = eq["premises"][0], eq["conclusion"]
            eq_by_pair[frozenset((a, b))] = eq["id"]
            eq_by_pair[frozenset((opposite(a), opposite(b)))] = eq["id"]
        for row in rows:
            key = rule(row["premises"], row["conclusion"])
            if row["type"] == "equivalence":
                if any(x in self.const_names for x in (*key[0], key[1])):
                    continue
                pair = frozenset((*key[0], key[1]))
                if pair in eq_by_pair:
                    ident = eq_by_pair[pair]
                    row["canonical_id"] = ident
                    eq_merged[ident] += 1
                else:
                    reverse = rule((key[1],), key[0][0])
                    a, b = self.trace(key)[0], self.trace(reverse)[0]
                    if a is not None and b is not None:
                        row["derived_from"] = sorted(set(a + b))
                continue
            key, remeasured = self._clean_rule(key, min_support)
            if key is None:
                continue
            if remeasured is not None:
                row = dict(row, premises=list(key[0]), support=sum(remeasured.values()),
                           support_by_length=remeasured)
            derivation, contradiction = self.trace(key)
            represented = self.replace(key)
            if derivation is not None and (contradiction or represented[1] in represented[0]):
                row.update(derived_from=derivation, contradictory=contradiction)
                continue
            canonical, shift_only = self.canonical(key)
            groups.setdefault((canonical, shift_only), []).append((key, row))
        for eq in basis:
            eq["merged"] = max(1, eq_merged[eq["id"]])
        ordered = sorted(groups, key=lambda group: (
            len(group[0][0]), -max(r["support"] for _, r in groups[group]), group[0]))
        pending = []
        for key, shift_only in ordered:
            members = groups[key, shift_only]
            counts = max((r for _, r in members), key=lambda r: r["support"])["support_by_length"]
            row = self.render(key, "implication", counts, len(members), shift_only)
            proof, _ = self.trace(key)
            traces = [self.trace(instance) for instance, _ in members] if proof is not None else []
            # 规范形的短窗口可推出，不代表边界副本也可推出。
            # 例如 +3 的派生可能需要词汇表没有的 +4 字面，不能照抄规范形证明。
            if proof is None or any(trace is None for trace, _ in traces):
                if proof is not None:
                    row["retained_for_instances"] = True
                basis.append(row)
                self.register(key, row["id"])
                pending.extend((instance, member, row) for instance, member in members)
            else:
                for (_, member), (trace, contradiction) in zip(members, traces, strict=True):
                    member.update(canonical_id=row["id"], derived_from=trace)
                    if contradiction:
                        member["contradictory"] = True
        # 偏移或等价替换切换窗口时，最后核实原写法确实仍能取回。
        # 实测有效的原式才可补位，不能借一个超出原窗口的实例作证明。
        for instance, member, canonical in pending:
            proof, _ = self.trace(instance)
            if proof is not None:
                member["canonical_id"] = canonical["id"]
                continue
            zero = self.shift(instance, -self.start(instance))
            shift_only = self.start(instance) > 0 and (zero is None or self.measure(zero) is None)
            row = self.render(instance, "implication", member["support_by_length"], shift_only=shift_only)
            member["canonical_id"] = row["id"]
            canonical["merged"] -= 1
            basis.append(row)
            self.register(instance, row["id"])
        return classes, basis, len(groups)
