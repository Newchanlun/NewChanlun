"""严格交替整数价格链上的符号穷举；只需寻找同一起点的局部逆序。"""
from functools import lru_cache
from z3 import And, Or, Not, If, Int, Solver, BoolVal, simplify, sat, unsat, get_version_string


def higher(a, b):
    return And(a[0] > b[0], a[1] > b[1])


def merge(a, b, up):
    return tuple(If((x > y) if up else (x < y), x, y) for x, y in zip(a, b))


def pushed(stack, e, up):
    if not stack:
        yield BoolVal(True), (e,)
        return
    a = stack[-1]
    inc = Or(And(a[0] <= e[0], e[1] <= a[1]), And(e[0] <= a[0], a[1] <= e[1]))
    yield Not(inc), stack + (e,)
    for cond, v in pushed(stack[:-1], merge(a, e, up), up):
        yield And(inc, cond), v


def normalize(es, up):
    states = [(BoolVal(True), ())]
    for e in es:
        states = [(And(c, d), t) for c, s in states for d, t in pushed(s, e, up)]
    return states


def overlap(bars):
    return And([a[0] <= b[1] for a in bars for b in bars])


def predicate(x, n, t):
    # 顶点 n 在看到 t 笔时成立。首方向向上；反号给出向下。
    if t < n + 3:
        return BoolVal(False)
    bars = [(x[i], x[i+1]) if i%2 == 0 else (x[i+1], x[i]) for i in range(t)]
    valid = And(overlap(bars[:3]), x[0] < x[n], overlap(bars[n:n+3]))
    f = bars[n]
    tip, base = x[n:n+2]
    # 第一观察的两个栈先天分侧。存储次序旧→新。
    sames = [f]
    seconds = []
    turned, counter = BoolVal(False), BoolVal(False)
    alive = BoolVal(True)
    n_events, f_events = [], []
    for i in range(n+1, t):
        alive = And(alive, x[i+1] <= tip)
        if i%2:
            sames.append(bars[i])
            turned = Or(turned, *[And(c,higher(st[0],st[1]))
                for c, st in normalize(sames, True) if len(st)>=2])
            n_events.append(And(alive, x[i+1] < base, Or(turned, x[i] == tip)))
        else:
            seconds.append(bars[i])
            counter = Or(counter, *[And(c,higher(st[-3],st[-2]),higher(st[-1],st[-2]))
                for c, st in normalize(seconds, False) if len(st)>=3])
        f_events.append(And(alive, turned, counter))
    rights = []
    for c, st in normalize(bars[1:n:2], True):
        left = st[-1]
        rights.append(And(c,left[1] < tip,
            If(left[1] < f[0], Or(*f_events), Or(*n_events))))
    return simplify(And(valid,Or(*rights)))


def main():
    print("Z3", get_version_string(), "QF_LIA/order ranks; up, integer prices incl. nonadjacent equality")
    for length in range(6,13):
        x = [Int(f'x{i}') for i in range(length+1)]
        s = Solver()
        for v in x:
            s.add(v>=0, v<=length)
        for i in range(length):
            s.add(x[i] < x[i+1] if not i%2 else x[i] > x[i+1])
        @lru_cache(None)
        def b(n,t):
            return predicate(x,n,t)
        # 固定初次改写的终时刻；若首个不同段不在起点，去掉公共段即其更短局部实例。
        races = [(n,m,k,And(b(m,k),Not(b(n,k)),b(n,length)))
            for n in range(3,length-2,2) for m in range(n+2,length-2,2)
            for k in range(m+3,length)]
        s.add(Or(*[r[-1] for r in races]))
        ans = s.check()
        print(length, "pens,",len(races),"triples:", ans, end="")
        if ans == sat:
            mod=s.model()
            print(" witness", [mod.eval(v).as_long() for v in x],
                  [(n,m,k) for n,m,k,r in races if bool(mod.eval(r))], end="")
        print()
        if length < 12:
            assert ans == unsat
        else:
            assert ans == sat

def crosscheck(filename):
    import json
    from z3 import substitute, IntVal, is_true, is_false
    rows, hits, checks = 0, 0, 0
    @lru_cache(None)
    def formula(n, k):
        x = [Int(f"p{i}") for i in range(n+1)]
        return x, predicate(x,k,n)
    with open(filename) as f:
        for line in f:
            x, bits = map(json.loads, line.split("|"))
            if x[0] > x[1]:
                x = [-v for v in x]
            n = len(x)-1
            for j,bit in enumerate(bits):
                variables, pred = formula(n, 3+2*j)
                value = simplify(substitute(pred, *zip(variables,map(IntVal,x))))
                assert is_true(value) or is_false(value)
                assert int(is_true(value)) == bit, (x,j,bit)
                checks += 1
                hits += bit
            rows += 1
    print(f"Lean/Z3: {rows} 段首折线，{checks} 个候选，{hits} 个真，0 差异")


if __name__ == '__main__':
    import sys
    if len(sys.argv) == 2:
        crosscheck(sys.argv[1])
    else:
        main()
