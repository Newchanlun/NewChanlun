"""#2761 定点复算。python3 recheck-2761.py /path/to/NewChanlun；仅用标准库，不运行 Lean。"""
from dataclasses import dataclass, replace
from fractions import Fraction as Q
from pathlib import Path
import json
import sys


@dataclass(frozen=True)
class Book:
    p: int = 10
    cash: int = 10
    n: int = 0
    i: int = 0
    r: int = 0
    f: int = 0
    w: int = 0

    def cost(self):
        return self.i - self.r + self.f

    def apply(self, *, q=0, buy=0, back=0, fee=0, out=0):
        b = replace(self, cash=self.cash + back - buy - fee - out, n=self.n + q,
                    i=self.i + buy, r=self.r + back, f=self.f + fee, w=self.w + out)
        assert b.cash + b.cost() + b.w == b.p and b.n >= 0
        return b

    def snapshot(self):
        return (self.cash, self.n, self.cost(), self.w)


def test_books():
    initial = Book().apply(q=2, buy=10).apply(q=-1, back=10)
    assert initial.snapshot() == (10, 1, 0, 0)
    early = initial.apply(q=-1, back=0)
    assert early.snapshot() == (10, 0, 0, 0)
    assert early.apply(q=1, buy=1).snapshot() == (9, 1, 1, 0)
    empty = initial.apply(out=10).apply(q=-1, back=0)
    assert empty.snapshot() == (0, 0, 0, 10)
    assert empty.cash < 1  # 不买；到期已落现金账
    credit = initial.apply(out=10).apply(q=-1, back=10).apply(q=1, buy=1)
    assert credit.snapshot() == (9, 1, -9, 10)
    sold = initial.apply(q=-1, back=2, fee=1)
    assert sold.apply(q=2, buy=2).snapshot() == (9, 2, 1, 0)
    assert sold.apply(q=1, buy=1).snapshot() == (10, 1, 0, 0)
    overcap = initial.apply(q=1, buy=1)
    assert overcap.cash >= 0 and overcap.n > 1
    assert overcap.apply(q=-1, back=1).snapshot() == initial.snapshot()
    assert 2 <= 3 and not 2 <= 1  # 旧约可容 2 张；新约只有 1 张容量
    assert -10 + 3 + 4 - 5 + (6 - 3) == -5
    assert Q(1, 2) + Q(3, 2) == 2
    print('到期、默认门、毛净回补、容量、初始费：通过')


def test_premiums():
    u, d, r = 2, Q(1, 2), Q(11, 10)
    p = (r - d) / (u - d)
    value = ((1 - p) * 75 + p * 0) / r
    assert p == Q(2, 5) and value == Q(450, 11) and value - 50 == Q(-100, 11)
    assert Q(1, 3) * 160 + Q(2, 3) * 10 == 60
    assert 110 - 92 == 18 and 110 - (100 + 90) // 2 == 15
    assert 100 * (11 - 9) == 200 and 200 * (Q('1.5') - Q('.3')) == 240
    s0, s1 = 100, 110
    opt_pl = intrinsic_gap = tv_change = 0
    for k, opt_in in [(90, 12), (105, 2)]:
        h0, h1 = max(0, s0-k), max(0, s1-k)
        opt_pl += h1 - opt_in
        intrinsic_gap += h1-h0-(s1-s0)
        tv_change -= opt_in-h0
    assert opt_pl == 11 and intrinsic_gap == -5 and tv_change == -4
    assert opt_pl - 2 * (s1-s0) == intrinsic_gap + tv_change == -9
    print('正股止损、替代反例、CRR、两级损益：通过')


def test_f4():
    cases = [
        ([10,11,Q(201,20),13,12],9,10,[Q('1.5'),Q('2.4'),Q('1.35'),Q('4.2'),Q('3.1')],
         [(Q('10.05'),11),(Q('1.5'),Q('2.4'))]),
        ([100,120,101,140,130],90,1,[15,34,14,52,41],[(101,120),(15,34)])
    ]
    for xs, k, unit, ys, cores in cases:
        assert [max(x-k,0) + Q(5-t,unit) for t,x in enumerate(xs)] == ys
        assert xs[0] < xs[2] and ys[0] > ys[2]
        for row, core in zip((xs,ys), cores):
            assert len(set(row)) == 5
            segments = [(min(a,b), max(a,b), (i,i+1))
                        for i,(a,b) in enumerate(zip(row,row[1:]))]
            kernel = max(s[0] for s in segments[:3]), min(s[1] for s in segments[:3])
            assert kernel == core and segments[3][0] > core[1]
            assert [s[2] for s in segments] == [(0,1),(1,2),(2,3),(3,4)]
    print('两组 F4：无并列、比较翻转、核、离核段及 source 算术通过；StructIso 未跑内核')


def test_sources(repo):
    parts = [('006',22,57,114),('026',34,34,53),('026',34,471,595),('033',48,125,166),
             ('031',24,73,127),('031',16,247,328),('068',38,34,62),('068',38,111,133),
             ('009',32,83,109),('074',46,0,38),('074',50,0,75),('006',22,228,263),
             ('026',18,47,141),('026',20,251,274),('026',34,433,471),('040',20,24,51),
             ('026',32,223,276)]
    folder = repo/'formal_math/sources'
    def table(path):
        data = [json.loads(line) for line in path.read_text().splitlines()]
        return {(r['lesson'],r['line']):r['author_spans'] for r in data}
    t1 = table(folder/'admit/candidate/tier1_candidate.jsonl')
    sup = table(folder/'admit-supplement/candidate/supplement_candidate.jsonl')
    def section(lesson, line, a, b):
        rows = next((repo/'docs/chanlun/text/blog').glob(lesson+'-*.md')).read_text().splitlines()
        s = rows[line-1]
        assert 0 <= a < b <= len(s)
        return s[a:b]
    for l,n,a,b in parts:
        assert section(l,n,a,b)
        assert not any(max(a,p) < min(b,q) for p,q in t1.get((l,n),[])+sup.get((l,n),[]))
    assert t1['006',22] == [[114,194]]
    assert t1['040',20] == [[133,184]]
    assert t1['086',34] == [[0,82]]
    for a,b in [(136,173),(231,248),(283,321)]:
        assert any(p<=a and q>=b for p,q in sup['031',26])
    assert '又在什么地方加码买入的' in section('015',954,81,107)
    print('原 11 个正文区间及 6 个补充区间未准入；006、040、086、031 层级与 015 答区坐标：通过')


if __name__ == '__main__':
    test_books()
    test_premiums()
    test_f4()
    test_sources(Path(sys.argv[1]))
