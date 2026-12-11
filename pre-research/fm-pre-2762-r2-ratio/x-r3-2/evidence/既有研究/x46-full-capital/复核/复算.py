"""以独立读盘器的当拍成交价、信号时刻为输入，复算并逐笔核对冻结包的 48 本账。"""
from fractions import Fraction as Q
from pathlib import Path
import re

base = Path(__file__).resolve().parent
signals = {}
for line in (base / '读盘.log').read_text().splitlines():
    m = re.match(r'^([AB]) (BUY|DONE|CENTER) (\d+) (\d+);', line)
    if m:
        name, signal, n, price = m.groups()
        signals[name, signal] = (int(n), int(price))
assert len(signals) == 6

def replay(c, mode, order, ex):
    cash = Q(c)
    fills = []
    T = 0
    ret = Q(0)
    for name in order:
        n0, ask = signals[name, 'BUY']
        options = [signals[name, 'CENTER']]
        if ex == 'lowerOrBook':
            options.append(signals[name, 'DONE'])
        n1, bid = min(options)
        q = cash / ask
        if mode != 'fractional':
            lot = int(mode.split()[1])
            q = (q // lot) * lot
        rest = cash - q * ask
        if not (0 < q <= 2_000_000) or (mode == 'lotExact 100' and rest != 0):
            continue
        assert rest >= 0 and n1 > n0 and (not fills or fills[-1][2] < n0)
        if mode != 'fractional':
            assert rest < lot * ask
        fills.append((name, n0, n1, ask, bid, q, rest, ex != 'book', ex == 'book'))
        cash = rest + q * bid
        ret += Q(bid, ask) - 1
        T += n1 - n0
    return fills, (cash, ret / T if T else None, (cash-c) / T if T else None)

fresh = (base / 'fresh.log').read_text()
plain = re.sub(r'\((-?\d+) : Rat\)/(\d+)', r'\1/\2', fresh)
rx = (r'\{ entryMode := Cap.Mode\.(\w+(?: \d+)?), ex := Cap.Exit\.(\w+), '
      r'allowA := (true|false), initial := (\d+) \}：\[(.*?)\]；终值/价格收益率每步/金额每步=\(([^\n]+)\)')
seen = set()
for m in re.finditer(rx, plain, re.S):
    mode, ex, ab, c, rawfills, rawstats = m.groups()
    order = 'AB' if ab == 'true' else 'B'
    expect, stats = replay(int(c), mode, order, ex)
    fills = []
    for row in re.findall(r'\(X46.Name\.([AB]), ([^()]+)\)', rawfills):
        nums = row[1].split(', ')
        fills.append((row[0], *(Q(x) for x in nums[:-2]), *(x=='true' for x in nums[-2:])))
    real = tuple(None if x == 'none' else Q(x.removeprefix('some ')) for x in rawstats.split(', '))
    assert expect == fills and stats == real, (m.group(0), expect, stats)
    key = (mode, ex, ab, int(c))
    assert key not in seen
    seen.add(key)
assert len(seen) == 48
print('48 本账六个市场事件独立复算：逐笔姓名/两拍/两价/股数/结余/理由与三项结果均一致。')

# 新策略仅 A 也走同一时钟、相同满仓合同。校验六个 Lean 消费者终值和两率。
n = 0
for line in (base / '成交.log').read_text().splitlines():
    if not line.startswith('S,'):
        continue
    _, who, ex, ts, pr, mr, terminal = line.split(',')
    fs, out = replay(25291805000, 'lotExact 100', who, 'book' if ex == 'book' else 'lowerOrBook')
    assert sum(f[2]-f[1] for f in fs) == int(ts)
    assert out == (Q(terminal), Q(pr), Q(mr)), (line, out)
    print(who, ex, '占资步/终值/价格率/金额率',ts,*(str(x) for x in out))
    n += 1
assert n == 6

# 两个比例不共用交叉判据，即使完全投资、每手 100 股且无余款。
c, a, b = Q(40000), Q(1,4), Q(3,10)
full = (c*(1+a)*(1+b), (a+b)/2, c*((1+a)*(1+b)-1)/2)
skip = (c*(1+b), b, c*b)
assert full == (65000, Q(11,40), 12500) and skip == (52000,Q(3,10),12000)
print('等时长 100→125、100→130：B 跳后 400 股而非 500；价格率 3/10 > 11/40，金额率 12000 < 12500。')
