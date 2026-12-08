"""穷举合法价域与短历史。使用独立的末项状态机模拟 M10。"""
from itertools import product


def normalize(history, up):
    # 元组字段依次为低、高、来源首、来源末、低点下标、高点下标。
    out = []
    for i, (lo, hi) in enumerate(history):
        bar = (lo, hi, i, i, i, i)
        if not out:
            out.append(bar)
            continue
        a, b, first, _, at_lo, at_hi = out[-1]
        if (a <= lo and hi <= b) or (lo <= a and b <= hi):
            take_lo = a < lo if up else lo < a
            take_hi = b < hi if up else hi < b
            out[-1] = (lo if take_lo else a, hi if take_hi else b,
                       first, i, i if take_lo else at_lo, i if take_hi else at_hi)
        else:
            up = b < hi
            out.append(bar)
    return out


def scan(q, up, bound):
    alphabet = [(lo, hi) for lo in range(q) for hi in range(lo, q)]
    histories = anchored = zero = one = 0
    dc_zero = dc_one = zero_diff = one_diff = absent_one = 0
    unchanged = boundary = 0
    for n in range(bound + 1):
        for history in product(alphabet, repeat=n):
            histories += 1
            prefixes = [normalize(history[:m], up) for m in range(n + 1)]
            settled = [out[:-1] for out in prefixes]
            reads = [{a[3]: a[:2] for a in out} for out in settled]
            for j, a in enumerate(settled[n]):
                i = a[3]
                assert i + 1 < n
                anchored += 1
                zero_value = settled[i + 1][j][:2] if j < len(settled[i + 1]) else None
                one_value = settled[i + 2][j][:2] if j < len(settled[i + 2]) else None
                zero += zero_value != a[:2]
                one += one_value != a[:2]
                assert zero_value is None and settled[i + 2][j] == a
            for i in range(n):
                full = reads[n].get(i)
                dc_zero += 1
                zero_diff += reads[i + 1].get(i) != full
                if i + 1 < n:
                    dc_one += 1
                    absent_one += full is None
                    one_diff += reads[i + 2].get(i) != full
            for m in range(n + 1):
                for j, a in enumerate(settled[m]):
                    unchanged += 1
                    assert prefixes[n][j] == a
                if 0 < m < n:
                    a = prefixes[m][-1]
                    lo, hi = history[m]
                    included = (a[0] <= lo and hi <= a[1]) or (lo <= a[0] and a[1] <= hi)
                    j = len(settled[m])
                    after = settled[m + 1][j] if j < len(settled[m + 1]) else None
                    boundary += 1
                    assert after == (None if included else a)
    assert zero == anchored and one == 0
    assert zero_diff == anchored and one_diff == 0
    print(f"Fin {q}，初始向{'上' if up else '下'}，最大长度 {bound}，历史 {histories}，"
          f"按项比较 {anchored}，零步差异 {zero}，一步差异 {one}，"
          f"零步下标比较 {dc_zero}（差异 {zero_diff}），"
          f"一步下标比较 {dc_one}（无值 {absent_one}，差异 {one_diff}），"
          f"逐项稳定比较 {unchanged}，新增项边界比较 {boundary}。")


for q in range(5):
    for up in (True, False):
        scan(q, up, 5)
