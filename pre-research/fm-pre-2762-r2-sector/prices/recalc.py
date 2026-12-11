"""直接逐股重算：每条均线从收盘数组截足窗、含本拍；不使用 Lean 的累计和快路径。"""
from csv import writer
from fractions import Fraction
from itertools import combinations_with_replacement
from pathlib import Path
import sys

PERIODS = (5, 13, 21, 34, 55, 89, 144, 233)
LEVELS = (Fraction(2001,2), 1003, 1007, 1012, 1020, 1032, 1050, 1080, 1118)
WARM = tuple(range(1232, 999, -1))


def sma(prices, date, period):
    assert period > 0 and date + 1 >= period
    window = prices[date + 1 - period:date + 1]
    assert len(window) == period
    return Fraction(sum(window), period)


def measure(u, v):
    prices = WARM + (LEVELS[u-1], LEVELS[v-1] + Fraction(1,8))
    mask = set()
    records = []
    for date in (233, 234):
        crossed = {period for period in PERIODS if
                   prices[date-1] <= sma(prices, date-1, period) and
                   prices[date] > sma(prices, date, period)}
        mask |= crossed
        grade = next((i for i, k in enumerate(PERIODS, 1) if k not in mask), 9)
        records.append((grade, ' '.join(map(str, sorted(crossed)))))
    return records

if __name__ == '__main__':
    output = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("pairs.csv")
    with output.open("w", newline='') as stream:
        w = writer(stream)
        w.writerow(["目标旧类","目标新类","收盘233","收盘234","实际旧类","实际新类","233新上穿周期","234新上穿周期"])
        for u,v in combinations_with_replacement(range(1,10), 2):
            (au,a),(bv,b) = measure(u,v)
            assert 1000 < LEVELS[u-1] < LEVELS[v-1] + Fraction(1,8)
            assert a == " ".join(map(str, PERIODS[:u-1]))
            assert b == " ".join(map(str, PERIODS[u-1:v-1]))
            assert (au,bv) == (u,v)
            w.writerow([u,v,LEVELS[u-1],LEVELS[v-1]+Fraction(1,8),au,bv,a,b])
    print("同一233拍预热，同一时钟，45/45对从含当拍SMA精确读回。")
