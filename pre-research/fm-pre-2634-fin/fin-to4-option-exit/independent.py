#!/usr/bin/env python3
"""从条款重算固定的九份回执，对拍 Lean 两账导出的 TSV；全部为精确分数。"""
import csv
from fractions import Fraction as F
from pathlib import Path
import sys


def price(n, s, u, d, k):
    intrinsic = max(s - k, 0)
    if n == 0:
        return intrinsic
    # 本例 R=1、无分红；保留美式节点的立即行权选项。
    p = (1 - d) / (u - d)
    cont = p * price(n - 1, s * u, u, d, k) + (1 - p) * price(n - 1, s * d, u, d, k)
    return max(intrinsic, cont)


def row(label, steps, stock, u, d, k, fee):
    a = price(2, stock, u, d, k) * 200
    spot = stock
    for step in steps:
        spot *= u if step == "U" else d
    gross = price(2 - len(steps), spot, u, d, k) * 200
    net = gross - fee
    return [label, len(steps), spot, 100, 100, 0, 100*stock, 100*spot, 0, 100*(stock-spot),
            0, a, gross, fee, net, a-net]


def main(path):
    with Path(path).open(encoding="utf-8") as stream:
        rows = list(csv.reader(stream, delimiter="\t"))
    a, b = (11, F(7,3), F(9,11), F(101,6)), (16, F(5,4), F(3,4), F(14))
    expected = [row(s, s, *a, 40 if len(s) == 1 else 0) for s in ("D","U","DD","DU","UD","UU")]
    expected += [row("DD+fee", "DD", *a, 1)]
    expected += [row("B:"+s, s, *b, 0) for s in ("DD","DU")]
    if len(rows) != 1+len(expected):
        raise ValueError(f"应有 {len(expected)} 条回执，实际 {len(rows)-1}")
    for values, want in zip(rows[1:], expected):
        actual = [values[0]] + list(map(F, values[1:]))
        if actual != want:
            raise ValueError(f"{values[0]}: 读数 {actual} != 条款重算 {want}")
    print(f"{len(expected)} 行逐字段一致。D：股 200、期权 240；B 两支：(700,650)、(100,450)。")


if __name__ == "__main__":
    main(sys.argv[1])
