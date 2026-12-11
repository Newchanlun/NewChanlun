"""逐行核对 Lean 导出的循环报价与两份交付数据，不从 CSV 构造证明。"""
import csv
import io
import sys
import tarfile
from pathlib import Path

root = Path(__file__).resolve().parent
def rows(stream):
    return [(int(r["observation"]), int(r["price"])) for r in csv.DictReader(stream)]

with Path(sys.argv[1]).open() as source, (root / "cycle.csv").open() as shipped:
    actual, saved = rows(source), rows(shipped)
with tarfile.open(root / "upstream" / "finite-pair-depth-proof.tar.gz") as pack:
    original = rows(io.TextIOWrapper(pack.extractfile("./ticks.csv"), encoding="utf-8"))
assert actual == saved and [n for n, _ in actual] == list(range(1, 883))
assert len(original) == 443 and actual[:443] == original
assert {v for _, v in actual} == set(range(100, 192))
print("Lean 导出 882 笔，与 cycle.csv 全部相等；其中前 443 笔与冻结原表相等；实用 100 至 191 共 92 档。")
