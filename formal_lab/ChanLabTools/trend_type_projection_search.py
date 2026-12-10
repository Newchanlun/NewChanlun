#!/usr/bin/env python3
"""#2634 走势类型层投影：生成证伪输入并汇总 Lean 求值结果。

只负责生成价位键与汇总；逐条判定由 `ChanLabTools.TrendTypeProjection.runFile` 在 Lean 中完成。

  gen-full  --len N --dir up|down --shard-size S --out DIR   稠密序型全量（首段方向固定），分片写出
  gen-rand  --len N --count C --seed SEED --out FILE         取值 0..3N 的严格交替随机折线
  summarize FILE...                                          汇总 runFile 输出的 JSON 行
"""
import argparse
import json
import random
import sys
from pathlib import Path


def assert_strict_zigzag(key):
    assert len(key) >= 2
    up = key[1] > key[0]
    for i in range(1, len(key)):
        d = key[i] - key[i - 1]
        assert d != 0, key
        assert (d > 0) == up, key
        up = not up


def dense_zigzags(nseg, first_up):
    """长度 nseg+1 的稠密序型：取值恰为 0..m，相邻严格交替，首段方向固定。"""
    L = nseg + 1
    seq = []

    def rec(up, used, m):
        k = len(seq)
        if k == L:
            if len(used) == m + 1:
                yield tuple(seq)
            return
        if m + 1 - len(used) > L - k:
            return
        prev = seq[-1]
        for x in (range(prev + 1, L) if up else range(0, prev)):
            seq.append(x)
            new = x not in used
            if new:
                used.add(x)
            yield from rec(not up, used, max(m, x))
            if new:
                used.discard(x)
            seq.pop()

    for f in range(L):
        seq.append(f)
        yield from rec(first_up, {f}, f)
        seq.pop()


def random_zigzag(nseg, rng):
    hi = 3 * nseg
    while True:
        p = rng.randrange(0, hi + 1)
        up = rng.randrange(2) == 0
        out = [p]
        ok = True
        for _ in range(nseg):
            lo_, hi_ = (p + 1, hi) if up else (0, p - 1)
            if lo_ > hi_:
                ok = False
                break
            p = rng.randrange(lo_, hi_ + 1)
            out.append(p)
            up = not up
        if ok:
            return tuple(out)


def write(path, keys):
    with open(path, "w") as f:
        for k in keys:
            assert_strict_zigzag(k)
            f.write(",".join(map(str, k)) + "\n")


def cmd_gen_full(a):
    out = Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    buf, shard, total = [], 0, 0
    for k in dense_zigzags(a.len, a.dir == "up"):
        buf.append(k)
        if len(buf) == a.shard_size:
            write(out / f"full{a.len}{a.dir}_{shard:04d}.keys", buf)
            total += len(buf)
            buf, shard = [], shard + 1
    if buf:
        write(out / f"full{a.len}{a.dir}_{shard:04d}.keys", buf)
        total += len(buf)
        shard += 1
    print(json.dumps({"len": a.len, "dir": a.dir, "count": total, "shards": shard}))


def cmd_gen_rand(a):
    rng = random.Random(a.seed)  # DevSkim: ignore DS148264 固定种子只用于可复现的证伪采样
    keys = [random_zigzag(a.len, rng) for _ in range(a.count)]
    write(a.out, keys)
    print(json.dumps({"len": a.len, "count": a.count, "seed": a.seed}))


def cmd_summarize(a):
    tot = {}
    first = None
    kinds = {}
    for p in a.files:
        for line in open(p):
            line = line.strip()
            if not line.startswith("{"):
                continue
            r = json.loads(line)
            for k, v in r.items():
                if isinstance(v, int) and not isinstance(v, bool):
                    tot[k] = max(tot.get(k, 0), v) if k == "maxBlocks" else tot.get(k, 0) + v
            for name, c in r.get("failKinds", []):
                kinds[name] = kinds.get(name, 0) + c
            if first is None and r.get("firstFail"):
                first = r["firstFail"]
    tot["failKinds"] = kinds
    tot["firstFail"] = first
    print(json.dumps(tot, ensure_ascii=False))


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("gen-full")
    p.add_argument("--len", type=int, required=True)
    p.add_argument("--dir", choices=["up", "down"], required=True)
    p.add_argument("--shard-size", type=int, default=20000)
    p.add_argument("--out", required=True)
    p = sub.add_parser("gen-rand")
    p.add_argument("--len", type=int, required=True)
    p.add_argument("--count", type=int, required=True)
    p.add_argument("--seed", type=int, required=True)
    p.add_argument("--out", required=True)
    p = sub.add_parser("summarize")
    p.add_argument("files", nargs="+")
    a = ap.parse_args()
    {"gen-full": cmd_gen_full, "gen-rand": cmd_gen_rand, "summarize": cmd_summarize}[a.cmd](a)


if __name__ == "__main__":
    main()
