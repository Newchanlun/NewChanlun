#!/usr/bin/env python3
import argparse
import collections
import json
import os
import random
import subprocess
import sys
from pathlib import Path

SOURCE = "#2634 走势类型层"


def dense_zigzags(n):
    def visit(remaining, key, prev, used, top, seen, up, dir0):
        if top + 1 - seen > remaining:
            return
        if remaining == 0:
            yield tuple(key), dir0
            return
        k = remaining - 1
        low = prev + 1 if up else 0
        high = min(n + 1, seen + k + 1) if up else prev
        for x in range(low, high):
            bit = 1 << x
            fresh = not (used & bit)
            if fresh or top + 1 - seen <= k:
                yield from visit(k, key + [x], x, used | bit, max(top, x),
                                 seen + (1 if fresh else 0), not up, dir0)
    for a in range(n + 1):
        for b in range(n + 1):
            if a != b:
                yield from visit(n - 1, [a, b], b, (1 << a) | (1 << b),
                                 max(a, b), 2, b < a, a < b)


def random_key(n, rng, bounded=False):
    p = rng.randrange(0, 21) if bounded else rng.randrange(0, 101)
    out = [p]
    up = rng.randrange(2) == 0
    for _ in range(n):
        step = rng.randrange(1, 6 if bounded else 21)
        if up:
            p += step
        else:
            if p == 0:
                p = step
            else:
                p -= min(step, p - 1) if p > 1 else 1
            if p < 0:
                p = 0
        if len(out) > 1 and p == out[-1]:
            p += 1 if up else -1
        if p < 0:
            p = 1
        out.append(p)
        up = not up
    return tuple(out)


def new_stats(tag):
    return {
        "tag": tag, "sequences": 0, "valid": 0, "with_groups": 0,
        "consolidation": 0, "uptrend": 0, "downtrend": 0, "unclassified": 0,
        "trend_chain_lengths": {}, "current_pairs": 0, "current_same": 0,
        "merged_pairs": 0, "merged_same": 0, "tt2_alt_fail": 0,
        "tt2_strict_fail": 0, "tt2_joined_fail": 0, "tt2_zigzag_fail": 0,
        "expansion_pairs": 0, "expansion_current_ready": 0, "expansion_merged_ready": 0,
        "expansion_absorbed_current": 0,
        "expansion_absorbed_merged": 0, "consolidation_pairs": 0,
        "consolidation_absorbed_merged": 0, "upper_cut_separations": 0,
    }


def update_stats(st, r):
    st["sequences"] += 1
    if not r.get("valid", False):
        return
    st["valid"] += 1
    if r["groupLengths"]:
        st["with_groups"] += 1
    for k in r["kinds"]:
        st[["consolidation", "uptrend", "downtrend", "unclassified"][k]] += 1
    for n in r["trendLengths"]:
        st["trend_chain_lengths"][str(n)] = st["trend_chain_lengths"].get(str(n), 0) + 1
    for prefix in ("current", "merged"):
        st[prefix + "_pairs"] += r[prefix + "Pairs"]
        st[prefix + "_same"] += r[prefix + "Same"]
    if r["mergedPairs"] and not r["mergedAlt"]:
        st["tt2_alt_fail"] += 1
    if r["groupLengths"] and not r["mergedStrict"]:
        st["tt2_strict_fail"] += 1
    if r["mergedPairs"] and not r["mergedJoined"]:
        st["tt2_joined_fail"] += 1
    if r["mergedPairs"] and not r["mergedZigzag"]:
        st["tt2_zigzag_fail"] += 1
    for flag in r["expansions"]:
        cur = flag["currentAbsorbed"]
        new = flag["mergedAbsorbed"]
        st["expansion_pairs"] += 1
        if flag["currentReady"]:
            st["expansion_current_ready"] += 1
            st["expansion_absorbed_current"] += int(cur)
        if flag["mergedReady"]:
            st["expansion_merged_ready"] += 1
            st["expansion_absorbed_merged"] += int(new)
    for flag in r["consolidations"]:
        if flag["ready"]:
            st["consolidation_pairs"] += 1
            st["consolidation_absorbed_merged"] += int(flag["absorbed"])
    if r["currentUpperCuts"] != r["mergedUpperCuts"]:
        st["upper_cut_separations"] += 1


def witness_kind(r):
    out = []
    if r.get("valid") and r["mergedPairs"] and not r["mergedAlt"]:
        out.append("TT2_alt")
    if r.get("valid") and r["groupLengths"] and not r["mergedStrict"]:
        out.append("TT2_strict")
    if r.get("valid") and r["mergedPairs"] and not r["mergedJoined"]:
        out.append("TT2_joined")
    if r["mergedPairs"] and not r["mergedZigzag"]:
        out.append("TT2_zigzag")
    for flag in r.get("expansions", []):
        cur = flag["currentAbsorbed"]
        new = flag["mergedAbsorbed"]
        if flag["currentReady"] and not cur:
            out.append("TT4_current")
        if flag["mergedReady"] and not new:
            out.append("TT4_merged")
    if any(flag["ready"] and not flag["absorbed"] for flag in r.get("consolidations", [])):
        out.append("TT5_absorption")
    if r.get("valid") and r["currentUpperCuts"] != r["mergedUpperCuts"]:
        out.append("separation")
    return out


def run_file(repo, input_path):
    binary = repo.parent / "runner/.lake/build/bin/trendmain"
    if binary.exists():
        cmd = [str(binary), str(input_path)]
        code = None
    else:
        cmd = ["lake", "env", "lean", "--stdin"]
        code = ("import ChanLabTools.TrendTypeLayer\n"
                f"#eval ChanLabTools.TrendTypeLayer.runFile {json.dumps(str(input_path))}\n")
    proc = subprocess.run(cmd, cwd=repo / "formal_lab",
                          input=code, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, check=False)
    if proc.returncode:
        sys.stderr.write(proc.stderr)
        raise RuntimeError(f"Lean failed with {proc.returncode}")
    for line in proc.stdout.splitlines():
        if line.startswith("{"):
            yield json.loads(line)


def summarize(st):
    def ratio(a, b):
        return None if not b else round(a / b, 8)
    out = dict(st)
    out["kind_denominator"] = sum(st[x] for x in ("consolidation", "uptrend", "downtrend", "unclassified"))
    out["kind_ratios"] = {x: ratio(st[x], out["kind_denominator"])
                          for x in ("consolidation", "uptrend", "downtrend", "unclassified")}
    out["current_same_ratio"] = ratio(st["current_same"], st["current_pairs"])
    out["merged_same_ratio"] = ratio(st["merged_same"], st["merged_pairs"])
    out["tt4_current_absorption_ratio"] = ratio(st["expansion_absorbed_current"], st["expansion_current_ready"])
    out["tt4_merged_absorption_ratio"] = ratio(st["expansion_absorbed_merged"], st["expansion_merged_ready"])
    out["tt5_absorption_ratio"] = ratio(st["consolidation_absorbed_merged"], st["consolidation_pairs"])
    return out


def execute(repo, outdir, tag, keys):
    outdir.mkdir(parents=True, exist_ok=True)
    input_path = outdir / f"{tag}.keys"
    stats = new_stats(tag)
    witnesses = {}
    count = 0
    with input_path.open("w") as f:
        for key, _dir0 in keys:
            f.write(",".join(map(str, key)) + "\n")
            count += 1
    if count == 0:
        return summarize(stats), witnesses
    for r in run_file(repo, input_path):
        update_stats(stats, r)
        for kind in witness_kind(r):
            if kind not in witnesses:
                witnesses[kind] = r
    summary = summarize(stats)
    (outdir / f"{tag}.summary.json").write_text(json.dumps(summary, ensure_ascii=False, indent=2) + "\n")
    (outdir / f"{tag}.witnesses.json").write_text(json.dumps(witnesses, ensure_ascii=False, indent=2) + "\n")
    input_path.unlink()
    return summary, witnesses


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", type=Path, required=True)
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--mode", choices=["exact", "random", "count"], required=True)
    ap.add_argument("--lens", type=int, nargs="+", required=True)
    ap.add_argument("--samples", type=int, default=5000)
    ap.add_argument("--seed", type=int, default=2634001)
    ap.add_argument("--up-only", action="store_true")
    ap.add_argument("--shard", type=int, default=0)
    ap.add_argument("--shards", type=int, default=1)
    args = ap.parse_args()
    all_summaries = []
    all_witnesses = {}
    for n in args.lens:
        if args.mode == "count":
            keys = dense_zigzags(n)
            c = sum(1 for _ in keys)
            print(json.dumps({"length": n, "count": c}))
            continue
        if args.mode == "exact":
            keys = ((k, d) for k, d in dense_zigzags(n)
                    if (not args.up_only or d) and k[0] * args.shards // (n + 1) == args.shard)
            tag = f"exact-{n}-s{args.shard}-of-{args.shards}" + ("-up" if args.up_only else "")
        else:
            rng = random.Random(args.seed + n)  # DevSkim: ignore DS148264 固定种子统计采样，可复现，非安全用途
            keys = ((random_key(n, rng, i % 2 == 1), True) for i in range(args.samples))
            tag = f"random-{n}-seed-{args.seed}"
        summary, witnesses = execute(args.repo, args.out, tag, keys)
        all_summaries.append(summary)
        all_witnesses.update({f"{tag}:{k}": v for k, v in witnesses.items()})
        print(json.dumps(summary, ensure_ascii=False), flush=True)
        print(json.dumps({"witnesses": list(witnesses)}, ensure_ascii=False), flush=True)
    (args.out / f"run-{args.mode}-{args.lens[0]}-{args.lens[-1]}.json").parent.mkdir(parents=True, exist_ok=True)
    (args.out / f"run-{args.mode}-{args.lens[0]}-{args.lens[-1]}.json").write_text(
        json.dumps({"source": SOURCE, "seed": args.seed, "summaries": all_summaries,
                    "witnesses": all_witnesses}, ensure_ascii=False, indent=2) + "\n")


if __name__ == "__main__":
    main()
