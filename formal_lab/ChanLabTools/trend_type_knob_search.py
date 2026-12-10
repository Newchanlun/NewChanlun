#!/usr/bin/env python3
import argparse
import json
import random
import subprocess
from pathlib import Path
from trend_type_layer_search import random_key, dense_zigzags


def run_file(repo, inp):
    cmd = ["lake", "env", "lean", "--stdin"]
    code = ("import ChanLabTools.TrendTypeKnobs\n"
            f"#eval ChanLabTools.TrendTypeKnobs.runFile {json.dumps(str(inp))}\n")
    proc = subprocess.run(cmd, cwd=repo / "formal_lab", input=code, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False)
    if proc.returncode:
        raise RuntimeError(proc.stderr)
    for line in proc.stdout.splitlines():
        if line.startswith("{"):
            yield json.loads(line)


def blank(cell):
    return {"cell": cell, "sequences": 0, "valid": 0, "stable_inputs": 0,
            "main_row_mismatches": 0, "tt0_trend_blocks": 0, "tt0_trend_sequences": 0,
            "consolidation": 0, "uptrend": 0, "downtrend": 0,
            "tt2_alt_domain": 0, "exit_entry_pairs_present": 0, "exit_entry_fail": 0,
            "tt2_alt_fail": 0, "tt2_strict_fail": 0, "tt2_zigzag_fail": 0,
            "tt4_current_ready": 0, "tt4_current_fail": 0,
            "tt4_merged_ready": 0, "tt4_merged_fail": 0,
            "tt5_ready": 0, "tt5_fail": 0}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", type=Path, required=True)
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--mode", choices=["random", "exact"], default="random")
    ap.add_argument("--lens", type=int, nargs="+", default=[22])
    ap.add_argument("--samples", type=int, default=5000)
    ap.add_argument("--seed", type=int, default=2634777)
    args = ap.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    all_stats = []
    all_witnesses = {}
    for n in args.lens:
        if args.mode == "random":
            rng = random.Random(args.seed + n)  # DevSkim: ignore DS148264 固定种子统计采样，可复现，非安全用途
            keys = [random_key(n, rng, i % 2 == 1) for i in range(args.samples)]
            tag = f"random-{n}-seed-{args.seed}"
        else:
            keys = [k for k, up in dense_zigzags(n) if up]
            tag = f"exact-{n}-up"
        inp = args.out / f"knobs-{tag}.keys"
        inp.write_text("".join(",".join(map(str, k)) + "\n" for k in keys))
        stats = {(inc, off): blank(f"leave={int(inc)},k+{off}")
                 for inc in (False, True) for off in (1, 2)}
        for sample in run_file(args.repo, inp):
            for cell in sample["cells"]:
                key = (cell["includeLeave"], cell["scanOffset"])
                st = stats[key]
                st["sequences"] += 1
                st["main_row_mismatches"] += int(cell["mainRowMismatch"])
                if not cell["valid"]:
                    continue
                st["valid"] += 1
                st["stable_inputs"] += int(bool(cell["cuts"]))
                st["tt0_trend_blocks"] += cell["tt0TrendBlocks"]
                st["tt0_trend_sequences"] += int(cell["tt0TrendBlocks"] > 0)
                for k in cell["kinds"]:
                    if k < 3:
                        st[["consolidation", "uptrend", "downtrend"][k]] += 1
                st["tt2_alt_domain"] += int(cell["mergedAlt"])
                st["exit_entry_pairs_present"] += int(bool(cell["mergedPairs"]))
                st["exit_entry_fail"] += int(not cell["mergedJoined"])
                if cell["mergedAlt"] and not cell["mergedStrict"]:
                    st["tt2_strict_fail"] += 1
                    all_witnesses.setdefault(f"{tag}:{st['cell']}:TT2_strict", sample["key"])
                if cell["mergedPairs"] and not cell["mergedAlt"]:
                    st["tt2_alt_fail"] += 1
                    all_witnesses.setdefault(f"{tag}:{st['cell']}:TT2_alt", sample["key"])
                if cell["mergedAlt"] and not cell["mergedZigzag"]:
                    st["tt2_zigzag_fail"] += 1
                    all_witnesses.setdefault(f"{tag}:{st['cell']}:TT2_zigzag", sample["key"])
                if cell["tt0TrendBlocks"]:
                    all_witnesses.setdefault(f"{tag}:{st['cell']}:TT0", sample["key"])
                for side in ("current", "merged"):
                    for flag in cell["expansions"][side]:
                        if flag["ready"]:
                            st[f"tt4_{side}_ready"] += 1
                            if not flag["absorbed"]:
                                st[f"tt4_{side}_fail"] += 1
                                all_witnesses.setdefault(f"{tag}:{st['cell']}:TT4_{side}", sample["key"])
                for flag in cell["consolidations"]:
                    if flag["ready"]:
                        st["tt5_ready"] += 1
                        st["tt5_fail"] += int(not flag["absorbed"])
                        if not flag["absorbed"]:
                            all_witnesses.setdefault(f"{tag}:{st['cell']}:TT5", sample["key"])
        inp.unlink()
        for cell in stats.values():
            cell["length"] = n
            cell["mode"] = args.mode
            cell["seed"] = args.seed if args.mode == "random" else None
            all_stats.append(cell)
        print(json.dumps({"length": n, "stats": list(stats.values())}, ensure_ascii=False), flush=True)
    result = {"source": "#2634 走势类型层", "stats": all_stats, "witnesses": all_witnesses,
              "scope": "四格均重算规则行；稳定前缀只用 c+10<=长度；吸收使用对应变体行"}
    (args.out / f"knobs-{args.mode}-{args.lens[0]}-{args.lens[-1]}.json").write_text(
        json.dumps(result, ensure_ascii=False, indent=2) + "\n")


if __name__ == "__main__":
    main()
