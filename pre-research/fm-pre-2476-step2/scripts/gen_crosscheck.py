#!/usr/bin/env python3
from pathlib import Path
import re

root = Path(__file__).resolve().parent.parent
samples_txt = (root / "samples_2476_step2.txt").read_text(encoding="utf-8").splitlines()
btc_segs = (root / "logs" / "btc-segs.txt").read_text(encoding="utf-8").splitlines()
market_log = (root / "logs" / "market.log").read_text(encoding="utf-8").splitlines()

samples = []
i = 0
while i < len(samples_txt):
    line = samples_txt[i].strip()
    if line.startswith("SAMPLE "):
        parts = line.split()
        idx = int(parts[1])
        prices = [int(x) for x in parts[2].split(",")]
        rules = {}
        for r in range(4):
            rl = samples_txt[i + 1 + r].strip().split()
            rk = int(rl[0])
            depth = int(rl[1])
            l1seed = int(rl[2])
            l1alt = int(rl[3])
            l0even = int(rl[4])
            cuts = rl[7]
            rules[rk] = (depth, l1seed, l1alt, l0even, cuts)
        samples.append((idx, prices, rules))
        i += 5
    else:
        i += 1

segs = []
for line in btc_segs:
    if not line.strip():
        continue
    a, b, l, h, d = map(int, line.split())
    segs.append((a, b, l, h, d))

full_cuts = {}
cur_rule = None
chain_cuts = []
for line in market_log:
    for rname, rid in [("CarryNine", 0), ("CleanSplit", 1), ("Regroup", 2), ("Drop", 3)]:
        if line.strip().startswith(rname + " depth="):
            cur_rule = rid
    if line.strip().startswith("cuts=") and cur_rule is not None:
        full_cuts[cur_rule] = line.strip().split("cuts=", 1)[1]
        cur_rule = None
    m = re.match(
        r"\s*chain#(\d+)\s+\[(\d+),(\d+)\)\s+len=(\d+)\s+\|\s+carry=(\S+)\s+\|\s+clean=(\S+)\s+\|\s+regroup=(\S+)\s+\|\s+drop=(\S+)",
        line,
    )
    if m:
        chain_cuts.append(
            (
                int(m.group(1)),
                int(m.group(2)),
                int(m.group(3)),
                int(m.group(4)),
                m.group(5),
                m.group(6),
                m.group(7),
                m.group(8),
            )
        )

def lean_list(xs):
    return "[" + ", ".join(str(x) for x in xs) + "]"

def lean_cuts(s):
    return s.replace(",", ", ")

out = []
out.append("import ChanExplore.CleanSplit2476.Witnesses")
out.append("")
out.append("/-!")
out.append("# 票 #2476 第二步：D 项 C++ 计数程序与 Lean 内核全量抽样及真实行情对拍")
out.append("")
out.append("本文件由 `scripts/gen_crosscheck.py` 由 `samples_2476_step2.txt`、`logs/btc-segs.txt` 与 `logs/market.log` 生成，")
out.append("在纯 Lean 内核（零 `sorry`、零 `native_decide`、零新增公理）下核验：")
out.append("1. 全部 60 条分层随机抽样（覆盖非洁净九段保持、与 `regroup` 分歧、与 `drop` 分歧、深度 2、")
out.append("   第 1 层不交替、洁净三分与普通样本）在四个规则上的规范塔切点、塔深、L1 成核、L1 交替与 L0 偶数块标记")
out.append("   均与 C++ 计数程序输出逐位完全一致；")
out.append("2. 真实行情 BTC-1M（固定基线 `405fb24662acd41e689149b9f3dd318ab6b2e6e9`）14 条连续交替共端 Zigzag 子链")
out.append("   与完整 126 段确认线段列在四个规则上的规范塔切点与 C++ 输出逐位完全一致。")
out.append("-/")
out.append("")
out.append("namespace ChanExplore.CleanSplit2476.CrossCheck")
out.append("")
out.append("open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Path")
out.append("open ChanExplore.CleanSplit2476")
out.append("")
out.append("def checkL1Seed (base : AltSeq Nat) (rows : List (List Nat)) : Bool :=")
out.append("  match rows with")
out.append("  | [] => false")
out.append("  | row0 :: _ =>")
out.append("    match (Stage.bottom base).ascend .firstSegment row0 with")
out.append("    | none => false")
out.append("    | some (_, up) => (firstSeedFrom up.items 0).isSome")
out.append("")
out.append("def checkL1Alt (base : AltSeq Nat) (rows : List (List Nat)) : Bool :=")
out.append("  match rows with")
out.append("  | [] => true")
out.append("  | row0 :: _ =>")
out.append("    match (Stage.bottom base).ascend .firstSegment row0 with")
out.append("    | none => false")
out.append("    | some (_, up) => decide (up.items.IsChain (fun a b => a.dir ≠ b.dir))")
out.append("")
out.append("def checkL0HasEven (rows : List (List Nat)) : Bool :=")
out.append("  match rows with")
out.append("  | [] => false")
out.append("  | row0 :: _ => (row0.zip row0.tail).any (fun p => decide ((p.2 - p.1) % 2 = 0))")
out.append("")
out.append("def checkTowerMatch (r : BlockRule.{0}) (base : AltSeq Nat)")
out.append("    (rows : List (List Nat)) (expDepth : Nat)")
out.append("    (expL1Seed expL1Alt expL0Even : Bool) : Bool :=")
out.append("  let hrows := rows.all (fun row => decide (2 ≤ row.length) &&")
out.append("    decide (row.IsChain (· < ·)) &&")
out.append("    row.all (fun x => decide (x ≤ base.items.length)) &&")
out.append("    decide (row.head? = some 0))")
out.append("  let hnest := (rows.zip rows.tail).all (fun p => p.2.all (fun j => p.1.contains j))")
out.append("  let hreal := (realize .firstSegment (Stage.bottom base) rows).isSome")
out.append("  if h : hrows = true ∧ hnest = true ∧ hreal = true then")
out.append("    let t := mkTowerOfCuts r .firstSegment base rows h.1 h.2.1 h.2.2")
out.append("    ValidDecomp t && IsLocalCanonical t &&")
out.append("      (rows.length == expDepth) &&")
out.append("      (checkL1Seed base rows == expL1Seed) &&")
out.append("      (checkL1Alt base rows == expL1Alt) &&")
out.append("      (checkL0HasEven rows == expL0Even)")
out.append("  else false")
out.append("")
out.append("def checkAllFourOnPrices (ps : List Nat)")
out.append("    (e0 e1 e2 e3 : List (List Nat) × Nat × Bool × Bool × Bool) : Bool :=")
out.append("  let segs := segsOfPrices ps")
out.append("  if halt : segs.IsChain (fun a b => a.dir ≠ b.dir) then")
out.append("    let base : AltSeq Nat := ⟨segs, halt⟩")
out.append("    checkTowerMatch (carryNineRule CarryNineParams.default) base e0.1 e0.2.1 e0.2.2.1 e0.2.2.2.1 e0.2.2.2.2 &&")
out.append("    checkTowerMatch cleanSplitRule base e1.1 e1.2.1 e1.2.2.1 e1.2.2.2.1 e1.2.2.2.2 &&")
out.append("    checkTowerMatch regroupRule base e2.1 e2.2.1 e2.2.2.1 e2.2.2.2.1 e2.2.2.2.2 &&")
out.append("    checkTowerMatch dropRule base e3.1 e3.2.1 e3.2.2.1 e3.2.2.2.1 e3.2.2.2.2")
out.append("  else false")
out.append("")
out.append("def checkCutsOnlyOnBase (base : AltSeq Nat)")
out.append("    (c0 c1 c2 c3 : List (List Nat)) : Bool :=")
out.append("  let chk (r : BlockRule.{0}) (rows : List (List Nat)) : Bool :=")
out.append("    let hrows := rows.all (fun row => decide (2 ≤ row.length) &&")
out.append("      decide (row.IsChain (· < ·)) &&")
out.append("      row.all (fun x => decide (x ≤ base.items.length)) &&")
out.append("      decide (row.head? = some 0))")
out.append("    let hnest := (rows.zip rows.tail).all (fun p => p.2.all (fun j => p.1.contains j))")
out.append("    let hreal := (realize .firstSegment (Stage.bottom base) rows).isSome")
out.append("    if h : hrows = true ∧ hnest = true ∧ hreal = true then")
out.append("      let t := mkTowerOfCuts r .firstSegment base rows h.1 h.2.1 h.2.2")
out.append("      ValidDecomp t && IsLocalCanonical t")
out.append("    else false")
out.append("  chk (carryNineRule CarryNineParams.default) c0 &&")
out.append("  chk cleanSplitRule c1 &&")
out.append("  chk regroupRule c2 &&")
out.append("  chk dropRule c3")
out.append("")

# Emit 60 samples in 6 chunks of 10 theorems for fast kernel verification and clean diagnostics
for chunk in range(0, len(samples), 10):
    sub = samples[chunk : chunk + 10]
    lo = sub[0][0]
    hi = sub[-1][0]
    out.append(f"theorem crosscheck_samples_{lo}_{hi} :")
    checks = []
    for idx, prices, rules in sub:
        args = []
        for rk in range(4):
            depth, l1s, l1a, l0e, cuts = rules[rk]
            args.append(
                f"({lean_cuts(cuts)}, {depth}, {'true' if l1s else 'false'}, {'true' if l1a else 'false'}, {'true' if l0e else 'false'})"
            )
        checks.append(f"    checkAllFourOnPrices {lean_list(prices)}\n      {args[0]}\n      {args[1]}\n      {args[2]}\n      {args[3]} = true")
    out.append(" ∧\n".join(checks) + " :=")
    out.append("  ⟨" + ", ".join(["rfl"] * len(sub)) + "⟩" if len(sub) > 1 else "  rfl")
    out.append("")

# Emit 14 BTC contiguous Zigzag subchains
out.append("/-- BTC-1M 全部 14 条连续交替共端 Zigzag 子链四规则对拍。 -/")
chain_checks = []
for cid, s0, s1, clen, c0, c1, c2, c3 in chain_cuts:
    pv = [segs[s0][0]] + [segs[k][1] for k in range(s0, s1)]
    out.append(f"def btcChain{cid}Prices : List Nat := {lean_list(pv)}")
    chain_checks.append(
        f"    (let segs := segsOfPrices btcChain{cid}Prices\n"
        f"     if h : segs.IsChain (fun a b => a.dir ≠ b.dir) then\n"
        f"       checkCutsOnlyOnBase ⟨segs, h⟩ {lean_cuts(c0)} {lean_cuts(c1)} {lean_cuts(c2)} {lean_cuts(c3)}\n"
        f"     else false) = true"
    )
out.append("")
out.append("theorem crosscheck_btc_14_chains :")
out.append(" ∧\n".join(chain_checks) + " :=")
out.append("  ⟨" + ", ".join(["rfl"] * len(chain_checks)) + "⟩")
out.append("")

# Emit full 126 BTC segments
spec_items = [f"({'true' if d == 1 else 'false'}, {l}, {h})" for (a, b, l, h, d) in segs]
out.append("/-- BTC-1M 完整 126 段确认线段列（来自固定基线 `405fb24662acd41e689149b9f3dd318ab6b2e6e9`）。 -/")
out.append("def btcFull126Specs : List (Bool × Nat × Nat) := [")
for j in range(0, len(spec_items), 6):
    comma = "," if j + 6 < len(spec_items) else ""
    out.append("  " + ", ".join(spec_items[j : j + 6]) + comma)
out.append("]")
out.append("")
out.append("set_option maxRecDepth 4096 in")
out.append("def btcFull126Base : AltSeq Nat :=")
out.append("  ⟨segsOfSpecs btcFull126Specs, of_decide_eq_true rfl⟩")
out.append("")
out.append("set_option maxRecDepth 8192 in")
out.append("set_option maxHeartbeats 4000000 in")
out.append("/-- BTC-1M 完整 126 段在现行默认档上的规范塔切点内核验证（与 `logs/market.log` 逐位一致）。 -/")
out.append("theorem crosscheck_btc_full_126_carry")
out.append("    (t : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) .firstSegment btcFull126Base) :")
out.append(f"    t.val.cuts = {lean_cuts(full_cuts[0])} :=")
out.append(f"  carry_unique_cuts_of_witness .firstSegment btcFull126Base {lean_cuts(full_cuts[0])} rfl rfl rfl rfl rfl t")
out.append("")
out.append("set_option maxRecDepth 8192 in")
out.append("set_option maxHeartbeats 4000000 in")
out.append("/-- BTC-1M 完整 126 段在 `cleanSplitRule` 上的规范塔切点内核验证（与 `logs/market.log` 逐位一致）。 -/")
out.append("theorem crosscheck_btc_full_126_clean")
out.append("    (t : LocalCanonicalDecomp cleanSplitRule .firstSegment btcFull126Base) :")
out.append(f"    t.val.cuts = {lean_cuts(full_cuts[1])} :=")
out.append(f"  cleanSplit_unique_cuts_of_witness .firstSegment btcFull126Base {lean_cuts(full_cuts[1])} rfl rfl rfl rfl rfl t")
out.append("")
out.append("set_option maxRecDepth 8192 in")
out.append("set_option maxHeartbeats 8000000 in")
out.append("/-- BTC-1M 完整 126 段在 `regroupRule` 与 `dropRule` 上的规范塔切点内核验证。 -/")
out.append("theorem crosscheck_btc_full_126_regroup_drop :")
out.append(f"    (∃ tR : LocalCanonicalDecomp regroupRule .firstSegment btcFull126Base, tR.val.cuts = {lean_cuts(full_cuts[2])}) ∧")
out.append(f"    (∃ tD : LocalCanonicalDecomp dropRule .firstSegment btcFull126Base, tD.val.cuts = {lean_cuts(full_cuts[3])}) :=")
out.append(f"  ⟨⟨mkLocalCanonicalOfCuts regroupRule .firstSegment btcFull126Base {lean_cuts(full_cuts[2])} rfl rfl rfl rfl rfl, mkLocalCanonicalOfCuts_cuts ..⟩,")
out.append(f"   ⟨mkLocalCanonicalOfCuts dropRule .firstSegment btcFull126Base {lean_cuts(full_cuts[3])} rfl rfl rfl rfl rfl, mkLocalCanonicalOfCuts_cuts ..⟩⟩")
out.append("")
out.append("end ChanExplore.CleanSplit2476.CrossCheck")
out.append("")

target = root / "formal_math" / "ChanExplore" / "CleanSplit2476" / "CrossCheck.lean"
target.write_text("\n".join(out), encoding="utf-8")
print(f"Wrote {target} ({len(out)} lines)")
