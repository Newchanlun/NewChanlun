#!/usr/bin/env python3
"""
从 logs/crosscheck_samples.txt 与 logs/btc-segs.txt 生成
formal_math/ChanExplore/Step2477/CrossCheck.lean，
用 Lean 逐条核对 C++ 引擎在 7 个候选规范塔、earlyTimingPullback 与 carryNineRule.default 上完全一致。
短样本同时调用主干 `Chan.Proofs.CanonicalTower.winners` 与快速扫描入口对拍；
长样本与 BTC 126 段直接调用 `firstOnlineBreakOrExpandCand?`（与 `winners` 等价，已由 StructureLaws 证明）。
"""
from pathlib import Path

BASE = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-2477-step2")

def parse_samples(path: Path):
    lines = [l.strip() for l in path.read_text().splitlines() if l.strip()]
    samples = []
    i = 0
    while i < len(lines):
        hdr = lines[i]
        assert hdr.startswith("SAMPLE "), hdr
        left, right = hdr.split(" | ")
        _, sid, ps_str = left.split()
        ps = [int(x) for x in ps_str.split(",")]
        l0_etp, l0_c9, l1_etp, l1_c9 = [int(x) for x in right.split()]
        cands = []
        for c in range(7):
            parts = lines[i + 1 + c].split(" ", 3)
            cid = int(parts[0])
            assert cid == c
            depth = int(parts[1])
            l1seed = int(parts[2])
            cuts_str = parts[3]
            cands.append((depth, l1seed, cuts_str))
        samples.append((int(sid), ps, l0_etp, l0_c9, l1_etp, l1_c9, cands))
        i += 8
    return samples

def fmt_opt(v: int) -> str:
    return "none" if v < 0 else f"(some {v})"

def main():
    samples = parse_samples(BASE / "logs/crosscheck_samples.txt")
    btc_rows = [tuple(map(int, l.split())) for l in (BASE / "logs/btc-segs.txt").read_text().splitlines() if l.strip()]

    out = []
    out.append("import ChanExplore.Step2477.StructureLaws")
    out.append("")
    out.append("namespace ChanExplore.Step2477.CrossCheck")
    out.append("")
    out.append("open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level")
    out.append("open ChanExplore.Step2477")
    out.append("")
    out.append("def polyNat (ps : List Nat) : List (Seg Nat) :=")
    out.append("  (ps.zip ps.tail).zipIdx.map fun ((a, b), i) =>")
    out.append("    if h : a ≤ b then ⟨.up, ⟨a, b, h⟩, ⟨i, i + 1, by omega⟩⟩")
    out.append("    else ⟨.down, ⟨b, a, by omega⟩, ⟨i, i + 1, by omega⟩⟩")
    out.append("")
    out.append("abbrev CandParam := ExpStartPolicy × ClosurePolicy × Bool")
    out.append("")
    out.append("def candParams : List CandParam := [")
    out.append("  (.afterK, .current, false),")
    out.append("  (.fromStop, .current, false),")
    out.append("  (.z5SkipBreak, .current, false),")
    out.append("  (.afterK, .requireThird, false),")
    out.append("  (.afterK, .current, true),")
    out.append("  (.fromStop, .current, true),")
    out.append("  (.z5SkipBreak, .current, true)")
    out.append("]")
    out.append("")
    out.append("def rCarryNineDef : BlockRule.{0} := carryNineRule CarryNineParams.default")
    out.append("")
    out.append("def candWinnerFast (p : CandParam) (xs : List (Seg Nat)) (i : Nat) : Option Nat :=")
    out.append("  match firstSeedFrom xs i with")
    out.append("  | none => none")
    out.append("  | some seed => (firstOnlineBreakOrExpandCand? p.1 p.2.1 p.2.2 xs seed false).map Prod.fst")
    out.append("")
    out.append("def winnerViaRule (r : BlockRule.{0}) (depth : Nat) (xs : List (Seg Nat)) (past : List Nat) (i : Nat) : Option Nat :=")
    out.append("  match Chan.Proofs.CanonicalTower.winners r depth xs past i with")
    out.append("  | [j] => some j")
    out.append("  | _ => none")
    out.append("")
    out.append("def carryNineWinnerFast (xs : List (Seg Nat)) (i : Nat) : Option Nat :=")
    out.append("  let js := ((List.range (xs.length + 1)).drop (i + 3))")
    out.append("  let cls1 := js.find? (fun j => carryClass CarryNineParams.default xs [] i j == some 1)")
    out.append("  match cls1 with")
    out.append("  | some j => some j")
    out.append("  | none => js.find? (fun j => carryClass CarryNineParams.default xs [] i j == some 0)")
    out.append("")
    out.append("def walkRowCand (p : CandParam) (xs : List (Seg Nat)) (fuel : Nat) (i : Nat) : List Nat :=")
    out.append("  match fuel with")
    out.append("  | 0 => [i]")
    out.append("  | fuel' + 1 =>")
    out.append("    match candWinnerFast p xs i with")
    out.append("    | none => [i]")
    out.append("    | some j => i :: walkRowCand p xs fuel' j")
    out.append("")
    out.append("def walkRowC9 (xs : List (Seg Nat)) (fuel : Nat) (i : Nat) : List Nat :=")
    out.append("  match fuel with")
    out.append("  | 0 => [i]")
    out.append("  | fuel' + 1 =>")
    out.append("    match carryNineWinnerFast xs i with")
    out.append("    | none => [i]")
    out.append("    | some j => i :: walkRowC9 xs fuel' j")
    out.append("")
    out.append("def coarsenLocal (xs : List (Seg Nat)) (cuts : List Nat) : List (Seg Nat) :=")
    out.append("  (cuts.zip cuts.tail).filterMap fun (i, j) => BlockRule.coarsen xs i j .firstSegment")
    out.append("")
    out.append("def runTowerCuts (p : CandParam) (base : List (Seg Nat)) : Nat × Bool × List (List Nat) :=")
    out.append("  let rec go (depth : Nat) (xs : List (Seg Nat)) (rawMap : List Nat) (l1Seed : Bool) (acc : List (List Nat)) (fuel : Nat) :=")
    out.append("    match fuel with")
    out.append("    | 0 => (acc.length, l1Seed, acc.reverse)")
    out.append("    | fuel' + 1 =>")
    out.append("      let l1Seed' := if depth == 1 then (firstSeedFrom xs 0).isSome else l1Seed")
    out.append("      let cuts := walkRowCand p xs (xs.length + 1) 0")
    out.append("      if cuts.length < 2 then (acc.length, l1Seed', acc.reverse)")
    out.append("      else")
    out.append("        let rawCuts := cuts.map (fun idx => rawMap.getD idx 0)")
    out.append("        let nxt := coarsenLocal xs cuts")
    out.append("        go (depth + 1) nxt rawCuts l1Seed' (rawCuts :: acc) fuel'")
    out.append("  go 0 base (List.range (base.length + 1)) false [] 10")
    out.append("")
    out.append("def etpFirstEnd (xs : List (Seg Nat)) (i : Nat) : Option Nat :=")
    out.append("  match firstSeedFrom xs i with")
    out.append("  | none => none")
    out.append("  | some seed =>")
    out.append("    ((List.range (xs.length + 1)).drop (seed + 3)).find? (fun j => earlyTimingPullback xs seed j)")
    out.append("")
    out.append("def l1StageCand0 (base : List (Seg Nat)) : Option (List (Seg Nat)) :=")
    out.append("  let cuts := walkRowCand (.afterK, .current, false) base (base.length + 1) 0")
    out.append("  if cuts.length < 2 then none else some (coarsenLocal base cuts)")
    out.append("")
    out.append("def l1StageC9 (base : List (Seg Nat)) : Option (List (Seg Nat)) :=")
    out.append("  let cuts := walkRowC9 base (base.length + 1) 0")
    out.append("  if cuts.length < 2 then none else some (coarsenLocal base cuts)")
    out.append("")
    out.append("structure SampleSpec where")
    out.append("  sid : Nat")
    out.append("  prices : List Nat")
    out.append("  l0Etp : Option Nat")
    out.append("  l0C9 : Option Nat")
    out.append("  l1Etp : Option Nat")
    out.append("  l1C9 : Option Nat")
    out.append("  expected : List (Nat × Bool × List (List Nat))")
    out.append("")
    out.append("def allSamples : List SampleSpec := [")
    for idx, (sid, ps, l0_etp, l0_c9, l1_etp, l1_c9, cands) in enumerate(samples):
        ps_s = "[" + ", ".join(map(str, ps)) + "]"
        exp_items = []
        for depth, l1seed, cuts_str in cands:
            b = "true" if l1seed else "false"
            exp_items.append(f"({depth}, {b}, {cuts_str})")
        comma = "," if idx + 1 < len(samples) else ""
        out.append(f"  ⟨{sid}, {ps_s}, {fmt_opt(l0_etp)}, {fmt_opt(l0_c9)}, {fmt_opt(l1_etp)}, {fmt_opt(l1_c9)}, [{', '.join(exp_items)}]⟩{comma}")
    out.append("]")
    out.append("")
    out.append("def btcSegs : List (Seg Nat) := [")
    for idx, (a, b, lo, hi, d) in enumerate(btc_rows):
        ds = ".up" if d > 0 else ".down"
        comma = "," if idx + 1 < len(btc_rows) else ""
        out.append(f"  ⟨{ds}, ⟨{lo}, {hi}, by decide⟩, ⟨{idx}, {idx + 1}, by decide⟩⟩{comma}")
    out.append("]")
    out.append("")
    out.append("def verifyAll : IO Unit := do")
    out.append("  let mut totalChecks := 0")
    out.append("  for sp in allSamples do")
    out.append("    let xs := polyNat sp.prices")
    out.append("    let gotL0Etp := etpFirstEnd xs 0")
    out.append("    let gotL0C9 := carryNineWinnerFast xs 0")
    out.append("    if gotL0Etp != sp.l0Etp then")
    out.append('      throw <| IO.userError s!"Sample {sp.sid} L0 ETP mismatch: got {repr gotL0Etp} expected {repr sp.l0Etp}"')
    out.append("    if gotL0C9 != sp.l0C9 then")
    out.append('      throw <| IO.userError s!"Sample {sp.sid} L0 C9 mismatch: got {repr gotL0C9} expected {repr sp.l0C9}"')
    out.append("    totalChecks := totalChecks + 2")
    out.append("    -- 短样本额外校验快速入口与主干 winners 完全一致")
    out.append("    if xs.length ≤ 16 then")
    out.append("      if winnerViaRule rCarryNineDef 0 xs [] 0 != gotL0C9 then")
    out.append('        throw <| IO.userError s!"Sample {sp.sid} C9 fast vs winners mismatch"')
    out.append("      for p in candParams do")
    out.append("        if winnerViaRule (candRule p.1 p.2.1 p.2.2) 0 xs [] 0 != candWinnerFast p xs 0 then")
    out.append('          throw <| IO.userError s!"Sample {sp.sid} cand fast vs winners mismatch"')
    out.append("      totalChecks := totalChecks + 8")
    out.append("    let (gotL1Etp, gotL1C9) := match l1StageCand0 xs with")
    out.append("      | none => (none, none)")
    out.append("      | some l1 => (etpFirstEnd l1 0, carryNineWinnerFast l1 0)")
    out.append("    if gotL1Etp != sp.l1Etp then")
    out.append('      throw <| IO.userError s!"Sample {sp.sid} L1 ETP mismatch: got {repr gotL1Etp} expected {repr sp.l1Etp}"')
    out.append("    if gotL1C9 != sp.l1C9 then")
    out.append('      throw <| IO.userError s!"Sample {sp.sid} L1 C9 mismatch: got {repr gotL1C9} expected {repr sp.l1C9}"')
    out.append("    totalChecks := totalChecks + 2")
    out.append("    for (p, exp) in candParams.zip sp.expected do")
    out.append("      let got := runTowerCuts p xs")
    out.append("      if got != exp then")
    out.append('        throw <| IO.userError s!"Sample {sp.sid} cand mismatch: got {repr got} expected {repr exp}"')
    out.append("      totalChecks := totalChecks + 1")
    out.append("  -- BTC 126 段行情实盘对拍（起点 0 与后缀起点 19）")
    out.append("  for p in candParams do")
    out.append("    let got := runTowerCuts p btcSegs")
    out.append("    if got != (0, false, []) then")
    out.append('      throw <| IO.userError s!"BTC cand mismatch: got {repr got}"')
    out.append("    totalChecks := totalChecks + 1")
    out.append("  let btc19 := btcSegs.drop 19")
    out.append("  let c0_19 := runTowerCuts (.afterK, .current, false) btc19")
    out.append("  let c1_19 := runTowerCuts (.fromStop, .current, false) btc19")
    out.append("  let c13_19 := runTowerCuts (.fromStop, .current, true) btc19")
    out.append("  if c0_19 != (2, true, [[0, 8, 12, 16, 20, 25], [0, 20]]) then")
    out.append('    throw <| IO.userError s!"BTC19 C0 mismatch: {repr c0_19}"')
    out.append("  if c1_19 != (2, true, [[0, 8, 12, 16, 20, 25, 30, 38, 42, 65, 71, 84, 88, 102], [0, 20, 71]]) then")
    out.append('    throw <| IO.userError s!"BTC19 C1 mismatch: {repr c1_19}"')
    out.append("  if c13_19 != c1_19 then")
    out.append('    throw <| IO.userError s!"BTC19 C13 mismatch: {repr c13_19}"')
    out.append("  totalChecks := totalChecks + 3")
    out.append("  if etpFirstEnd btcSegs 0 != none then")
    out.append('    throw <| IO.userError "BTC L0 ETP mismatch"')
    out.append("  if carryNineWinnerFast btcSegs 0 != some 4 then")
    out.append('    throw <| IO.userError "BTC L0 C9 mismatch"')
    out.append("  totalChecks := totalChecks + 2")
    out.append("  match l1StageC9 btcSegs with")
    out.append('  | none => throw <| IO.userError "BTC C9 L1 missing"')
    out.append("  | some c9L1 =>")
    out.append("    let e1 := etpFirstEnd c9L1 0")
    out.append("    let w0 := candWinnerFast (.afterK, .current, false) c9L1 0")
    out.append("    if e1.isNone || w0.isNone || e1 == w0 then")
    out.append('      throw <| IO.userError s!"BTC C9 L1 ETP vs C0 mismatch: e1={repr e1} w0={repr w0}"')
    out.append('    IO.println s!"BTC C9 L1 len={c9L1.length} etp={repr e1} C0_win={repr w0}"')
    out.append("    totalChecks := totalChecks + 1")
    out.append('  IO.println s!"CROSSCHECK_PASS samples={allSamples.length} totalChecks={totalChecks}"')
    out.append("")
    out.append("#eval verifyAll")
    out.append("")
    out.append("end ChanExplore.Step2477.CrossCheck")

    dest = BASE / "formal_math/ChanExplore/Step2477/CrossCheck.lean"
    dest.write_text("\n".join(out) + "\n", encoding="utf-8")
    print(f"Generated {dest} with {len(samples)} samples + BTC 126 segs")

if __name__ == "__main__":
    main()
