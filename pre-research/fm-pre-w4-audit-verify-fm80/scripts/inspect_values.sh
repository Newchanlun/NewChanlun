#!/usr/bin/env bash
set -euo pipefail

REPO="/var/tmp/fm-pre-w4-audit-verify-fm80/repo"
cd "$REPO"
source scripts/fm_env.sh
cd "$REPO/formal_math"

lake env lean --stdin <<'EOF'
import Chan.Audit.Separation.Fm80LevelRules
import Chan.Audit.Math.Fm80LevelLiteral
import Chan.Audit.Separation.Fm80Decomp
import Chan.Audit.Separation.Fm80Base
import Chan.Audit.Separation.Fm80Centers
import Chan.Audit.Separation.Fm80UpperScan
import Chan.Audit.Math.Fm80FixedExpansion

open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order Chan.Defs.Signal

def showSeg (s : Seg Int) : String :=
  s!"({match s.dir with | .up => "U" | .down => "D"} [{s.range.lo},{s.range.hi}] {s.entry}->{s.exit} src={s.source.first}..{s.source.last})"

def showSegs (xs : List (Seg Int)) : String :=
  String.intercalate ", " (xs.map showSeg)

def showCenter (z : Center Int) : String :=
  s!"Center(start={z.start}, stop={z.stop}, len={z.cover.length}, core=[{z.core.lo},{z.core.hi}], zone=[{z.zone.hull.lo},{z.zone.hull.hi}], zZone=[{z.zZone.hull.lo},{z.zZone.hull.hi}])"

#eval IO.println s!"=== Fm80LevelRules ==="
#eval IO.println s!"steps len={Chan.Audit.Separation.Fm80LevelRules.steps.length}: {showSegs Chan.Audit.Separation.Fm80LevelRules.steps}"
#eval IO.println s!"covered={Chan.Audit.Separation.Fm80LevelRules.covered}"
#eval IO.println s!"noCap ends from 0: {Chan.Defs.Level.noCapRule.ends 0 Chan.Audit.Separation.Fm80LevelRules.steps [] 0}"
#eval IO.println s!"carryNine ends from 0: {(carryNineRule CarryNineParams.default).ends 0 Chan.Audit.Separation.Fm80LevelRules.steps [] 0}"
#eval IO.println s!"sameLevel 0 noCap ends from 0: {(sameLevelRule 0 noCapRule).ends 0 Chan.Audit.Separation.Fm80LevelRules.steps [] 0}"
#eval IO.println s!"sameLevel 0 noCap ends from 3: {(sameLevelRule 0 noCapRule).ends 0 Chan.Audit.Separation.Fm80LevelRules.steps [0] 3}"
#eval IO.println s!"sameLevel 0 noCap ends from 6: {(sameLevelRule 0 noCapRule).ends 0 Chan.Audit.Separation.Fm80LevelRules.steps [3, 0] 6}"
#eval IO.println s!"sameLevel 0 noCap ends from 9: {(sameLevelRule 0 noCapRule).ends 0 Chan.Audit.Separation.Fm80LevelRules.steps [6, 3, 0] 9}"

#eval IO.println s!"\n=== Fm80Decomp ==="
#eval IO.println s!"base len={Chan.Audit.Separation.Fm80Decomp.base.items.length}: {showSegs Chan.Audit.Separation.Fm80Decomp.base.items}"
#eval match Chan.Audit.Separation.Fm80Decomp.splitTower.stages? with
  | none => IO.println "splitTower stages: none"
  | some (_, top) => do
      IO.println s!"splitTower top raw={top.raw}, items={showSegs top.items}"
      IO.println s!"splitTower topCenter={Chan.Audit.Separation.Fm80Decomp.topCenter top.items |>.map showCenter}"
#eval match Chan.Audit.Separation.Fm80Decomp.mergedTower.stages? with
  | none => IO.println "mergedTower stages: none"
  | some (_, top) => do
      IO.println s!"mergedTower top raw={top.raw}, items={showSegs top.items}"
      IO.println s!"mergedTower topCenter={Chan.Audit.Separation.Fm80Decomp.topCenter top.items |>.map showCenter}"

#eval IO.println s!"\n=== Fm80Base ==="
#eval IO.println s!"ticks len={Chan.Audit.Separation.Fm80Base.ticks.length}"
#eval IO.println s!"bars len={Chan.Audit.Separation.Fm80Base.bars.length}: {Chan.Audit.Separation.Fm80Base.bars.map fun b => (b.lo, b.hi)}"
#eval IO.println s!"segmentBase: {showSegs ((segmentBase (P := Int) ⟨.up⟩).build Chan.Audit.Separation.Fm80Base.bars).seq.items}"
#eval IO.println s!"fractalDirectBase: {showSegs ((fractalDirectBase (P := Int) ⟨.up⟩).build Chan.Audit.Separation.Fm80Base.bars).seq.items}"
#eval IO.println s!"klineOverlapBase: {showSegs ((klineOverlapBase (P := Int) ⟨.up⟩).build Chan.Audit.Separation.Fm80Base.bars).seq.items}"
#eval IO.println s!"tickBase len={((tickBase (P := Int)).build ⟨Chan.Audit.Separation.Fm80Base.ticks, by decide⟩).seq.items.length}, first 6: {showSegs (((tickBase (P := Int)).build ⟨Chan.Audit.Separation.Fm80Base.ticks, by decide⟩).seq.items.take 6)}"

#eval IO.println s!"\n=== Fm80Centers ==="
#eval IO.println s!"zones len={Chan.Audit.Separation.Fm80Centers.zones.length}: {showSegs Chan.Audit.Separation.Fm80Centers.zones}"
#eval match Chan.Audit.Separation.Fm80Centers.zonePair? with
  | none => IO.println "zonePair?: none"
  | some (z, nxt) => do
      IO.println s!"z: {showCenter z}"
      IO.println s!"next: {showCenter nxt}"
#eval match Chan.Audit.Separation.Fm80Centers.gapTower.stages? with
  | none => IO.println "gapTower stages: none"
  | some (_, upper) => IO.println s!"gapTower upper raw={upper.raw}: {showSegs upper.items}"
#eval match Chan.Audit.Separation.Fm80Centers.upperGapCenter? with
  | none => IO.println "upperGapCenter?: none"
  | some z => IO.println s!"upperGapCenter?: {showCenter z}, dirs={z.cover.map fun s => match s.dir with | .up => "U" | .down => "D"}"

#eval IO.println s!"\n=== Fm80UpperScan ==="
#eval IO.println s!"lower len={Chan.Audit.Separation.Fm80UpperScan.lower.items.length}, row={Chan.Audit.Separation.Fm80UpperScan.row.marks}"
#eval match Chan.Audit.Separation.Fm80UpperScan.upper? with
  | none => IO.println "upper?: none"
  | some xs => IO.println s!"upper len={xs.length}: {showSegs xs}"

#eval IO.println s!"\n=== Fm80FixedExpansion ==="
#eval IO.println s!"nineFeed len={Chan.Audit.Separation.Fm80LevelRules.steps.length} / actual={Chan.Audit.Math.Fm80FixedExpansion.nineFeed.items.length}: {showSegs Chan.Audit.Math.Fm80FixedExpansion.nineFeed.items}"
#eval match Chan.Audit.Math.Fm80FixedExpansion.nineTower.stages? with
  | none => IO.println "nineTower: none"
  | some (_, top) => IO.println s!"nineTower top: {showSegs top.items}"
#eval IO.println s!"sevenFeed len={Chan.Audit.Math.Fm80FixedExpansion.sevenFeed.items.length}: {showSegs Chan.Audit.Math.Fm80FixedExpansion.sevenFeed.items}"
#eval match Chan.Audit.Math.Fm80FixedExpansion.sevenTower.stages? with
  | none => IO.println "sevenTower: none"
  | some (_, top) => IO.println s!"sevenTower top: {showSegs top.items}"
#eval match Chan.Audit.Math.Fm80FixedExpansion.sevenZPair? with
  | none => IO.println "sevenZPair?: none"
  | some (a, b) => do
      IO.println s!"seven a: {showCenter a}, depUp={a.departureIndex? .up Chan.Audit.Math.Fm80FixedExpansion.sevenFeed.items}, depDn={a.departureIndex? .down Chan.Audit.Math.Fm80FixedExpansion.sevenFeed.items}"
      IO.println s!"seven b: {showCenter b}"
#eval IO.println s!"nineTower ValidDecomp under ordinary: {ValidDecomp (⟨⟨[⟨[0, 3, 6, 9], by decide, by decide, by decide⟩], by decide⟩, by decide, by decide⟩ : LevelTower Chan.Audit.Math.Fm80FixedExpansion.ordinary .firstSegment Chan.Audit.Math.Fm80FixedExpansion.nineFeed)}"
#eval IO.println s!"sevenTower ValidDecomp under seeded: {ValidDecomp (⟨⟨[⟨[0, 7], by decide, by decide, by decide⟩], by decide⟩, by decide, by decide⟩ : LevelTower Chan.Audit.Math.Fm80FixedExpansion.seeded .firstSegment Chan.Audit.Math.Fm80FixedExpansion.sevenFeed)}"
EOF
