module

public import ChanLab.Proved.Tower.StructuralStopLoss
public import ChanLabTools.SmallModel
public import ChanLabTools.TowerSettled
public import ChanLabTools.TowerRewrite
public import ChanLabTools.TowerStopLoss

/-!
# 多级别价位嵌套与大一级结构保护价位证伪与读数工具（#2634 猜想第三批辛）

本模块不入研究库台账，用于对猜想第三批辛（T1 区间嵌套、T2 大一级结构保护价位、T3 两层止损嵌套读法）
开展 3 至 10 段全量穷举（10 段按完备三块前件剪枝）与 12 至 30 段随机样本读数及反例搜索。
-/

@[expose] public section

namespace ChanLabTools.TowerTenor

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.CanonicalTower
open ChanLab.Tower ChanLabTools.SmallModel ChanLabTools.TowerSettled ChanLabTools.TowerRewrite
open ChanLabTools.TowerStopLoss

/-- 从第 0 层规范切点行 `row0` 粗化构造第 1 层 `Stage Nat`（当 `row0` 非空时）。 -/
def layer1Stage? (xs : List (Seg Nat)) (row0 : List Nat) : Option (Stage Nat) :=
  match row0 with
  | [] => none
  | _ :: _ =>
    let raw := 0 :: row0
    let pairs := raw.zip raw.tail
    match pairs.mapM (fun p => BlockRule.coarsen xs p.1 p.2 .firstSegment) with
    | some blocks => some ⟨blocks, raw⟩
    | none => none

/-- 闭区间 `[a.lo, a.hi]` 是否包含 `[b.lo, b.hi]`。 -/
def barContains (a b : Bar Nat) : Bool :=
  decide (a.lo ≤ b.lo ∧ b.hi ≤ a.hi)

/-- 提取块 `[i, j)` 的首枢最大窗口（块内与九段内），若为普通脱核块同时返回是否向上离开。 -/
def blockHeadCenter? (xs : List (Seg Nat)) (i j : Nat) : Option (Center Nat × Bool) := do
  let s ← firstSeedFrom xs i
  let er := min (extRun xs s) (min (j - s) 9)
  let z ← Center.window? xs s (s + er)
  let upBreak :=
    if s + 3 ≤ j && j < s + 9 && s + er == j then
      match xs[j]? with
      | some lv => decide (z.leavesUp lv)
      | none => false
    else false
  return (z, upBreak)

/-- 检查两个中枢区间统计与反例记录。 -/
structure TenorStats where
  seqs : Nat := 0
  hasLayer1Seg3 : Nat := 0
  -- T1: 第 1 层中枢波动区间嵌套
  t1Centers : Nat := 0
  t1PairsBlockHead : Nat := 0
  t1ZZoneFailBlockHead : Nat := 0
  t1PairsAllBlock : Nat := 0
  t1ZZoneFailAllBlock : Nat := 0
  t1PairsAnyL0 : Nat := 0
  t1ZZoneFailAnyL0 : Nat := 0
  t1ZoneFailAnyL0 : Nat := 0
  t1SameDirChecked : Nat := 0
  t1SameDirFail : Nat := 0
  t1AllSameDirChecked : Nat := 0
  t1AllSameDirFail : Nat := 0
  t1CanonicalCenters : Nat := 0
  t1CanonicalZZoneFail : Nat := 0
  firstT1Fail : Option (Array Nat × Nat × Nat × Nat × Nat × Nat × Nat) := none
  firstT1CanonFail : Option (Array Nat × Nat × Nat × Nat × Nat) := none
  -- T2: 大一级保护价位与 GG1 vs GG0
  t2PremUp : Nat := 0
  -- A1: 最后已定块 (row0.dropLast 的末块)
  t2A1Gt : Nat := 0
  t2A1Eq : Nat := 0
  t2A1Lt : Nat := 0
  -- A2: c+10 <= L 终局末块
  t2A2Gt : Nat := 0
  t2A2Eq : Nat := 0
  t2A2Lt : Nat := 0
  -- A3: 第 j1-1 块 (z1 覆盖的最后一块)
  t2A3Gt : Nat := 0
  t2A3Eq : Nat := 0
  t2A3Lt : Nat := 0
  t2A3SameDirLt : Nat := 0
  -- A4: 当前 row0 末块
  t2A4Gt : Nat := 0
  t2A4Eq : Nat := 0
  t2A4Lt : Nat := 0
  -- 底层价格保护检验
  t2ProtChecked : Nat := 0
  t2ProtStrictFail : Nat := 0
  t2ProtGeFail : Nat := 0
  t2ProtSkipQFail : Nat := 0
  t2ProtGtZGFail : Nat := 0
  firstT2A1Lt : Option (Array Nat × Nat × Nat × Nat) := none
  firstT2A1Gt : Option (Array Nat × Nat × Nat × Nat) := none
  firstT2A3Lt : Option (Array Nat × Nat × Nat × Nat) := none
  firstT2GeFail : Option (Array Nat × Nat × Nat × Nat) := none
  firstT2SkipQFail : Option (Array Nat × Nat × Nat × Nat) := none
  -- T3: 两层都有向上离开时的嵌套止损读法
  -- 口径 1: L0 取 row0 最后一块 (含未冻结末块)
  t3LastTotal : Nat := 0
  t3LastGG1GeGG0 : Nat := 0
  t3LastGG1LtGG0 : Nat := 0
  t3LastBothHold : Nat := 0
  t3LastL0FailL1Hold : Nat := 0
  t3LastL0HoldL1Fail : Nat := 0
  t3LastBothFail : Nat := 0
  t3LastL1Rew : Nat := 0
  t3LastBadCombo : Nat := 0
  t3LastBadCombo_GG0LtGG1 : Nat := 0
  t3LastBadCombo_qLtJ0 : Nat := 0
  -- 口径 2: L0 取 row0.dropLast 最后一块 (最后已定块)
  t3SettledTotal : Nat := 0
  t3SettledGG1GeGG0 : Nat := 0
  t3SettledGG1LtGG0 : Nat := 0
  t3SettledBothHold : Nat := 0
  t3SettledL0FailL1Hold : Nat := 0
  t3SettledL0HoldL1Fail : Nat := 0
  t3SettledBothFail : Nat := 0
  t3SettledL1Rew : Nat := 0
  t3SettledBadCombo : Nat := 0
  t3SettledBadCombo_GG0LtGG1 : Nat := 0
  t3SettledBadCombo_qLtJ0 : Nat := 0
  t3SettledSafeRuleFail : Nat := 0
  firstT3LastBad : Option (Array Nat × Nat × Nat × Nat × Nat × Nat) := none
  firstT3SettledBad : Option (Array Nat × Nat × Nat × Nat × Nat × Nat) := none
  firstT3L0FailL1Hold : Option (Array Nat × Nat × Nat × Nat) := none
  firstT3L0HoldL1Fail : Option (Array Nat × Nat × Nat × Nat) := none

/-- 检查单条序列上的 T1（完整序列上的第 1 层中枢嵌套）。 -/
def checkT1One (st : TenorStats) (ps : Array Nat) (xs : List (Seg Nat)) (row0 : List Nat) : TenorStats := Id.run do
  let mut s := st
  let some up := layer1Stage? xs row0 | return s
  let m := up.items.length
  if m < 3 then return s
  s := { s with hasLayer1Seg3 := s.hasLayer1Seg3 + 1 }
  let row1 := fastRow up.items
  let canonFirst : Option (Nat × Nat) :=
    match row1.head?, firstSeedFrom up.items 0 with
    | some j1, some s1 => some (s1, j1)
    | _, _ => none
  for p in [0 : m - 2] do
    let er := extRun up.items p
    if er ≥ 3 then
      for q in [p + 3 : p + er + 1] do
        match Center.window? up.items p q with
        | none => pure ()
        | some z1 =>
          s := { s with t1Centers := s.t1Centers + 1 }
          let tStart := up.raw[p]!
          let tEnd := up.raw[q]!
          let allSameDir := z1.cover.all (fun seg => seg.dir == z1.a.dir)
          let isCanon := canonFirst == some (p, q)
          if isCanon then s := { s with t1CanonicalCenters := s.t1CanonicalCenters + 1 }
          -- 检查块内第 0 层块首枢与所有块内中枢
          for b in [p : q] do
            let bStart := up.raw[b]!
            let bEnd := up.raw[b + 1]!
            let sameDir := (up.items[b]?.map (·.dir)) == some z1.a.dir
            match blockHeadCenter? xs bStart bEnd with
            | some (z0, _) =>
              s := { s with t1PairsBlockHead := s.t1PairsBlockHead + 1 }
              let okZ := barContains z1.zZone.hull z0.zZone.hull
              if !okZ then
                s := { s with t1ZZoneFailBlockHead := s.t1ZZoneFailBlockHead + 1 }
                if s.firstT1Fail.isNone then
                  s := { s with firstT1Fail := some (ps, p, q, b, z0.start, z0.stop, 1) }
                if isCanon then
                  s := { s with t1CanonicalZZoneFail := s.t1CanonicalZZoneFail + 1 }
                  if s.firstT1CanonFail.isNone then
                    s := { s with firstT1CanonFail := some (ps, p, q, b, z0.start) }
              if sameDir then
                s := { s with t1SameDirChecked := s.t1SameDirChecked + 1 }
                if !barContains z1.zZone.hull z0.zone.hull then
                  s := { s with t1SameDirFail := s.t1SameDirFail + 1 }
            | none => pure ()
            for a in [bStart : bEnd] do
              if a + 3 ≤ bEnd then
                let er0 := min (extRun xs a) (bEnd - a)
                if er0 ≥ 3 then
                  for e in [a + 3 : a + er0 + 1] do
                    match Center.window? xs a e with
                    | some z0 =>
                      s := { s with t1PairsAllBlock := s.t1PairsAllBlock + 1 }
                      if !barContains z1.zZone.hull z0.zZone.hull then
                        s := { s with t1ZZoneFailAllBlock := s.t1ZZoneFailAllBlock + 1 }
                    | none => pure ()
          -- 检查落在 [tStart, tEnd) 内的任意第 0 层中枢（含跨块）
          for a in [tStart : tEnd] do
            if a + 3 ≤ tEnd then
              let er0 := min (extRun xs a) (tEnd - a)
              if er0 ≥ 3 then
                for e in [a + 3 : a + er0 + 1] do
                  match Center.window? xs a e with
                  | some z0 =>
                    s := { s with t1PairsAnyL0 := s.t1PairsAnyL0 + 1 }
                    if !barContains z1.zZone.hull z0.zZone.hull then
                      s := { s with t1ZZoneFailAnyL0 := s.t1ZZoneFailAnyL0 + 1 }
                    if !barContains z1.zone.hull z0.zone.hull then
                      s := { s with t1ZoneFailAnyL0 := s.t1ZoneFailAnyL0 + 1 }
                    if allSameDir then
                      s := { s with t1AllSameDirChecked := s.t1AllSameDirChecked + 1 }
                      if !barContains z1.zZone.hull z0.zone.hull then
                        s := { s with t1AllSameDirFail := s.t1AllSameDirFail + 1 }
                  | none => pure ()
  return s

/-- 检查单条序列上的 T1、T2 与 T3（遍历所有前缀 L 满足第 1 层已有首切点）。 -/
def checkAllOne (st : TenorStats) (ps : Array Nat) (xs : List (Seg Nat)) (doT1 : Bool) : TenorStats := Id.run do
  let n := xs.length
  let mut s := { st with seqs := st.seqs + 1 }
  let row0Full := fastRow xs
  if doT1 then
    s := checkT1One s ps xs row0Full
  if n < 13 then return s
  let upFull? := layer1Stage? xs row0Full
  let w1Full? : Option (Nat × Nat) :=
    match upFull? with
    | some upY =>
      match (fastRow upY.items).head? with
      | some j1Y => (upY.raw[j1Y]?).map (fun qY => (j1Y, qY))
      | none => none
    | none => none
  -- 遍历前缀长度 L（至少 13 段才可能在第 1 层有 4 个粗段形成普通向上离开）
  for L in [13 : n + 1] do
    let pref := xs.take L
    let row0L := if L == n then row0Full else fastRow pref
    if row0L.length ≥ 4 then
      match layer1Stage? pref row0L with
      | none => pure ()
      | some upL =>
        let row1L := fastRow upL.items
        match row1L.head?, firstSeedFrom upL.items 0 with
        | some j1, some seed1 =>
          match Center.window? upL.items seed1 j1, upL.items[j1]? with
          | some z1, some lv1 =>
            if decide (z1.leavesUp lv1) then
              s := { s with t2PremUp := s.t2PremUp + 1 }
              let gg1 := z1.zZone.hull.hi
              let zg1 := z1.core.hi
              let q1 := upL.raw[j1]!
              -- A3: 第 j1 - 1 块
              let a3Start := upL.raw[j1 - 1]!
              let a3End := q1
              match blockHeadCenter? pref a3Start a3End with
              | some (z0, _) =>
                let gg0 := z0.zZone.hull.hi
                if gg1 > gg0 then s := { s with t2A3Gt := s.t2A3Gt + 1 }
                else if gg1 == gg0 then s := { s with t2A3Eq := s.t2A3Eq + 1 }
                else
                  s := { s with t2A3Lt := s.t2A3Lt + 1 }
                  if s.firstT2A3Lt.isNone then
                    s := { s with firstT2A3Lt := some (ps, L, gg1, gg0) }
                  if (upL.items[j1 - 1]?.map (·.dir)) == some z1.a.dir then
                    s := { s with t2A3SameDirLt := s.t2A3SameDirLt + 1 }
              | none => pure ()
              -- A1: row0L.dropLast 的最后一块（最后已定块）
              let settledIdx := row0L.length - 2
              let a1Start := upL.raw[settledIdx]!
              let a1End := upL.raw[settledIdx + 1]!
              let a1Info := blockHeadCenter? pref a1Start a1End
              match a1Info with
              | some (z0, _) =>
                let gg0 := z0.zZone.hull.hi
                if gg1 > gg0 then
                  s := { s with t2A1Gt := s.t2A1Gt + 1 }
                  if s.firstT2A1Gt.isNone then s := { s with firstT2A1Gt := some (ps, L, gg1, gg0) }
                else if gg1 == gg0 then s := { s with t2A1Eq := s.t2A1Eq + 1 }
                else
                  s := { s with t2A1Lt := s.t2A1Lt + 1 }
                  if s.firstT2A1Lt.isNone then s := { s with firstT2A1Lt := some (ps, L, gg1, gg0) }
              | none => pure ()
              -- A2: c+10 <= L 的最后一块
              let rowF10 := row0L.takeWhile (fun c => decide (c + 10 ≤ L))
              if rowF10.length ≥ 1 then
                let idx2 := rowF10.length - 1
                let a2Start := upL.raw[idx2]!
                let a2End := upL.raw[idx2 + 1]!
                match blockHeadCenter? pref a2Start a2End with
                | some (z0, _) =>
                  let gg0 := z0.zZone.hull.hi
                  if gg1 > gg0 then s := { s with t2A2Gt := s.t2A2Gt + 1 }
                  else if gg1 == gg0 then s := { s with t2A2Eq := s.t2A2Eq + 1 }
                  else s := { s with t2A2Lt := s.t2A2Lt + 1 }
                | none => pure ()
              -- A4: row0L 最后一块
              let lastIdx := row0L.length - 1
              let a4Start := upL.raw[lastIdx]!
              let a4End := upL.raw[lastIdx + 1]!
              let a4Info := blockHeadCenter? pref a4Start a4End
              match a4Info with
              | some (z0, _) =>
                let gg0 := z0.zZone.hull.hi
                if gg1 > gg0 then s := { s with t2A4Gt := s.t2A4Gt + 1 }
                else if gg1 == gg0 then s := { s with t2A4Eq := s.t2A4Eq + 1 }
                else s := { s with t2A4Lt := s.t2A4Lt + 1 }
              | none => pure ()
              -- 若 L < n，在全长 ys = xs 上核验 T2 保护与 T3 嵌套
              if L < n then
                let l1Rew := w1Full? != some (j1, q1)
                let segsFromQ := xs.drop q1
                let l1Hold := segsFromQ.all (fun seg => decide (gg1 < seg.range.lo))
                let l1Ge := segsFromQ.all (fun seg => decide (gg1 ≤ seg.range.lo))
                let l1GtZG := segsFromQ.all (fun seg => decide (zg1 < seg.range.lo))
                let ptsSkipQ := ps.extract (q1 + 1) ps.size
                let l1SkipQ := ptsSkipQ.all (fun p => decide (gg1 < p))
                s := { s with t2ProtChecked := s.t2ProtChecked + 1 }
                if l1Hold && l1Rew then s := { s with t2ProtStrictFail := s.t2ProtStrictFail + 1 }
                if l1Ge && l1Rew then
                  s := { s with t2ProtGeFail := s.t2ProtGeFail + 1 }
                  if s.firstT2GeFail.isNone then
                    s := { s with firstT2GeFail := some (ps, L, j1, q1) }
                if l1SkipQ && l1Rew then
                  s := { s with t2ProtSkipQFail := s.t2ProtSkipQFail + 1 }
                  if s.firstT2SkipQFail.isNone then
                    s := { s with firstT2SkipQFail := some (ps, L, j1, q1) }
                if l1GtZG && l1Rew then
                  s := { s with t2ProtGtZGFail := s.t2ProtGtZGFail + 1 }
                -- T3 口径 1: L0 为 row0L 最后一块（且向上离开）
                match a4Info with
                | some (z0, true) =>
                  let gg0 := z0.zZone.hull.hi
                  let j0 := a4End
                  let l0Hold := (xs.drop j0).all (fun seg => decide (gg0 < seg.range.lo))
                  let l0Unchanged := row0Full[lastIdx]? == some j0
                  s := { s with t3LastTotal := s.t3LastTotal + 1 }
                  if gg1 ≥ gg0 then s := { s with t3LastGG1GeGG0 := s.t3LastGG1GeGG0 + 1 }
                  else s := { s with t3LastGG1LtGG0 := s.t3LastGG1LtGG0 + 1 }
                  if l0Hold && l1Hold then s := { s with t3LastBothHold := s.t3LastBothHold + 1 }
                  else if !l0Hold && l1Hold then s := { s with t3LastL0FailL1Hold := s.t3LastL0FailL1Hold + 1 }
                  else if l0Hold && !l1Hold then s := { s with t3LastL0HoldL1Fail := s.t3LastL0HoldL1Fail + 1 }
                  else s := { s with t3LastBothFail := s.t3LastBothFail + 1 }
                  if l1Rew then s := { s with t3LastL1Rew := s.t3LastL1Rew + 1 }
                  if l1Rew && l0Unchanged && l0Hold then
                    s := { s with t3LastBadCombo := s.t3LastBadCombo + 1 }
                    if gg0 < gg1 then s := { s with t3LastBadCombo_GG0LtGG1 := s.t3LastBadCombo_GG0LtGG1 + 1 }
                    if q1 < j0 then s := { s with t3LastBadCombo_qLtJ0 := s.t3LastBadCombo_qLtJ0 + 1 }
                    if s.firstT3LastBad.isNone then
                      s := { s with firstT3LastBad := some (ps, L, j1, q1, gg1, gg0) }
                | _ => pure ()
                -- T3 口径 2: L0 为最后已定块 row0L.dropLast 的末块（且向上离开）
                match a1Info with
                | some (z0, true) =>
                  let gg0 := z0.zZone.hull.hi
                  let j0 := a1End
                  let l0Hold := (xs.drop j0).all (fun seg => decide (gg0 < seg.range.lo))
                  let l0SettledUnchanged := row0Full[settledIdx]? == some j0
                  s := { s with t3SettledTotal := s.t3SettledTotal + 1 }
                  if gg1 ≥ gg0 then s := { s with t3SettledGG1GeGG0 := s.t3SettledGG1GeGG0 + 1 }
                  else s := { s with t3SettledGG1LtGG0 := s.t3SettledGG1LtGG0 + 1 }
                  if l0Hold && l1Hold then s := { s with t3SettledBothHold := s.t3SettledBothHold + 1 }
                  else if !l0Hold && l1Hold then
                    s := { s with t3SettledL0FailL1Hold := s.t3SettledL0FailL1Hold + 1 }
                    if s.firstT3L0FailL1Hold.isNone then
                      s := { s with firstT3L0FailL1Hold := some (ps, L, gg1, gg0) }
                  else if l0Hold && !l1Hold then
                    s := { s with t3SettledL0HoldL1Fail := s.t3SettledL0HoldL1Fail + 1 }
                    if s.firstT3L0HoldL1Fail.isNone then
                      s := { s with firstT3L0HoldL1Fail := some (ps, L, gg1, gg0) }
                  else s := { s with t3SettledBothFail := s.t3SettledBothFail + 1 }
                  if l1Rew then s := { s with t3SettledL1Rew := s.t3SettledL1Rew + 1 }
                  if l1Rew && l0SettledUnchanged && l0Hold then
                    s := { s with t3SettledBadCombo := s.t3SettledBadCombo + 1 }
                    if gg0 < gg1 then s := { s with t3SettledBadCombo_GG0LtGG1 := s.t3SettledBadCombo_GG0LtGG1 + 1 }
                    if q1 < j0 then s := { s with t3SettledBadCombo_qLtJ0 := s.t3SettledBadCombo_qLtJ0 + 1 }
                    if s.firstT3SettledBad.isNone then
                      s := { s with firstT3SettledBad := some (ps, L, j1, q1, gg1, gg0) }
                  -- 核验安全组合：GG1 <= GG0 且 j0 <= q1 且 l0Hold -> !l1Rew
                  if gg1 ≤ gg0 && j0 ≤ q1 && l0Hold && l1Rew then
                    s := { s with t3SettledSafeRuleFail := s.t3SettledSafeRuleFail + 1 }
                | _ => pure ()
          | _, _ => pure ()
        | _, _ => pure ()
  return s

def printStats (tag : String) (s : TenorStats) (ms : Nat) : IO Unit := do
  IO.println s!"[{tag}] seqs={s.seqs} hasL1>=3={s.hasLayer1Seg3} ms={ms}"
  IO.println s!"  T1: centers={s.t1Centers} canonCenters={s.t1CanonicalCenters} canonFail={s.t1CanonicalZZoneFail} | blockHead={s.t1PairsBlockHead}/{s.t1ZZoneFailBlockHead} allBlock={s.t1PairsAllBlock}/{s.t1ZZoneFailAllBlock} anyL0={s.t1PairsAnyL0}/{s.t1ZZoneFailAnyL0} | zoneFail={s.t1ZoneFailAnyL0} sameDir={s.t1SameDirChecked}/{s.t1SameDirFail} allSameDir={s.t1AllSameDirChecked}/{s.t1AllSameDirFail}"
  IO.println s!"  T2: premUp={s.t2PremUp} | A1(dropLast): gt={s.t2A1Gt} eq={s.t2A1Eq} lt={s.t2A1Lt} | A2(10): gt={s.t2A2Gt} eq={s.t2A2Eq} lt={s.t2A2Lt} | A3(j1-1): gt={s.t2A3Gt} eq={s.t2A3Eq} lt={s.t2A3Lt} sameDirLt={s.t2A3SameDirLt} | A4(last): gt={s.t2A4Gt} eq={s.t2A4Eq} lt={s.t2A4Lt}"
  IO.println s!"  T2-prot: checked={s.t2ProtChecked} strict>GG1_fail={s.t2ProtStrictFail} >=GG1_fail={s.t2ProtGeFail} skipQ_fail={s.t2ProtSkipQFail} >ZG1_fail={s.t2ProtGtZGFail}"
  IO.println s!"  T3-last: total={s.t3LastTotal} (GG1>=GG0:{s.t3LastGG1GeGG0} <:{s.t3LastGG1LtGG0}) | bothH={s.t3LastBothHold} L0F_L1H={s.t3LastL0FailL1Hold} L0H_L1F={s.t3LastL0HoldL1Fail} bothF={s.t3LastBothFail} | L1Rew={s.t3LastL1Rew} bad={s.t3LastBadCombo} (GG0<GG1:{s.t3LastBadCombo_GG0LtGG1} q<j0:{s.t3LastBadCombo_qLtJ0})"
  IO.println s!"  T3-settled: total={s.t3SettledTotal} (GG1>=GG0:{s.t3SettledGG1GeGG0} <:{s.t3SettledGG1LtGG0}) | bothH={s.t3SettledBothHold} L0F_L1H={s.t3SettledL0FailL1Hold} L0H_L1F={s.t3SettledL0HoldL1Fail} bothF={s.t3SettledBothFail} | L1Rew={s.t3SettledL1Rew} bad={s.t3SettledBadCombo} (GG0<GG1:{s.t3SettledBadCombo_GG0LtGG1} q<j0:{s.t3SettledBadCombo_qLtJ0}) safeFail={s.t3SettledSafeRuleFail}"
  match s.firstT1Fail with
  | some x => IO.println s!"  firstT1Fail={x}"
  | none => pure ()
  match s.firstT1CanonFail with
  | some x => IO.println s!"  firstT1CanonFail={x}"
  | none => pure ()
  match s.firstT2A1Lt with
  | some x => IO.println s!"  firstT2A1Lt={x}"
  | none => pure ()
  match s.firstT2A1Gt with
  | some x => IO.println s!"  firstT2A1Gt={x}"
  | none => pure ()
  match s.firstT2A3Lt with
  | some x => IO.println s!"  firstT2A3Lt={x}"
  | none => pure ()
  match s.firstT2GeFail with
  | some x => IO.println s!"  firstT2GeFail={x}"
  | none => pure ()
  match s.firstT2SkipQFail with
  | some x => IO.println s!"  firstT2SkipQFail={x}"
  | none => pure ()
  match s.firstT3LastBad with
  | some x => IO.println s!"  firstT3LastBad={x}"
  | none => pure ()
  match s.firstT3SettledBad with
  | some x => IO.println s!"  firstT3SettledBad={x}"
  | none => pure ()
  (← IO.getStdout).flush

/-- 3 至 hi 段全量穷举（用于 3..9 段全量验证）。 -/
def runExact (lo hi : Nat) : IO Unit := do
  for n in [lo : hi + 1] do
    let t0 ← IO.monoMsNow
    let ref ← IO.mkRef ({} : TenorStats)
    zigzagSpace.visit n fun key _ xs => do
      ref.modify fun st => checkAllOne st key xs true
    let s ← ref.get
    let t1 ← IO.monoMsNow
    printStats s!"Exact n={n}" s (t1 - t0)

/-- 判断 3 个相邻点 `p0..p3` 构成的三段是否成核，且第 4 段 `p3..p4` 脱核（10 段完备三块前件剪枝）。 -/
def isThreeBreakAt (key : Array Nat) (i : Nat) : Bool :=
  let p0 := key[i]!; let p1 := key[i + 1]!; let p2 := key[i + 2]!; let p3 := key[i + 3]!; let p4 := key[i + 4]!
  let lo0 := min p0 p1; let hi0 := max p0 p1
  let lo1 := min p1 p2; let hi1 := max p1 p2
  let lo2 := min p2 p3; let hi2 := max p2 p3
  let lo3 := min p3 p4; let hi3 := max p3 p4
  let zd := max (max lo0 lo1) lo2
  let zg := min (min hi0 hi1) hi2
  zd ≤ zg && (zg < lo3 || hi3 < zd)

/-- 10 段完备前件剪枝全量枚举（只保留满足 `0..3`、`3..6`、`6..9` 均三段脱核的稠密序型，
可按 `firstLo firstHi` 分片并行）。 -/
def runExact10Pruned (firstLo firstHi : Nat) : IO Unit := do
  let n := 10
  let t0 ← IO.monoMsNow
  let ref ← IO.mkRef ({} : TenorStats)
  let visited ← IO.mkRef (0 : Nat)
  let rec visit (remaining : Nat) (key : Array Nat) (prev used top seen : Nat) (up : Bool) : IO Unit := do
    if top + 1 - seen > remaining then return
    -- 剪枝点 1: key.size == 5 (已有 4 段 0..4)，必须 0..3 成核且 xs[3] 脱核
    if key.size == 5 && !isThreeBreakAt key 0 then return
    -- 剪枝点 2: key.size == 8 (已有 7 段 0..7)，必须 3..6 成核且 xs[6] 脱核
    if key.size == 8 && !isThreeBreakAt key 3 then return
    match remaining with
    | 0 =>
      if !isThreeBreakAt key 6 then return
      visited.modify (· + 1)
      let xs := Chan.Proofs.CanonicalTower.prices key.toList
      ref.modify fun st => checkAllOne st key xs true
    | k + 1 =>
      let low := if up then prev + 1 else 0
      let high := if up then min (n + 1) (seen + k + 1) else prev
      for x in [low : high] do
        let bit := 1 <<< x
        let fresh := used &&& bit == 0
        if fresh || top + 1 - seen ≤ k then
          visit k (key.push x) x (used ||| bit) (max top x)
            (if fresh then seen + 1 else seen) (!up)
  for a in [firstLo : min (n + 1) firstHi] do
    for b in [:n + 1] do
      if a != b then
        visit (n - 1) #[a, b] b (1 <<< a ||| 1 <<< b) (max a b) 2 (b < a)
  let s ← ref.get
  let v ← visited.get
  let t1 ← IO.monoMsNow
  IO.println s!"[Exact10-pruned {firstLo}..{firstHi}] passed_prune={v}"
  printStats s!"Exact10-pruned {firstLo}..{firstHi}" s (t1 - t0)

/-- 随机抽样核验（12..17、15/17/22 及更长序列）。 -/
def runRandom (lens : List Nat) (samples : Nat) (seed0 : UInt64) (doT1 : Bool := true) : IO Unit := do
  let mut rng := seed0
  for n in lens do
    let t0 ← IO.monoMsNow
    let mut s : TenorStats := {}
    for _ in [0 : samples] do
      let (ps, rng') := genRandomZigzag n rng
      rng := rng'
      let xs := Chan.Proofs.CanonicalTower.prices ps.toList
      s := checkAllOne s ps xs doT1
    let t1 ← IO.monoMsNow
    printStats s!"Random n={n} x{samples} seed={seed0}" s (t1 - t0)

end ChanLabTools.TowerTenor
