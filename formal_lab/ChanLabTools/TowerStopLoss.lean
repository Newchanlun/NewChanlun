module

public import ChanLab.Proved.Tower.RewriteDynamics
public import ChanLabTools.SmallModel
public import ChanLabTools.TowerSettled
public import ChanLabTools.TowerRewrite

/-!
# 结构止损位与信号失效证伪与读数工具（#2634 猜想第二批甲）

本模块不入研究库台账，提供第二批甲五条猜想（含原陈述、锐度测试与修正陈述）的可求值核验与统计入口：
1. 猜想 1（结构保护价位）：核验离开段后全部段严格高于 `GG`（向上）/低于 `DD`（向下）的 0 失败性，
   并同时测 `≥ GG`、`> ZG`、仅排除回试段终点 `p[j+2:] > GG` 与前枢较短窗口 `GG_3` 的锐度反例；
2. 猜想 2（跌回中枢即三买失败）：核验原陈述、终局后反例，以及修正形式（紧接回调 `ys[j+2]` 与后枢延伸期触及 `GG` 且满足 `blockExtWithin 9`）；
3. 猜想 3（三买三卖不撤销）：核验 `departureIndex?`、`thirdAt`、`firstShapeIndex?` 与首块 `zMax` 窗口保持；
4. 猜想 4（切点定下后相邻中枢关系）：统计终局相邻块对在五种 `RelPos` 下的出现比例，区分前块类型（`ord_3`、`ord_4..8`、`up_nine`、`up_p2`），并核验修正定理（4..8 段脱核普通块 + `blockExtWithin 9` 下仅出现 `separatedUp`/`separatedDown`）；
5. 猜想 5（失效后切点最远挪动 `D`）：统计单步与整行改写最大跳距与达到 `D = 10` 的样例。
-/

@[expose] public section

namespace ChanLabTools.TowerStopLoss

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.CanonicalTower
open ChanLab.Tower ChanLabTools.SmallModel ChanLabTools.TowerSettled ChanLabTools.TowerRewrite

/-- 提取块的末枢（普通块与九段封顶取主窗口；途径二升级块取其后枢窗口）。 -/
def blockLastCenter? (xs : List (Seg Nat)) (i j : Nat) : Option (Center Nat × String) :=
  match firstSeedFrom xs i with
  | none => none
  | some s =>
    match carryClass CarryNineParams.default xs [] i j with
    | some 0 =>
      (Center.window? xs s j).map fun z => (z, s!"ord_{j - s}")
    | some 1 =>
      if j == s + 9 then
        match Center.window? xs s j with
        | some z => some (z, "up_nine")
        | none => none
      else
        let xs1 := xs.take j
        let found := (List.range 7).findSome? fun extra =>
          match Center.window? xs1 s (s + 3 + extra) with
          | none => none
          | some za =>
            match za.departureIndex? .up xs1 <|> za.departureIndex? .down xs1 with
            | none => none
            | some ka =>
              match firstSeedFrom xs1 (ka + 1) with
              | none => none
              | some na =>
                match Center.window? xs1 na j with
                | some nb =>
                  if decide (nb.cover.length ≤ 9) && expandsWith za nb then some nb else none
                | none => none
        found.map fun nb => (nb, "up_p2")
    | _ => none

/-- 提取块的首枢最大窗口（块内与九段内）。 -/
def blockFirstCenterMax? (xs : List (Seg Nat)) (i j : Nat) : Option (Center Nat) :=
  match firstSeedFrom xs i with
  | none => none
  | some s =>
    let er := min (extRun xs s) (min (j - s) 9)
    Center.window? xs s (s + er)

/-- 五种 `RelPos` 计数：`#[sepUp, sepDn, expUp, expDn, coresOv]`。 -/
def incRel (arr : Array Nat) (rp : RelPos) : Array Nat :=
  arr.modify (relCode rp) (· + 1)

/-- 全面证伪与读数累加器。 -/
structure Conj2Stats where
  seqs : Nat := 0
  c1PremUp : Nat := 0
  c1StrictGGFail : Nat := 0
  c1GeGGFail : Nat := 0
  c1GtZGFail : Nat := 0
  c1SkipBackFail : Nat := 0
  c1PremDn : Nat := 0
  c1StrictDDFail : Nat := 0
  c2Prem : Nat := 0
  c2Fail : Nat := 0
  c2SettledPrem : Nat := 0
  c2SettledFail : Nat := 0
  c2Fix2APrem : Nat := 0
  c2Fix2AFail : Nat := 0
  c2Fix2BPrem : Nat := 0
  c2Fix2BFail : Nat := 0
  c2BetweenRewritten : Nat := 0
  c3Checked : Nat := 0
  c3Fail : Nat := 0
  c4SettledPairs : Nat := 0
  c4RelMax : Array Nat := #[0, 0, 0, 0, 0]
  c4RelSeed : Array Nat := #[0, 0, 0, 0, 0]
  c4Ord3Rel : Array Nat := #[0, 0, 0, 0, 0]
  c4Ord48Rel : Array Nat := #[0, 0, 0, 0, 0]
  c4UpNineRel : Array Nat := #[0, 0, 0, 0, 0]
  c4UpP2Rel : Array Nat := #[0, 0, 0, 0, 0]
  c4FixOrd48Checked : Nat := 0
  c4FixOrd48Fail : Nat := 0
  c5HeadRew : Nat := 0
  c5MaxHeadJump : Nat := 0
  c5RowRew : Nat := 0
  c5MaxRowJump : Nat := 0
  firstC2Fail : Option (Array Nat × Nat × Nat) := none
  firstC1GeGG : Option (Array Nat × Nat × Nat × Nat) := none
  firstC4Exp : Option (Array Nat × Nat × Nat × String) := none
  firstC4Cores : Option (Array Nat × Nat × Nat × String) := none
  maxJumpEx : Option (Array Nat × Nat × Nat × Nat) := none

/-- 对单条段列核验全部五条猜想（所有前缀对 `(L, N)` 与完整行上的终局相邻块对）。 -/
def checkOne (st : Conj2Stats) (ps : Array Nat) (xs : List (Seg Nat)) : Conj2Stats := Id.run do
  let n := xs.length
  let mut s := { st with seqs := st.seqs + 1 }
  let rFull := fastRow xs
  let wFull := rFull.head?
  for L in [4 : n] do
    let pref := xs.take L
    let rL := fastRow pref
    match rL.head? with
    | none => pure ()
    | some j =>
      match wFull with
      | some j' =>
        if j' != j then
          let d := j' - j
          s := { s with
            c5HeadRew := s.c5HeadRew + 1
            c5MaxHeadJump := max s.c5MaxHeadJump d
            maxJumpEx := if d > s.c5MaxHeadJump then some (ps, L, j, j') else s.maxJumpEx }
      | none => pure ()
      let mut idx := 0
      for cL in rL do
        match rFull[idx]? with
        | some cF =>
          if cF != cL then
            s := { s with c5RowRew := s.c5RowRew + 1, c5MaxRowJump := max s.c5MaxRowJump (cF - cL) }
        | none => pure ()
        idx := idx + 1
      match firstSeedFrom pref 0 with
      | none => pure ()
      | some seed =>
        match Center.window? pref seed j with
        | none => pure ()
        | some zMax =>
          for dir in [Dir.up, Dir.down] do
            match zMax.departureIndex? dir pref with
            | none => pure ()
            | some k =>
              s := { s with c3Checked := s.c3Checked + 1 }
              let okDep := zMax.departureIndex? dir xs == some k
              let okThird := zMax.thirdAt dir xs k
              let okShape := zMax.firstShapeIndex? dir xs == some k
              let okWin := Center.window? xs seed j == some zMax
              if !(okDep && okThird && okShape && okWin) then
                s := { s with c3Fail := s.c3Fail + 1 }
          match pref[j]? with
          | none => pure ()
          | some leave =>
            let zd := zMax.core.lo
            let zg := zMax.core.hi
            let dd := zMax.zZone.hull.lo
            let gg := zMax.zZone.hull.hi
            if decide (zMax.leavesUp leave) && (zMax.departureIndex? .up pref).isSome then
              s := { s with c1PremUp := s.c1PremUp + 1 }
              let segsAfter := xs.drop j
              let allGtGG := segsAfter.all fun seg => decide (gg < seg.range.lo)
              let allGeGG := segsAfter.all fun seg => decide (gg ≤ seg.range.lo)
              let allGtZG := segsAfter.all fun seg => decide (zg < seg.range.lo)
              let ptsSkipBack := (ps.toList.drop (j + 2))
              let allSkipGtGG := !ptsSkipBack.isEmpty && ptsSkipBack.all fun p => decide (gg < p)
              let rew := wFull != some j
              if allGtGG && rew then s := { s with c1StrictGGFail := s.c1StrictGGFail + 1 }
              if allGeGG && rew then
                s := { s with
                  c1GeGGFail := s.c1GeGGFail + 1
                  firstC1GeGG := s.firstC1GeGG <|> some (ps, L, j, wFull.getD 0) }
              if allGtZG && rew then
                s := { s with c1GtZGFail := s.c1GtZGFail + 1, c2BetweenRewritten := s.c2BetweenRewritten + 1 }
              if allSkipGtGG && rew then s := { s with c1SkipBackFail := s.c1SkipBackFail + 1 }
              let entersCore := ptsSkipBack.any fun p => decide (zd ≤ p && p ≤ zg)
              if entersCore then
                s := { s with c2Prem := s.c2Prem + 1 }
                if !rew then
                  s := { s with
                    c2Fail := s.c2Fail + 1
                    firstC2Fail := s.firstC2Fail <|> some (ps, L, j) }
                if j + 10 ≤ n then
                  s := { s with c2SettledPrem := s.c2SettledPrem + 1 }
                  if !rew then s := { s with c2SettledFail := s.c2SettledFail + 1 }
              if j < seed + 9 && j + 3 ≤ n then
                match ps[j + 3]? with
                | some p3 =>
                  if p3 ≤ zg && blockExtWithin 9 (xs.extract 0 (j + 3)) then
                    s := { s with c2Fix2APrem := s.c2Fix2APrem + 1 }
                    if !rew then s := { s with c2Fix2AFail := s.c2Fix2AFail + 1 }
                | none => pure ()
              if j < seed + 9 then match firstSeedFrom xs j with
              | none => pure ()
              | some n0 =>
                let er := min (extRun xs n0) 9
                let mut hit2B := false
                for extra in [0 : (er - 2)] do
                  let m := n0 + 3 + extra
                  match Center.window? xs n0 m with
                  | some nxt =>
                    if nxt.zSegs.any (fun seg => decide (seg.range.lo ≤ gg)) &&
                        blockExtWithin 9 (xs.extract 0 m) then
                      hit2B := true
                  | none => pure ()
                if hit2B then
                  s := { s with c2Fix2BPrem := s.c2Fix2BPrem + 1 }
                  if !rew then s := { s with c2Fix2BFail := s.c2Fix2BFail + 1 }
            if decide (zMax.leavesDown leave) && (zMax.departureIndex? .down pref).isSome then
              s := { s with c1PremDn := s.c1PremDn + 1 }
              let segsAfter := xs.drop j
              let allLtDD := segsAfter.all fun seg => decide (seg.range.hi < dd)
              if allLtDD && (wFull != some j) then
                s := { s with c1StrictDDFail := s.c1StrictDDFail + 1 }
  if rFull.length ≥ 2 then
    let mut prev := 0
    let mut idx := 0
    for j1 in rFull do
      match rFull[idx + 1]? with
      | none => pure ()
      | some j2 =>
        if j1 + 10 ≤ n && j2 + 10 ≤ n then
          s := { s with c4SettledPairs := s.c4SettledPairs + 1 }
          match blockLastCenter? xs prev j1, blockFirstCenterMax? xs j1 j2 with
          | some (z1, kind1), some z2 =>
            let rp := relPos z1.zZone z2.zZone
            s := { s with c4RelMax := incRel s.c4RelMax rp }
            if kind1 == "ord_3" then s := { s with c4Ord3Rel := incRel s.c4Ord3Rel rp }
            else if kind1.startsWith "ord_" then s := { s with c4Ord48Rel := incRel s.c4Ord48Rel rp }
            else if kind1 == "up_nine" then s := { s with c4UpNineRel := incRel s.c4UpNineRel rp }
            else if kind1 == "up_p2" then s := { s with c4UpP2Rel := incRel s.c4UpP2Rel rp }
            if rp == .expansionUp || rp == .expansionDown then
              s := { s with firstC4Exp := s.firstC4Exp <|> some (ps, j1, j2, kind1) }
            if rp == .coresOverlap then
              s := { s with firstC4Cores := s.firstC4Cores <|> some (ps, j1, j2, kind1) }
            if kind1.startsWith "ord_" && kind1 != "ord_3" && kind1 != "ord_9" then
              if blockExtWithin 9 (xs.extract prev z2.stop) then
                s := { s with c4FixOrd48Checked := s.c4FixOrd48Checked + 1 }
                if rp != .separatedUp && rp != .separatedDown then
                  s := { s with c4FixOrd48Fail := s.c4FixOrd48Fail + 1 }
            match firstSeedFrom xs j1 with
            | some s2 =>
              match Center.window? xs s2 (s2 + 3) with
              | some z2s => s := { s with c4RelSeed := incRel s.c4RelSeed (relPos z1.zZone z2s.zZone) }
              | none => pure ()
            | none => pure ()
          | _, _ => pure ()
      prev := j1
      idx := idx + 1
  return s

def printStats (tag : String) (s : Conj2Stats) (ms : Nat) : IO Unit := do
  IO.println s!"[{tag}] seqs={s.seqs} ms={ms}"
  IO.println s!"  C1: up={s.c1PremUp} strict>GG_fail={s.c1StrictGGFail} >=GG_fail={s.c1GeGGFail} >ZG_fail={s.c1GtZGFail} skipBack_fail={s.c1SkipBackFail} | dn={s.c1PremDn} strict<DD_fail={s.c1StrictDDFail}"
  IO.println s!"  C2: prem={s.c2Prem} fail={s.c2Fail} | settled_prem={s.c2SettledPrem} settled_fail={s.c2SettledFail} | fix2A={s.c2Fix2APrem}/{s.c2Fix2AFail} fix2B={s.c2Fix2BPrem}/{s.c2Fix2BFail} | between_rew={s.c2BetweenRewritten}"
  IO.println s!"  C3: checked={s.c3Checked} fail={s.c3Fail}"
  IO.println s!"  C4: pairs={s.c4SettledPairs} relMax={s.c4RelMax} relSeed={s.c4RelSeed} | ord3={s.c4Ord3Rel} ord48={s.c4Ord48Rel} upNine={s.c4UpNineRel} upP2={s.c4UpP2Rel} | fix48={s.c4FixOrd48Checked}/{s.c4FixOrd48Fail}"
  IO.println s!"  C5: headRew={s.c5HeadRew} maxHeadJump={s.c5MaxHeadJump} | rowRew={s.c5RowRew} maxRowJump={s.c5MaxRowJump}"
  (← IO.getStdout).flush

/-- 全量穷举 `n` 段稠密共端交替序型。 -/
def runExact (lo hi : Nat) : IO Unit := do
  for n in [lo : hi + 1] do
    let t0 ← IO.monoMsNow
    let ref ← IO.mkRef ({} : Conj2Stats)
    zigzagSpace.visit n fun key _ xs => do
      ref.modify fun st => checkOne st key xs
    let s ← ref.get
    let t1 ← IO.monoMsNow
    printStats s!"Exact n={n}" s (t1 - t0)

/-- 随机抽样核验（支持 12..17 及更长序列）。 -/
def runRandom (lens : List Nat) (samples : Nat) (seed0 : UInt64) : IO Unit := do
  let mut rng := seed0
  for n in lens do
    let t0 ← IO.monoMsNow
    let mut s : Conj2Stats := {}
    for _ in [0 : samples] do
      let (ps, rng') := genRandomZigzag n rng
      rng := rng'
      let xs := Chan.Proofs.CanonicalTower.prices ps.toList
      s := checkOne s ps xs
    let t1 ← IO.monoMsNow
    printStats s!"Random n={n} x{samples} seed={seed0}" s (t1 - t0)

end ChanLabTools.TowerStopLoss
