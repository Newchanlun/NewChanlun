module

public import ChanLab.Proved.Tower.SettledConfirm
public import ChanLabTools.SmallModel
public import ChanLabTools.TowerSettled

/-!
# 九段规则块形状、第三类离开、奇偶律与末段延伸读数工具（#2634）

用法（在 `formal_lab/` 下，先 `lake build --wfail ChanLabTools`）：
1. 3 到 7 段全量对拍与四条猜想核对：
   `printf 'import ChanLabTools.TowerShape\n#eval ChanLabTools.TowerShape.checkExact 3 7\n' | lake env lean --stdin`
2. 12 到 17 段随机样本核对（可指定样本数与种子）：
   `printf 'import ChanLabTools.TowerShape\n#eval ChanLabTools.TowerShape.checkRandom [12, 15, 17] 200 263420261209\n' | lake env lean --stdin`
3. 核对单条折线在末段所有相对序型延伸下的撤销与保留情况：
   `printf 'import ChanLabTools.TowerShape\n#eval ChanLabTools.TowerShape.inspectLastExt [0, 2, 1, 4, 3]\n' | lake env lean --stdin`
-/

@[expose] public section

namespace ChanLabTools.TowerShape

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.CanonicalTower
open ChanLab.Tower ChanLabTools.SmallModel ChanLabTools.TowerSettled

/-- 末段安全追加判据。 -/
def isLiveSafeExtraTool {P : Type} [LinearOrder P] (xs : List (Seg P)) (i j : Nat) : Bool :=
  let p := CarryNineParams.default
  let r := carryNineRule p
  j == xs.length &&
    r.confirmed 0 xs [] i j &&
      (atCarryCap p xs i j || j < i + 10 || (Center.window? xs (j - 10) (j - 1)).isNone)

/-- 给定价位列表，枚举把末段终点沿其方向推远的所有相对序型位置。 -/
def allLastExtensions (ps : List Nat) : List (List Nat) :=
  let arr := ps.toArray
  if arr.size < 2 then []
  else
    let n := arr.size - 1
    let vals := (arr.toList.eraseDups).mergeSort (· ≤ ·)
    let mapped := arr.toList.map fun v =>
      let idx := (vals.findIdx? (· == v)).getD 0
      2 * idx + 2
    let mArr := mapped.toArray
    let prev := mArr[n - 1]!
    let last := mArr[n]!
    let lo := if prev < last then last else 1
    let hi := if prev < last then 2 * vals.length + 1 else last
    (List.range (hi + 1 - lo)).map fun off =>
      (mArr.set! n (lo + off)).toList

/-- 核对单条折线在全部末段延伸上的多确认切点撤销情况（返回 `(extra, revWalk, revSettled, fp, fn)`）。 -/
def checkLastExtOne (ps : List Nat) : Nat × Nat × Nat × Nat × Nat :=
  let xs := prices ps
  let sFull := settledConfirmedRow 0 xs
  let sDrop := settledConfirmedRow 0 xs.dropLast
  if sFull.length ≤ sDrop.length then (0, 0, 0, 0, 0)
  else
    let exts := allLastExtensions ps
    let modResults := exts.map fun mps =>
      let mxs := prices mps
      (walkRow carryDefault 0 mxs [] 0, settledConfirmedRow 0 mxs)
    go xs sFull sDrop modResults sDrop.length 0 0 0 0 0
where
  go (xs : List (Seg Nat)) (sFull sDrop : List Nat) (modResults : List (List Nat × List Nat))
      (idx extra revW revS fp fn : Nat) : Nat × Nat × Nat × Nat × Nat :=
    if idx < sFull.length then
      let pref := sFull.take (idx + 1)
      let isRevW := modResults.any fun (mw, _) => !pref.isPrefixOf mw
      let isRevS := modResults.any fun (_, ms) => !pref.isPrefixOf ms
      let startI := if idx == 0 then 0 else sFull[idx - 1]!
      let endJ := sFull[idx]!
      let pred := (idx == sDrop.length) && isLiveSafeExtraTool xs startI endJ
      let actualSurv := !isRevS
      go xs sFull sDrop modResults (idx + 1) (extra + 1)
        (if isRevW then revW + 1 else revW)
        (if isRevS then revS + 1 else revS)
        (if pred && !actualSurv then fp + 1 else fp)
        (if !pred && actualSurv then fn + 1 else fn)
    else (extra, revW, revS, fp, fn)
  termination_by sFull.length - idx

/-- 核对单条折线上的四条猜想（使用 Lean 真实定义）。 -/
structure CheckAcc where
  seqs : Nat := 0
  walkCuts : Nat := 0
  settledCuts : Nat := 0
  c1Ord : Nat := 0
  c1OrdBad : Nat := 0
  c1UpWin : Nat := 0
  c1MaxUp : Nat := 0
  c2Ge4 : Nat := 0
  c2Ge4Bad : Nat := 0
  c2Eq3 : Nat := 0
  c2Eq3Bad : Nat := 0
  c3Settled : Nat := 0
  c3OddBad : Nat := 0
  c4Extra : Nat := 0
  c4RevW : Nat := 0
  c4RevS : Nat := 0
  c4FP : Nat := 0
  c4FN : Nat := 0

def updateAcc (acc : CheckAcc) (ps : List Nat) (checkC4 : Bool) : CheckAcc := Id.run do
  let xs := prices ps
  let n := xs.length
  let p := CarryNineParams.default
  let mut a := { acc with seqs := acc.seqs + 1 }
  let w0 := walkRow carryDefault 0 xs [] 0
  let s0 := settledConfirmedRow 0 xs
  a := { a with walkCuts := a.walkCuts + w0.length, settledCuts := a.settledCuts + s0.length }
  for i in [0 : n] do
    match winners carryDefault 0 xs [] i with
    | [j] =>
      match carryScore p xs [] i j with
      | some 0 =>
        let blen := j - i
        a := { a with c1Ord := a.c1Ord + 1 }
        if blen < 3 || blen > 9 then
          a := { a with c1OrdBad := a.c1OrdBad + 1 }
      | some 1 | some 2 =>
        let blen := j - i
        a := { a with c1UpWin := a.c1UpWin + 1, c1MaxUp := max a.c1MaxUp blen }
      | _ => pure ()
    | _ => pure ()
    match firstSeedFrom xs i with
    | none => pure ()
    | some seed =>
      let j := seed + extRun xs seed
      if j < n then
        match Center.window? xs seed j with
        | some zMax =>
          let dep := zMax.departureIndex? .up xs <|> zMax.departureIndex? .down xs
          if j ≥ seed + 4 then
            a := { a with c2Ge4 := a.c2Ge4 + 1 }
            if dep != some (j - 1) then a := { a with c2Ge4Bad := a.c2Ge4Bad + 1 }
          else if j == seed + 3 then
            a := { a with c2Eq3 := a.c2Eq3 + 1 }
            if dep.isSome then a := { a with c2Eq3Bad := a.c2Eq3Bad + 1 }
          if j < seed + 9 && isSettledOrdinary xs i j then
            a := { a with c3Settled := a.c3Settled + 1 }
            if (j - seed) % 2 != 0 then a := { a with c3OddBad := a.c3OddBad + 1 }
        | none => pure ()
  if checkC4 then
    let (ex, rw, rs, fp, fn) := checkLastExtOne ps
    a := { a with
      c4Extra := a.c4Extra + ex, c4RevW := a.c4RevW + rw,
      c4RevS := a.c4RevS + rs, c4FP := a.c4FP + fp, c4FN := a.c4FN + fn }
  return a

/-- 在 `lo..hi` 段全量稠密序型上直接用 Lean 定义核对四条猜想。 -/
def checkExact (lo hi : Nat) : IO Unit := do
  for n in [lo : hi + 1] do
    let t0 ← IO.monoMsNow
    let accRef ← IO.mkRef ({} : CheckAcc)
    visitZigzag n fun key _ => do
      accRef.modify (fun a => updateAcc a key.toList true)
    let a ← accRef.get
    let t1 ← IO.monoMsNow
    IO.println s!"lean_exact len={n} seqs={a.seqs} walk={a.walkCuts} settled={a.settledCuts} c1Ord={a.c1Ord}(bad={a.c1OrdBad}) c1Up={a.c1UpWin}(max={a.c1MaxUp}) c2Ge4={a.c2Ge4}(bad={a.c2Ge4Bad}) c2Eq3={a.c2Eq3}(bad={a.c2Eq3Bad}) c3={a.c3Settled}(bad={a.c3OddBad}) c4Extra={a.c4Extra} revW={a.c4RevW} revS={a.c4RevS} fp={a.c4FP} fn={a.c4FN} ms={t1 - t0}"
    (← IO.getStdout).flush

/-- 在指定长度的随机样本上直接用 Lean 定义核对四条猜想。 -/
def checkRandom (lens : List Nat) (samples : Nat) (seed0 : UInt64) : IO Unit := do
  let mut st := seed0
  for n in lens do
    let t0 ← IO.monoMsNow
    let mut a : CheckAcc := {}
    for _ in [0 : samples] do
      let (ps, st') := genRandomZigzag n st
      st := st'
      a := updateAcc a ps.toList true
    let t1 ← IO.monoMsNow
    IO.println s!"lean_rand len={n} samples={samples} seed={seed0} walk={a.walkCuts} settled={a.settledCuts} c1Ord={a.c1Ord}(bad={a.c1OrdBad}) c1Up={a.c1UpWin}(max={a.c1MaxUp}) c2Ge4={a.c2Ge4}(bad={a.c2Ge4Bad}) c2Eq3={a.c2Eq3}(bad={a.c2Eq3Bad}) c3={a.c3Settled}(bad={a.c3OddBad}) c4Extra={a.c4Extra} revW={a.c4RevW} revS={a.c4RevS} fp={a.c4FP} fn={a.c4FN} ms={t1 - t0}"
    (← IO.getStdout).flush

/-- 检查单条折线在全部末段延伸下的行为。 -/
def inspectLastExt (ps : List Nat) : IO Unit := do
  let xs := prices ps
  let wFull := walkRow carryDefault 0 xs [] 0
  let sFull := settledConfirmedRow 0 xs
  let sDrop := settledConfirmedRow 0 xs.dropLast
  let (ex, rw, rs, fp, fn) := checkLastExtOne ps
  IO.println s!"ps={ps} walk={wFull} sDrop={sDrop} sFull={sFull} extra={ex} revW={rw} revS={rs} fp={fp} fn={fn}"

end ChanLabTools.TowerShape
