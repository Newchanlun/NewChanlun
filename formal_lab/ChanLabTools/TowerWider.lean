module

public import ChanLab.Proved.Tower.WiderConfirm
public import ChanLabTools.SmallModel
public import ChanLabTools.TowerPrefix

/-!
# 默认九段规则更宽确认条件读数工具（#2634）

用法（在 `formal_lab/` 下，先 `lake build --wfail ChanLabTools`）：
1. 4 到 7 段慢快对拍与全量统计：
   `printf 'import ChanLabTools.TowerWider\n#eval ChanLabTools.TowerWider.censusExact 4 7\n' | lake env lean --stdin`
2. 任意长度分片统计（供 8、9 段多进程并行，按首价位 `first % shardCount == shardIdx` 分片）：
   `printf 'import ChanLabTools.TowerWider\n#eval ChanLabTools.TowerWider.censusShard 9 0 4\n' | lake env lean --stdin`

统计口径：在 `zigzag` 空间的全部稠密序型上，针对默认九段规则 `carryNineRule CarryNineParams.default`，
对比第 0 层规范行 `walkRow`、原已确认行 `confirmedRow` 与更宽已确认行 `widerConfirmedRow` 的切点覆盖数。
-/

@[expose] public section

namespace ChanLabTools.TowerWider

open Chan.Defs.Alt Chan.Defs.Level ChanLab.Tower ChanLabTools.SmallModel

/-- 默认九段规则。 -/
def carryDefault : BlockRule.{0} := carryNineRule CarryNineParams.default

/-- 单个长度或分片的统计计数。 -/
structure WiderTally where
  seqs : Nat := 0
  cuts : Nat := 0
  oldConfirmed : Nat := 0
  widerConfirmed : Nat := 0
  oldAllSeqs : Nat := 0
  widerAllSeqs : Nat := 0
  strictlyWiderSeqs : Nat := 0
  mismatches : Nat := 0

/-- 快口径行走：单步共用 `carryClass` 缓存，返回每步的 `(块尾, 原确认, 更宽确认)`。 -/
def fastWiderWalk (xs : List (Seg Nat)) : List (Nat × Bool × Bool) :=
  go xs.length [] 0
where
  go : Nat → List Nat → Nat → List (Nat × Bool × Bool)
    | 0, _, _ => []
    | fuel + 1, past, i =>
      let p := CarryNineParams.default
      let cls := ((List.range (xs.length + 1)).map fun t => carryClass p xs past i t).toArray
      let rv := (List.range (xs.length + 1)).toArray.map fun j =>
        match cls[j]! with
        | some 1 => some (if (cls.extract 0 j).any (· == some 1) then 1 else 2)
        | some 0 => some 0
        | _ => none
      let ends := (List.range (xs.length + 1)).filterMap fun j =>
        if i < j then (rv[j]!).map (fun sc => (j, sc)) else none
      match ends with
      | [] => []
      | _ =>
        let m := ends.foldl (fun acc q => max acc q.2) 0
        match ends.filter (fun q => q.2 == m) with
        | [(j, sc)] =>
          let oldC := (sc == 2) ||
            (atCarryCap p xs i j && !(cls.extract 0 j).any (· == some 1))
          let widerC := oldC || isShortThreeBreak xs i j
          (j, oldC, widerC) :: go fuel (i :: past) j
        | _ => []

/-- 慢口径与快口径逐条对拍并统计长度 `lo` 到 `hi`。 -/
def censusExact (lo hi : Nat) : IO Unit := do
  for n in [lo : hi + 1] do
    let t0 ← IO.monoMsNow
    let ref ← IO.mkRef ({} : WiderTally)
    visitZigzag n fun key _ => do
      let xs := Chan.Proofs.CanonicalTower.prices key.toList
      let w := walkRow carryDefault 0 xs [] 0
      let oc := confirmedRow carryDefault 0 xs
      let wc := widerConfirmedRow 0 xs
      let fw := fastWiderWalk xs
      let fwW := fw.map Prod.fst
      let fwO := (fw.takeWhile (fun t => t.2.1)).map Prod.fst
      let fwN := (fw.takeWhile (fun t => t.2.2)).map Prod.fst
      let mis := fwW != w || fwO != oc || fwN != wc
      ref.modify fun t => { t with
        seqs := t.seqs + 1
        cuts := t.cuts + w.length
        oldConfirmed := t.oldConfirmed + oc.length
        widerConfirmed := t.widerConfirmed + wc.length
        oldAllSeqs := t.oldAllSeqs + (if oc.length == w.length then 1 else 0)
        widerAllSeqs := t.widerAllSeqs + (if wc.length == w.length then 1 else 0)
        strictlyWiderSeqs := t.strictlyWiderSeqs + (if wc.length > oc.length then 1 else 0)
        mismatches := t.mismatches + (if mis then 1 else 0) }
    let t ← ref.get
    let t1 ← IO.monoMsNow
    IO.println s!"exact len={n} seqs={t.seqs} cuts={t.cuts} oldConfirmed={t.oldConfirmed} widerConfirmed={t.widerConfirmed} oldAllSeqs={t.oldAllSeqs} widerAllSeqs={t.widerAllSeqs} strictlyWiderSeqs={t.strictlyWiderSeqs} mismatches={t.mismatches} ms={t1 - t0}"
    (← IO.getStdout).flush

/-- 快口径分片统计：按首价位 `key[0]! % shardCount == shardIdx` 划分长度 `n` 的全部 `zigzag` 序型。 -/
def censusShard (n shardIdx shardCount : Nat) : IO Unit := do
  let t0 ← IO.monoMsNow
  let ref ← IO.mkRef ({} : WiderTally)
  visitZigzag n fun key _ => do
    if key[0]! % shardCount == shardIdx then
      let xs := Chan.Proofs.CanonicalTower.prices key.toList
      let fw := fastWiderWalk xs
      let wLen := fw.length
      let oLen := (fw.takeWhile (fun t => t.2.1)).length
      let nLen := (fw.takeWhile (fun t => t.2.2)).length
      let bad := oLen > nLen || nLen > wLen
      ref.modify fun t => { t with
        seqs := t.seqs + 1
        cuts := t.cuts + wLen
        oldConfirmed := t.oldConfirmed + oLen
        widerConfirmed := t.widerConfirmed + nLen
        oldAllSeqs := t.oldAllSeqs + (if oLen == wLen then 1 else 0)
        widerAllSeqs := t.widerAllSeqs + (if nLen == wLen then 1 else 0)
        strictlyWiderSeqs := t.strictlyWiderSeqs + (if nLen > oLen then 1 else 0)
        mismatches := t.mismatches + (if bad then 1 else 0) }
  let t ← ref.get
  let t1 ← IO.monoMsNow
  IO.println s!"shard len={n} shard={shardIdx}/{shardCount} seqs={t.seqs} cuts={t.cuts} oldConfirmed={t.oldConfirmed} widerConfirmed={t.widerConfirmed} oldAllSeqs={t.oldAllSeqs} widerAllSeqs={t.widerAllSeqs} strictlyWiderSeqs={t.strictlyWiderSeqs} bad={t.mismatches} ms={t1 - t0}"
  (← IO.getStdout).flush

end ChanLabTools.TowerWider
