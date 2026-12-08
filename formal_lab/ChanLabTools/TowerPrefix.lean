module

public import ChanLab.Proved.Tower.Prefix
public import ChanLabTools.SmallModel

/-!
# 规范塔第 0 层已确认比例与延拓改写率的读数工具（#2634）

用法（在 `formal_lab/` 下，先 `lake build ChanLabTools`）：
`printf 'import ChanLabTools.TowerPrefix\n#eval ChanLabTools.TowerPrefix.census 4 7\n' | lake env lean --stdin`
长统计用分片入口 `fastShard <段数> <规则名> <首价位> <输出文件>`，每次一片、结果追加写文件，
避免单次长时间占用 Lean 槽。

对 `zigzag` 空间每个长度 `n` 的全部稠密序型、三条现行规则分别统计：
1. 第 0 层 `walkRow` 切点总数与其中已确认（`confirmedRow`）切点数；
2. 去掉最后一段后第 0 层 `walkRow` 不再是原序型 `walkRow` 前缀（即被延拓改写）的序型数；
3. 一致性核对：去掉最后一段后的 `confirmedRow` 不是原序型 `walkRow` 前缀的序型数（按定理应为 0）；
4. 每条规则在该长度下字典序最先的改写见证 `(价位, 短行, 长行, 短已确认行)`，
   以及短序列已确认行非空时字典序最先的改写见证。
-/

@[expose] public section

namespace ChanLabTools.TowerPrefix

open Chan.Defs.Alt Chan.Defs.Level ChanLab.Tower ChanLabTools.SmallModel

/-- 三条现行规则。 -/
def rules : Array (String × BlockRule.{0}) := #[
  ("carry", carryNineRule CarryNineParams.default),
  ("nocap", noCapRule),
  ("same0", sameLevelRule 0 (carryNineRule CarryNineParams.default))
]

/-- 单个长度、单条规则的统计结果。 -/
structure Tally where
  total : Nat := 0
  cuts : Nat := 0
  confirmed : Nat := 0
  seqAllConfirmed : Nat := 0
  rewritten : Nat := 0
  violations : Nat := 0
  witness : Option (List Nat × List Nat × List Nat × List Nat) := none
  witnessConfirmed : Option (List Nat × List Nat × List Nat × List Nat) := none

/-- 统计长度 `n` 的全部序型。 -/
def censusLength (n : Nat) : IO Unit := do
  for (name, r) in rules do
    let t0 ← IO.monoMsNow
    let ref ← IO.mkRef ({} : Tally)
    visitZigzag n fun key _ => do
      let ps := key.toList
      let xs := Chan.Proofs.CanonicalTower.prices ps
      let short := xs.dropLast
      let w := walkRow r 0 xs [] 0
      let c := confirmedRow r 0 xs
      let ws := walkRow r 0 short [] 0
      let cs := confirmedRow r 0 short
      let rw := !(ws.isPrefixOf w)
      let bad := !(cs.isPrefixOf w)
      ref.modify fun t => { t with
        total := t.total + 1
        cuts := t.cuts + w.length
        confirmed := t.confirmed + c.length
        seqAllConfirmed := t.seqAllConfirmed + (if c.length == w.length then 1 else 0)
        rewritten := t.rewritten + (if rw then 1 else 0)
        violations := t.violations + (if bad then 1 else 0)
        witness := if rw && t.witness.isNone then some (ps, ws, w, cs) else t.witness }
    let t ← ref.get
    let t1 ← IO.monoMsNow
    IO.println s!"len={n} rule={name} seqs={t.total} cuts={t.cuts} confirmed={t.confirmed} allConfirmedSeqs={t.seqAllConfirmed} rewrittenOnDropLast={t.rewritten} violations={t.violations} ms={t1 - t0} witness={repr t.witness}"

/-- 依次统计长度 `lo` 到 `hi`（直接调用 `walkRow` 与 `confirmedRow`，慢口径）。 -/
def census (lo hi : Nat) : IO Unit := do
  for n in [lo : hi + 1] do
    censusLength n

/-! ## 快口径：语义同 `walkRow`/`confirmedRow`，供 8、9 段读数

每步只算一次全部块尾评分并取唯一最大者（与 `winners` 的「`ends` 中按 `preferred` 过滤」同义）；
九段规则每步先缓存 `carryClass` 的各块尾类别，评分按 `carryScore` 的定义由缓存读出。
去掉末段的序列按保序不变性换成稠密排名后查上一长度的结果表。
快口径须先在 3 到 7 段上与慢口径 `census` 逐数对齐。 -/

/-- 规则在固定上下文下对全部块尾 `0..xs.length` 的评分。 -/
def rankVec (name : String) (r : BlockRule.{0}) (xs : List (Seg Nat)) (past : List Nat)
    (i : Nat) : Array (Option Nat) :=
  if name == "carry" then
    let p := CarryNineParams.default
    let cls := ((List.range (xs.length + 1)).map fun t => carryClass p xs past i t).toArray
    (List.range (xs.length + 1)).toArray.map fun j =>
      match cls[j]! with
      | some 1 => some (if (cls.extract 0 j).any (· == some 1) then 1 else 2)
      | some 0 => some 0
      | _ => none
  else
    (List.range (xs.length + 1)).toArray.map fun j => r.rank 0 xs past i j

/-- 快口径行走：返回各步块尾及其确认标志。 -/
def fastWalk (name : String) (r : BlockRule.{0}) (xs : List (Seg Nat)) : List (Nat × Bool) :=
  go xs.length [] 0
where
  go : Nat → List Nat → Nat → List (Nat × Bool)
    | 0, _, _ => []
    | fuel + 1, past, i =>
      let rv := rankVec name r xs past i
      let ends := ((List.range (xs.length + 1)).filterMap fun j =>
        if i < j then (rv[j]!).map (fun sc => (j, sc)) else none)
      match ends with
      | [] => []
      | _ =>
        let m := ends.foldl (fun acc p => max acc p.2) 0
        match ends.filter (fun p => p.2 == m) with
        | [(j, _)] => (j, r.confirmed 0 xs past i j) :: go fuel (i :: past) j
        | _ => []

/-- 稠密排名。 -/
def denseKey (ps : List Nat) : List Nat :=
  let vals := (ps.eraseDups.mergeSort (· ≤ ·))
  ps.map fun v => vals.idxOf v

/-- 快口径统计：`prev` 是上一长度的稠密键到行走结果的表，返回本长度的表。 -/
def fastLength (n : Nat) (name : String) (r : BlockRule.{0})
    (prev : Std.HashMap (List Nat) (List (Nat × Bool))) :
    IO (Std.HashMap (List Nat) (List (Nat × Bool))) := do
  let t0 ← IO.monoMsNow
  let ref ← IO.mkRef ({} : Tally)
  let tab ← IO.mkRef ({} : Std.HashMap (List Nat) (List (Nat × Bool)))
  let miss ← IO.mkRef (0 : Nat)
  visitZigzag n fun key _ => do
    let ps := key.toList
    let xs := Chan.Proofs.CanonicalTower.prices ps
    let fw := fastWalk name r xs
    tab.modify (·.insert ps fw)
    let sk := denseKey ps.dropLast
    let fs ← match prev.get? sk with
      | some v => pure v
      | none => do
        miss.modify (· + 1)
        pure (fastWalk name r (Chan.Proofs.CanonicalTower.prices ps.dropLast))
    let w := fw.map Prod.fst
    let c := (fw.takeWhile Prod.snd).map Prod.fst
    let ws := fs.map Prod.fst
    let cs := (fs.takeWhile Prod.snd).map Prod.fst
    let rw := !(ws.isPrefixOf w)
    let bad := !(cs.isPrefixOf w)
    ref.modify fun t => { t with
      total := t.total + 1
      cuts := t.cuts + w.length
      confirmed := t.confirmed + c.length
      seqAllConfirmed := t.seqAllConfirmed + (if c.length == w.length then 1 else 0)
      rewritten := t.rewritten + (if rw then 1 else 0)
      violations := t.violations + (if bad then 1 else 0)
      witness := if rw && t.witness.isNone then some (ps, ws, w, cs) else t.witness
      witnessConfirmed := if rw && !cs.isEmpty && t.witnessConfirmed.isNone then some (ps, ws, w, cs)
        else t.witnessConfirmed }
  let t ← ref.get
  let t1 ← IO.monoMsNow
  IO.println s!"len={n} rule={name} seqs={t.total} cuts={t.cuts} confirmed={t.confirmed} allConfirmedSeqs={t.seqAllConfirmed} rewrittenOnDropLast={t.rewritten} violations={t.violations} cacheMiss={← miss.get} ms={t1 - t0} witness={repr t.witness} witnessConfirmed={repr t.witnessConfirmed}"
  (← IO.getStdout).flush
  tab.get

/-- 快口径依次统计长度 `lo` 到 `hi`（`lo ≥ 2`），只跑名为 `only` 的规则（空串为全部）。 -/
def fastCensus (lo hi : Nat) (only : String := "") : IO Unit := do
  for (name, r) in rules do
    if only == "" || only == name then
      let mut prev : Std.HashMap (List Nat) (List (Nat × Bool)) := {}
      for n in [lo - 1 : hi + 1] do
        let tab ← (if n + 1 == lo then do
          let tab ← IO.mkRef ({} : Std.HashMap (List Nat) (List (Nat × Bool)))
          visitZigzag n fun key _ => do
            tab.modify (·.insert key.toList (fastWalk name r (Chan.Proofs.CanonicalTower.prices key.toList)))
          tab.get
        else fastLength n name r prev)
        prev := tab

/-- 分片口径：只统计首价位为 `first` 的长度 `n` 序型，去末段序列直接重算（不查表），
结果一行追加到 `out`。供长任务拆成多次短运行。 -/
def fastShard (n : Nat) (name : String) (first : Nat) (out : System.FilePath) : IO Unit := do
  let some (_, r) := rules.find? (·.1 == name) | throw (IO.userError s!"未知规则 {name}")
  let t0 ← IO.monoMsNow
  let ref ← IO.mkRef ({} : Tally)
  visitZigzag n fun key _ => do
    if key[0]! == first then
      let ps := key.toList
      let fw := fastWalk name r (Chan.Proofs.CanonicalTower.prices ps)
      let fs := fastWalk name r (Chan.Proofs.CanonicalTower.prices ps.dropLast)
      let w := fw.map Prod.fst
      let c := (fw.takeWhile Prod.snd).map Prod.fst
      let ws := fs.map Prod.fst
      let cs := (fs.takeWhile Prod.snd).map Prod.fst
      let rw := !(ws.isPrefixOf w)
      let bad := !(cs.isPrefixOf w)
      ref.modify fun t => { t with
        total := t.total + 1
        cuts := t.cuts + w.length
        confirmed := t.confirmed + c.length
        seqAllConfirmed := t.seqAllConfirmed + (if c.length == w.length then 1 else 0)
        rewritten := t.rewritten + (if rw then 1 else 0)
        violations := t.violations + (if bad then 1 else 0)
        witness := if rw && t.witness.isNone then some (ps, ws, w, cs) else t.witness
        witnessConfirmed := if rw && !cs.isEmpty && t.witnessConfirmed.isNone then some (ps, ws, w, cs)
          else t.witnessConfirmed }
  let t ← ref.get
  let t1 ← IO.monoMsNow
  let h ← IO.FS.Handle.mk out .append
  h.putStrLn s!"len={n} rule={name} first={first} seqs={t.total} cuts={t.cuts} confirmed={t.confirmed} allConfirmedSeqs={t.seqAllConfirmed} rewrittenOnDropLast={t.rewritten} violations={t.violations} ms={t1 - t0} witness={repr t.witness} witnessConfirmed={repr t.witnessConfirmed}"
  h.flush

end ChanLabTools.TowerPrefix
