import Fm31Stmts

open Chan.Defs.Order Chan.Defs.Base Chan.Defs.Path
open Chan.Proofs.FractalBasics

def words {α : Type} (alphabet : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => (words alphabet n).flatMap fun tail => alphabet.map (· :: tail)

def prices (q : Nat) : List (Bar (Fin q)) :=
  (List.finRange q).flatMap fun lo => (List.finRange q).filterMap fun hi =>
    if ordered : lo ≤ hi then some ⟨lo, hi, ordered⟩ else none

def withMeta {q : Nat} (bar : Bar (Fin q)) (i tag : Nat) : MergedBar (Fin q) :=
  ⟨bar, ⟨tag, tag + 2, Nat.le_add_right ..⟩, i + 70, 100 - i⟩

def decorate {q : Nat} (profile : Nat) (h : List (Bar (Fin q))) : List (MergedBar (Fin q)) :=
  h.zipIdx |>.map fun (bar, i) =>
    if profile == 0 then MergedBar.singleton bar i
    else withMeta bar i ([5, 9, 9, 6, 9, 1, 1][i]!)

def bump (a : Array Nat) (slot : Nat) (flag : Bool := true) : Array Nat :=
  if flag then a.modify slot (· + 1) else a

def different {α : Type} [DecidableEq α] (x y : α) : Bool := decide (x ≠ y)

def countChanged (counts : List Nat) : Bool :=
  match counts with
  | [] => false
  | a :: xs => xs.any (· != a)

def countDecreased (counts : List Nat) : Bool :=
  (counts.zip counts.tail).any fun (x, y) => x > y

def mergedKeys := [
  "历史", "前缀对", "已存在输出位置前提", "已存在输出位置失配", "前缀失配",
  "延迟0对", "中心完整对象0失配", "累计0失配", "延迟1对", "中心完整对象1失配",
  "累计1失配", "中心对象全历史有值", "中心对象两侧有值", "累计随下标有变化历史",
  "累计随下标下降历史", "合并来源末端重复的分型中心历史", "端点等式对象数",
  "端点等式失配", "无末删必要的非空真延拓"]

def runMerged {q : Nat} (a : Array Nat) (h : List (MergedBar (Fin q))) : Array Nat := Id.run do
  let mut a := bump a 0
  let all := scanLocalFractals h
  let keys := all.map (·.middle.source.last)
  a := bump a 15 (keys.dedup.length != keys.length)
  for f in all do
    a := bump a 16
    match f.kind with
    | .top => a := bump a 17 (different f.extreme f.range.hi)
    | .bottom => a := bump a 17 (different f.extreme f.range.lo)
  let counts := (List.range (h.length + 1)).map (fm31MergedCountUpTo h)
  a := bump a 13 (countChanged counts)
  a := bump a 14 (countDecreased counts)
  for i in [:h.length + 1] do
    let xs := h.take i
    let ys := h.drop i
    let scanned := scanLocalFractals xs
    let extended := scanLocalFractals (xs ++ ys)
    a := bump a 1
    a := bump a 4 (different scanned (extended.take scanned.length))
    a := bump a 18 (!ys.isEmpty && different all (scanLocalFractals h.dropLast))
    for (f, j) in scanned.zipIdx do
      a := bump a 2
      a := bump a 3 (different extended[j]? (some f))
    if i < h.length then
      let old := h.take (i + 1)
      a := a |> (bump · 5) |> (bump · 6 (different (fm31MergedCenterAt old i) (fm31MergedCenterAt h i)))
        |> (bump · 7 (different (fm31MergedCountUpTo old i) (fm31MergedCountUpTo h i)))
    if i + 1 < h.length then
      let cut := h.take (i + 2)
      let left := fm31MergedCenterAt cut i
      let right := fm31MergedCenterAt h i
      a := a |> (bump · 8) |> (bump · 9 (different left right))
        |> (bump · 10 (different (fm31MergedCountUpTo cut i) (fm31MergedCountUpTo h i)))
        |> (bump · 11 right.isSome) |> (bump · 12 (left.isSome && right.isSome))
  return a

def rawKeys := [
  "历史", "前缀对", "落定前缀失配", "不去末根的前缀失配",
  "延迟0对", "原始有型0失配", "原始种类0失配", "原始极值0失配",
  "原始累计0失配", "落定右根0失配",
  "延迟1对", "原始有型1失配", "原始种类1失配", "原始极值1失配",
  "原始累计1失配", "落定右根1失配", "中心末端全历史有值", "中心末端两侧有值",
  "右根末端全历史有值", "右根末端两侧有值", "累计随下标有变化历史",
  "累计随下标下降历史", "中心键重复历史", "右根键重复历史", "归并来源末端不严格递增历史",
  "归并含分型历史", "落定含分型历史", "去扫描结果末项不等价的历史",
  "中心完整对象在延迟1改写"]

def runRaw {q : Nat} (p : InitIncludePolicy) (a : Array Nat) (h : List (Bar (Fin q))) : Array Nat := Id.run do
  let mut a := bump a 0
  let normalized := klineNormalize p h
  let all := scanLocalFractals normalized
  let settled := scanLocalFractals normalized.dropLast
  let centers := all.map (·.middle.source.last)
  let ends := settled.map (·.right.source.last)
  let spanEnds := normalized.map (·.source.last)
  a := bump a 22 (centers.dedup.length != centers.length)
  a := bump a 23 (ends.dedup.length != ends.length)
  a := bump a 24 ((spanEnds.zip spanEnds.tail).any fun (i, j) => i ≥ j)
  a := bump a 25 !all.isEmpty
  a := bump a 26 !settled.isEmpty
  a := bump a 27 (different all.dropLast settled)
  let counts := (List.range (h.length + 1)).map (fm31RawSettledCountUpToEnd p h)
  a := bump a 20 (countChanged counts)
  a := bump a 21 (countDecreased counts)
  for i in [:h.length + 1] do
    let xs := h.take i
    let ys := h.drop i
    let norm := klineNormalize p xs
    let old := scanLocalFractals norm
    let oldSettled := scanLocalFractals norm.dropLast
    let extended := klineNormalize p (xs ++ ys)
    let new := scanLocalFractals extended
    let newSettled := scanLocalFractals extended.dropLast
    a := bump a 1
    a := bump a 2 (different oldSettled (newSettled.take oldSettled.length))
    a := bump a 3 (different old (new.take old.length))
    for k in [:2] do
      if i + k < h.length then
        let cut := h.take (i + k + 1)
        let off := if k == 0 then 4 else 10
        let fullCenter := fm31RawSettledCenterAtEnd p h i
        let cutCenter := fm31RawSettledCenterAtEnd p cut i
        let fullRight := fm31RawSettledFractalAtRightEnd p h i
        let cutRight := fm31RawSettledFractalAtRightEnd p cut i
        a := bump a off
        a := bump a (off + 1) (different (fm31RawSettledHasCenterAtEnd p cut i) (fm31RawSettledHasCenterAtEnd p h i))
        a := bump a (off + 2) (different (fm31RawSettledKindAtEnd p cut i) (fm31RawSettledKindAtEnd p h i))
        a := bump a (off + 3) (different (fm31RawSettledExtremeAtEnd p cut i) (fm31RawSettledExtremeAtEnd p h i))
        a := bump a (off + 4) (different (fm31RawSettledCountUpToEnd p cut i) (fm31RawSettledCountUpToEnd p h i))
        a := bump a (off + 5) (different cutRight fullRight)
        if k == 1 then
          a := bump a 16 fullCenter.isSome
          a := bump a 17 (fullCenter.isSome && cutCenter.isSome)
          a := bump a 18 fullRight.isSome
          a := bump a 19 (fullRight.isSome && cutRight.isSome)
          a := bump a 28 (fullCenter.isSome && cutCenter.isSome && different cutCenter fullCenter)
  return a

def verify {α : Type} (label : String) (alphabet : List α) (bound : Nat) (keys : List String)
    (failures : List Nat) (run : Array Nat → List α → Array Nat) : IO Unit := do
  let mut sum := Array.replicate keys.length 0
  for n in [:bound + 1] do
    let row := (words alphabet n).foldl run (Array.replicate keys.length 0)
    IO.println s!"{label} 长={n} {row.toList}"
    sum := (sum.zip row).map fun (x, y) => x + y
  IO.println s!"{label} 合计 {keys.zip sum.toList}"
  for index in failures do
    if sum[index]! != 0 then throw (IO.userError s!"{label}: {keys[index]!}")

def family : IO Unit := do
  let low : Bar (Fin 2) := ⟨0, 0, by decide⟩
  let high : Bar (Fin 2) := ⟨1, 1, by decide⟩
  for p in ([⟨.up⟩, ⟨.down⟩] : List InitIncludePolicy) do
    let mut unchanged := 0
    let mut appears := 0
    let mut rewritten := 0
    for k in [:65] do
      let h := [low, high] ++ List.replicate k low
      let x := fm31RawOutputAt p (h.take (k + 1)) 0
      let y := fm31RawOutputAt p h 0
      if different x y then
        if x.isSome && y.isSome then
          unless x.map (·.right.source.last) == some k &&
                 y.map (·.right.source.last) == some (k + 1) do
            throw (IO.userError "无界族右端字段不符")
          rewritten := rewritten + 1
        else appears := appears + 1
      else unchanged := unchanged + 1
    IO.println s!"参数族 k=0..64: 都不出现={unchanged}, 首次出现={appears}, 已报出改写={rewritten}"
    unless unchanged == 1 && appears == 1 && rewritten == 63 do
      throw (IO.userError "无界族分类不符")

def runDomain (q bound : Nat) : IO Unit := do
  let alphabet := prices q
  for profile in [:2] do
    verify s!"Fin {q} 合并元数据={profile}" alphabet bound mergedKeys [3,4,9,10,14,17]
      (fun a h => runMerged a (decorate profile h))
  for (p, label) in ([(⟨.up⟩, "up"), (⟨.down⟩, "down")] : List (InitIncludePolicy × String)) do
    verify s!"Fin {q} 原始 {label}" alphabet bound rawKeys [2,11,12,13,14,15,21,22,23,24]
      (runRaw p)
  if q == 2 then
    let tagged := alphabet.flatMap fun bar => [0, 1, 2].map fun tag => withMeta bar tag tag
    verify "Fin 2 合并三种跨度独立笛卡尔积" tagged 4 mergedKeys [3,4,9,10,14,17] runMerged

def main : IO Unit := do
  runDomain 2 7
  runDomain 3 6
  family
