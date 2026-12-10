module

public import ChanLab.Proved.Maximality.Defs
public import ChanLab.Proved.Tower.Evaluator
public import ChanLabTools.SmallModel

/-!
# #2755 中枢极大性推断的读数入口

本模块只做求值，不入台账。它把候选账本 A、强制式 B、C 接到主线 `Decomposition`、`firstPoint` 上：
账本与完成块一律经 `mkFin?`、`mkDecomp?` 逐字段判定后构造，一类点读数直接调用主线 `firstPoint`。

- `aHits`：深度 0、规范切点行 `0 :: walkRow R 0 xs [] 0` 上，逐块枚举全部候选 A 合法的中枢列
  （A 合法中枢由起点唯一决定，止点为 `min b.stop (s + extRun xs s)`），其余块与尾部取贪心最大延伸列，
  观察起点取块尾，读 `firstPoint` 两侧。
- `bxStats`：单块 `[0, L)`、任意规则（`anyRule`）下枚举全部强制式 B 合法的中枢列，读 `firstPoint` 两侧，
  并记录末枢段数与末枢在离开方向上的正式三类事件。
- `aHitsAnyRow`：对照读数，任意 R 合法单块（不限规范行）上的候选 A 合法账本一类点。
- `aHitsAt`、`aHitsDepth`：在给定分解（如规范塔第 `k` 层）的切点行上枚举候选 A 合法中枢列。
- `cHits0`：深度 0、任意 R 合法块 `[f, e)`（不限规范行）上的 C 账本一类点。
- `cHitsDepth`：经研究库 `decompAtDepth?` 取规范塔第 `k` 层的 C 账本，逐块尾读一类点。

各读数只在 `firstPoint` 的必要条件成立时才构造分解（至少两枢、末枢止于块尾之前；推断 A 另用 `aMaybe`），
这些前筛只跳过必然为假的情形。
-/

namespace ChanLabTools.Maximality

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open ChanLab.Maximality ChanLab.Signal ChanLab.Tower

universe u

@[expose] public section

/-- 逐字段判定后构造完成块。 -/
def mkFin? {P : Type u} [LinearOrder P] (xs : List (Seg P)) (f e : Nat) (cs : List (Center P)) :
    Option (Finished xs) :=
  if h1 : f < e ∧ e ≤ xs.length then
    if h2 : ∀ z ∈ cs, f ≤ z.start ∧ z.stop ≤ e ∧ xs.extract z.start z.stop = z.cover then
      if h3 : cs.Pairwise (fun a b => a.stop ≤ b.start) then
        if h4 : ∀ i ∈ List.range e, f ≤ i → i + 3 ≤ e → CanSeedCenter xs i = true →
            cs.any (fun z => decide (i < z.stop ∧ z.start < i + 3)) = true then
          some ⟨f, e, h1, cs, h2, h3, h4⟩
        else none
      else none
    else none
  else none

/-- 逐字段判定后构造分解，收笔方向由调用方给出并附深度 0 的强制证明。 -/
def mkDecompCore? {P : Type u} [LinearOrder P] (r : BlockRule.{u}) (depth : Nat) (xs : List (Seg P))
    (marks : List Nat) (blocks : List (Finished xs)) (tail : List (Center P)) (origin : Nat)
    (closing : Nat → Option Dir) (hclose : depth = 0 → ∀ i, closing i = xs[i]?.map Seg.dir) :
    Option (Decomposition P) :=
  if hv : marks ≠ [] ∧ marks.IsChain (· < ·) ∧ (∀ j ∈ marks, j ≤ xs.length) then
  if hl : ∀ p ∈ (marks.zip marks.tail).zipIdx,
      (r.rank depth xs (marks.take p.2).reverse p.1.1 p.1.2).isSome = true then
  if ha : blocks.map (fun b => (b.first, b.stop)) = marks.zip marks.tail then
  if hc : (blocks.flatMap Finished.centers ++ tail).Pairwise (fun a b => a.stop ≤ b.start) then
  if hact : ∀ z ∈ blocks.flatMap Finished.centers ++ tail,
      z.stop ≤ xs.length ∧ xs.extract z.start z.stop = z.cover then
  if hr : ∀ z ∈ blocks.flatMap Finished.centers ++ tail, ∀ j ∈ marks, j ≤ z.start ∨ z.stop ≤ j then
  if hacc : ∀ b ∈ blocks, (blocks.flatMap Finished.centers ++ tail).filter
      (fun z => decide (b.first ≤ z.start ∧ z.stop ≤ b.stop)) = b.centers then
  if ho : origin ≤ xs.length then
    some ⟨depth, r, xs, marks,
      { validMarks := hv
        price := fun i => DirectedEndpoints.fromSeg xs[i.val]
        legal := hl
        completed := blocks
        aligned := ha
        centers := blocks.flatMap Finished.centers ++ tail
        chronological := hc
        actual := hact
        respectsCuts := hr
        accounts := hacc
        origin := origin
        originBounded := ho },
      closing, hclose⟩
  else none else none else none else none else none else none else none else none

/-- 逐字段判定后构造分解；收笔方向取起笔方向（深度 0 的强制口径）。 -/
def mkDecomp? {P : Type u} [LinearOrder P] (r : BlockRule.{u}) (depth : Nat) (xs : List (Seg P))
    (marks : List Nat) (blocks : List (Finished xs)) (tail : List (Center P)) (origin : Nat) :
    Option (Decomposition P) :=
  mkDecompCore? r depth xs marks blocks tail origin (fun i => xs[i]?.map Seg.dir) (fun _ _ => rfl)

/-- 在已有分解上，把第 `k` 块换成给定中枢列、其余块与尾部取贪心最大延伸列，保留规则、层深、段表、切点与收笔方向。 -/
def replaceBlock? {P : Type u} [LinearOrder P] (d0 : Decomposition P) (k : Nat) (cs : List (Center P))
    (origin : Nat) : Option (Decomposition P) :=
  let xs := d0.steps
  let marks := d0.marks
  match ((marks.zip marks.tail).zipIdx.mapM (fun ((f, e), i) =>
      if i == k then mkFin? xs f e cs else mkFin? xs f e (greedyCenters .maxExt xs f e))) with
  | none => none
  | some blocks =>
    mkDecompCore? d0.rule d0.depth xs marks blocks
      (greedyCenters .maxExt xs (marks.getLast?.getD 0) xs.length) origin d0.closingDir? d0.closingAtBase

/-- 块内全部候选 A 合法中枢：每个成核起点恰有一个，止点为 `min e (s + extRun xs s)`。 -/
def aCands {P : Type u} [LinearOrder P] (xs : List (Seg P)) (f e : Nat) : List (Center P) :=
  (List.range (e - f)).filterMap fun k =>
    let s := f + k
    if CanSeedCenter xs s && decide (s + 3 ≤ e) then Center.window? xs s (min e (s + extRun xs s))
    else none

/-- 块内全部可作中枢的窗口 `[s, t)`，`s + 3 ≤ t ≤ e`。 -/
def allWindows {P : Type u} [LinearOrder P] (xs : List (Seg P)) (f e : Nat) : List (Center P) :=
  (List.range (e - f)).flatMap fun k =>
    let s := f + k
    (List.range (e + 1 - s)).filterMap fun m =>
      if 3 ≤ m then Center.window? xs s (s + m) else none

/-- 候选中枢的全部时间不交子列（按起点递增）。 -/
def chainsFrom {P : Type u} [LinearOrder P] (cands : List (Center P)) : Nat → Nat → List (List (Center P))
  | 0, _ => [[]]
  | fuel + 1, minStart =>
    [] :: (cands.filter (fun z => decide (minStart ≤ z.start))).flatMap
      (fun z => (chainsFrom cands fuel z.stop).map (z :: ·))

/-- 贪心最大延伸列构成的完成块。 -/
def greedyFin? {P : Type u} [LinearOrder P] (xs : List (Seg P)) (f e : Nat) : Option (Finished xs) :=
  mkFin? xs f e (greedyCenters .maxExt xs f e)

/-- 把第 `k` 块换成给定中枢列、其余块取贪心最大延伸列、尾部取贪心最大延伸列的分解。 -/
def decompWithBlock? {P : Type u} [LinearOrder P] (r : BlockRule.{u}) (xs : List (Seg P))
    (marks : List Nat) (k : Nat) (cs : List (Center P)) (origin : Nat) : Option (Decomposition P) :=
  let pairs := marks.zip marks.tail
  match pairs.zipIdx.mapM (fun ((f, e), i) =>
      if i == k then mkFin? xs f e cs else greedyFin? xs f e) with
  | none => none
  | some blocks =>
    mkDecomp? r 0 xs marks blocks (greedyCenters .maxExt xs (marks.getLast?.getD 0) xs.length) origin

/-- 一买、一卖读数（常真力度）。 -/
def firstPair {P : Type u} [LinearOrder P] (d : Decomposition P) (cut : Nat) : Bool × Bool :=
  (firstPoint d trueJudge .up cut, firstPoint d trueJudge .down cut)

structure AHit where
  block : Nat
  first : Nat
  stop : Nat
  centers : List (Nat × Nat)
  buy : Bool
  sell : Bool
  deriving Repr

/-- 推断 A 命中的必要条件：存在成核点 `s1 + 3 < s2` 且 `s2 + extRun xs s2 < xs.length`。
命中时末枢 `z` 止于块尾之前，故 `z.stop = s2 + extRun xs s2`；前枢起于成核点 `s1` 且 `s1 + 3 ≤ prev.stop < s2`。
不满足时不必计算规范切点行。 -/
def aMaybe (xs : List (Seg Nat)) : Bool :=
  let seeds := (List.range xs.length).filter (fun s => CanSeedCenter xs s)
  seeds.any fun s2 => decide (s2 + extRun xs s2 < xs.length) && seeds.any fun s1 => decide (s1 + 3 < s2)

/-- 推断 A 的命中：规范切点行上，候选 A 合法（账本读法与完成块读法同时成立）账本的一类点。
返回（检查的中枢列数，命中）。 -/
def aHits (xs : List (Seg Nat)) : Nat × List AHit := Id.run do
  if !aMaybe xs then return (0, [])
  let marks := 0 :: walkRow carryR 0 xs [] 0
  let pairs := (marks.zip marks.tail).zipIdx
  let mut tested := 0
  let mut hits : List AHit := []
  for ((f, e), k) in pairs do
    let cands := aCands xs f e
    for cs in chainsFrom cands (cands.length + 1) f do
      if 2 ≤ cs.length then
        match decompWithBlock? carryR xs marks k cs e with
        | none => pure ()
        | some d =>
          tested := tested + 1
          if maximalA d && finMaximalA d then
            let (b, s) := firstPair d e
            if b || s then
              hits := hits ++ [⟨k, f, e, cs.map (fun z => (z.start, z.stop)), b, s⟩]
  return (tested, hits)

/-- 推断 A 的一般读数：在给定分解 `d0` 的切点行上逐块枚举候选 A 合法中枢列（保留 `d0` 的规则、层深、
段表与收笔方向），读一类点。返回（检查的中枢列数，命中）。 -/
def aHitsAt (d0 : Decomposition Nat) : Nat × List AHit := Id.run do
  let xs := d0.steps
  let pairs := (d0.marks.zip d0.marks.tail).zipIdx
  let mut tested := 0
  let mut hits : List AHit := []
  for ((f, e), k) in pairs do
    let cands := aCands xs f e
    for cs in chainsFrom cands (cands.length + 1) f do
      let shaped := match cs.reverse with
        | z :: _ :: _ => decide (z.stop < e)
        | _ => false
      if shaped then
        match replaceBlock? d0 k cs e with
        | none => pure ()
        | some d =>
          tested := tested + 1
          if maximalA d && finMaximalA d then
            let (b, s) := firstPair d e
            if b || s then
              hits := hits ++ [⟨k, f, e, cs.map (fun z => (z.start, z.stop)), b, s⟩]
  return (tested, hits)

/-- 推断 A 的对照读数（不限规范行）：对任意 R 合法块 `[f, e)`，以单块切点行 `[f, e]` 构造深度 0 分解，
枚举候选 A 合法中枢列。返回（检查的中枢列数，命中）。 -/
def aHitsAnyRow (xs : List (Seg Nat)) : Nat × List AHit := Id.run do
  if !aMaybe xs then return (0, [])
  let L := xs.length
  let mut tested := 0
  let mut hits : List AHit := []
  for f in List.range L do
    for e in List.range (L + 1) do
      if f + 3 ≤ e && (carryR.rank 0 xs [] f e).isSome then
        let cands := aCands xs f e
        for cs in chainsFrom cands (cands.length + 1) f do
          let shaped := match cs.reverse with
            | z :: _ :: _ => decide (z.stop < e)
            | _ => false
          if shaped then
            match mkFin? xs f e cs with
            | none => pure ()
            | some b =>
              match mkDecomp? carryR 0 xs [f, e] [b] [] e with
              | none => pure ()
              | some d =>
                tested := tested + 1
                if maximalA d && finMaximalA d then
                  let (bu, se) := firstPair d e
                  if bu || se then
                    hits := hits ++ [⟨0, f, e, cs.map (fun z => (z.start, z.stop)), bu, se⟩]
  return (tested, hits)

/-- 规范塔第 `k` 层上的推断 A 读数。返回（该层是否存在，检查的中枢列数，命中）。 -/
def aHitsDepth (base : AltSeq Nat) (k : Nat) : Bool × Nat × List AHit :=
  match decompAtDepth? .maxExt carryR .firstSegment k 0 base with
  | none => (false, 0, [])
  | some d0 => let (t, h) := aHitsAt d0; (true, t, h)

/-- 接受任意块的规则，用于单块读数。 -/
def anyRule : BlockRule.{0} where
  rank _ _ _ _ _ := some 0
  confirmed _ _ _ _ _ := true

structure BxStat where
  ledgers : Nat := 0
  firstTrue : Nat := 0
  lastThree : Nat := 0
  lastLonger : Nat := 0
  formalThird : Nat := 0
  cTwo : Nat := 0
  cOther : Nat := 0
  deriving Repr

/-- 推断 B：单块 `[0, L)`、任意规则下全部强制式 B 合法（完成块读法）的中枢列。
对一类点为真的账本，统计末枢段数、`c` 段数与末枢在离开方向上的正式三类事件。
同时返回首个反例（一类点为真且末枢多于三段，或末枢有正式三类事件）。 -/
def bxStats (xs : List (Seg Nat)) : BxStat × Option (List (Nat × Nat)) := Id.run do
  let L := xs.length
  let cands := (allWindows xs 0 L).filter (fun z => legalBx xs L z)
  let mut st : BxStat := {}
  let mut bad : Option (List (Nat × Nat)) := none
  for cs in chainsFrom cands (cands.length + 1) 0 do
    -- `firstPoint` 要求至少两枢且末枢止于块尾之前；`ledgers` 只计这类中枢列。
    let shaped := match cs.reverse with
      | z :: _ :: _ => decide (z.stop < L)
      | _ => false
    if !shaped then continue
    match mkFin? xs 0 L cs with
    | none => pure ()
    | some b =>
      match mkDecomp? anyRule 0 xs [0, L] [b] [] L with
      | none => pure ()
      | some d =>
        st := { st with ledgers := st.ledgers + 1 }
        if finMaximalBx d then
          for side in [Dir.up, Dir.down] do
            if firstPoint d trueJudge side L then
              st := { st with firstTrue := st.firstTrue + 1 }
              match cs.getLast? with
              | none => pure ()
              | some z =>
                let three := z.stop == z.start + 3
                let formal := (z.departureIndex? side.flip xs).isSome
                st := { st with
                  lastThree := st.lastThree + (if three then 1 else 0)
                  lastLonger := st.lastLonger + (if three then 0 else 1)
                  formalThird := st.formalThird + (if formal then 1 else 0)
                  cTwo := st.cTwo + (if L - z.stop == 2 then 1 else 0)
                  cOther := st.cOther + (if L - z.stop == 2 then 0 else 1) }
                if (!three || formal) && bad.isNone then
                  bad := some (cs.map (fun z => (z.start, z.stop)))
  return (st, bad)

/-- 推断 C（深度 0、任意 R 合法块）：返回（检查的块数，命中块 `(f, e, 一买, 一卖)`）。 -/
def cHits0 (xs : List (Seg Nat)) : Nat × List (Nat × Nat × Bool × Bool) := Id.run do
  let L := xs.length
  let mut tested := 0
  let mut hits := []
  for f in List.range L do
    for e in List.range (L + 1) do
      -- 先读贪心列：`firstPoint` 要求末两枢且末枢止于块尾之前，不满足的块不必再判规则。
      let cs := greedyCenters .maxExt xs f e
      let shaped := match cs.reverse with
        | z :: _ :: _ => decide (z.stop < e)
        | _ => false
      if f < e && shaped && (carryR.rank 0 xs [] f e).isSome then
        match greedyFin? xs f e with
        | none => pure ()
        | some b =>
          match mkDecomp? carryR 0 xs [f, e] [b] [] e with
          | none => pure ()
          | some d =>
            tested := tested + 1
            if isLedgerC d then
              let (bu, se) := firstPair d e
              if bu || se then hits := hits ++ [(f, e, bu, se)]
  return (tested, hits)

/-- 推断 C（规范塔第 `k` 层）：逐完成块块尾取观察起点，读一类点。
返回（该层是否存在，块数，命中块 `(块尾, 一买, 一卖)`）。 -/
def cHitsDepth (base : AltSeq Nat) (k : Nat) : Bool × Nat × List (Nat × Bool × Bool) := Id.run do
  match decompAtDepth? .maxExt carryR .firstSegment k 0 base with
  | none => return (false, 0, [])
  | some d0 =>
    let mut hits := []
    for b in d0.ledger.completed do
      match withOrigin? d0 b.stop with
      | none => pure ()
      | some d =>
        let (bu, se) := firstPair d b.stop
        if bu || se then hits := hits ++ [(b.stop, bu, se)]
    return (true, d0.ledger.completed.length, hits)

end

end ChanLabTools.Maximality
