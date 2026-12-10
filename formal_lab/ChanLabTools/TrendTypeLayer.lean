module

public import ChanLabTools.TowerRuleComparison
public import ChanLab.Proved.TrendType.Defs
public import ChanLab.Proved.Signal.CrossBlockFirstBuy
public import Lean.Data.Json

/-!
# 走势类型层求值与读数入口（#2634 走势类型层）

只提供研究工具，不进入定理库依赖。稳定前缀取规范行中满足 `c + 10 ≤ xs.length` 或进入
`settledConfirmedRow` 的切点。普通单枢块保留一个原子块，途径二双枢块拆成两个原子块。
归并只调用 `ChanLab.TrendType.joinStep`，即主线 `gapUp`、`gapDown` 与可选连接段门。
-/

@[expose] public section

namespace ChanLabTools.TrendTypeLayer

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.CanonicalTower ChanLab.Tower ChanLab.TrendType ChanLab.Signal
open Lean

abbrev R : BlockRule.{0} := carryNineRule CarryNineParams.default

structure RawBlock where
  first : Nat
  stop : Nat
  centers : List (Center Nat)
  deriving DecidableEq

structure AtomicView where
  first : Nat
  stop : Nat
  center : Center Nat
  deriving DecidableEq

def boundsOfCuts : List Nat → List (Nat × Nat)
  | [] => []
  | c :: cs => go 0 c cs
where
  go (a b : Nat) : List Nat → List (Nat × Nat)
    | [] => [(a, b)]
    | c :: cs => (a, b) :: go b c cs

def selectedCuts (xs : List (Seg Nat)) : List Nat :=
  let fw := ChanLabTools.TowerSettled.fastSettledWalk xs
  let confirmedCount := (fw.takeWhile (·.settledC)).length
  (fw.zipIdx.filterMap fun (s, idx) =>
    if idx < confirmedCount || s.stop + 10 ≤ xs.length then some s.stop else none)

def rawBlocks (xs : List (Seg Nat)) : List RawBlock :=
  (boundsOfCuts (selectedCuts xs)).map fun (a, b) =>
    ⟨a, b, greedyCenters .maxExt xs a b⟩

def atomicViewsOfRaw (b : RawBlock) : Option (List AtomicView) :=
  match b.centers with
  | [z] =>
    if z.stop == b.stop then some [⟨b.first, b.stop, z⟩] else none
  | [z1, z2] =>
    if z1.stop ≤ z2.start && z2.stop == b.stop then
      some [⟨b.first, z1.stop, z1⟩, ⟨z1.stop, b.stop, z2⟩]
    else none
  | _ => none

def atomicViews? (xs : List (Seg Nat)) : Option (List AtomicView) :=
  ((rawBlocks xs).mapM atomicViewsOfRaw).map List.flatten

def splitViews (requireConn : Bool) (xs : List AtomicView) : List (List AtomicView) :=
  go [] [] none xs
where
  go (acc : List (List AtomicView)) (curRev : List AtomicView)
      (dir : Option TrendKind) : List AtomicView → List (List AtomicView)
    | [] =>
      if curRev.isEmpty then acc.reverse else (curRev.reverse :: acc).reverse
    | v :: rest =>
      match curRev, dir with
      | [], _ => go acc [v] none rest
      | [a], none =>
        if joinStep requireConn .uptrend a.center v.center then
          go acc [v, a] (some .uptrend) rest
        else if joinStep requireConn .downtrend a.center v.center then
          go acc [v, a] (some .downtrend) rest
        else
          go ([a] :: acc) [v] none rest
      | last :: _, some k =>
        if joinStep requireConn k last.center v.center then
          go acc (v :: curRev) dir rest
        else
          go (curRev.reverse :: acc) [v] none rest
      | _ :: _, none => []

def groupKind (requireConn : Bool) (g : List AtomicView) : Option TrendKind :=
  match g with
  | [] => none
  | [_] => some .consolidation
  | a :: b :: _ =>
    if joinStep requireConn .uptrend a.center b.center then some .uptrend
    else if joinStep requireConn .downtrend a.center b.center then some .downtrend
    else none

def kindCode : Option TrendKind → Nat
  | some .consolidation => 0
  | some .uptrend => 1
  | some .downtrend => 2
  | none => 3

def groupBounds (gs : List (List AtomicView)) : List (Nat × Nat) :=
  gs.filterMap fun g =>
    match g.head?, g.getLast? with
    | some a, some b => some (a.first, b.stop)
    | _, _ => none

def currentUpper (xs : List (Seg Nat)) (bs : List RawBlock) : List (Seg Nat) :=
  bs.filterMap fun b => BlockRule.coarsen xs b.first b.stop .firstSegment

def netCoarsen (xs : List (Seg Nat)) (a b : Nat) : Option (Seg Nat) :=
  (BlockRule.coarsen xs a b .firstSegment).map fun s =>
    let d := if s.entry < s.exit then Dir.up else Dir.down
    { s with dir := d }

def mergedUpper (xs : List (Seg Nat)) (gs : List (List AtomicView)) : List (Seg Nat) :=
  (groupBounds gs).filterMap fun (a, b) => netCoarsen xs a b

def sameDirPairs (xs : List (Seg Nat)) : Nat :=
  (xs.zip xs.tail).countP fun p => p.1.dir == p.2.dir

def alternates (xs : List (Seg Nat)) : Bool :=
  (xs.zip xs.tail).all fun p => p.1.dir != p.2.dir

def strictPriceDirs (xs : List (Seg Nat)) : Bool :=
  xs.all fun s => decide (s.priceDir? = some s.dir)

def joinedEndpoints (xs : List (Seg Nat)) : Bool :=
  (xs.zip xs.tail).all fun p => decide (p.1.exit = p.2.entry)

def zigzagEndpoints (xs : List (Seg Nat)) : Bool :=
  (xs.zip xs.tail).all fun p => decide (p.1.zigEnd = p.2.zigStart)

def absorbedAt (upper : List (Seg Nat)) (idx : Nat) : Bool :=
  let cuts := ChanLabTools.TowerRewrite.fastRow upper
  (boundsOfCuts cuts).any fun (a, b) => a ≤ idx && idx + 2 ≤ b

def rawUpperCuts (bs : List RawBlock) (upper : List (Seg Nat)) : List Nat :=
  let stops := bs.map RawBlock.stop
  (ChanLabTools.TowerRewrite.fastRow upper).filterMap fun i =>
    if i == 0 then none else stops[i - 1]?

def mergedUpperCuts (bounds : List (Nat × Nat)) (upper : List (Seg Nat)) : List Nat :=
  let stops := bounds.map Prod.snd
  (ChanLabTools.TowerRewrite.fastRow upper).filterMap fun i =>
    if i == 0 then none else stops[i - 1]?

/-- TT4 两个命题的相邻对象不同；下标始终属于本列上层段。 -/
structure ExpansionFlag where
  idx : Nat
  ready : Bool
  absorbed : Bool
  deriving ToJson, Repr

structure ExpansionFlags where
  current : List ExpansionFlag
  merged : List ExpansionFlag
  deriving ToJson, Repr

def expansionFlags (xs : List (Seg Nat)) (views : List AtomicView) (gs : List (List AtomicView))
    (merged : List (Seg Nat)) (expands : Center Nat → Center Nat → Bool)
    (absorbs : List (Seg Nat) → Nat → Bool) : ExpansionFlags :=
  let atomic := views.filterMap fun v => BlockRule.coarsen xs v.first v.stop .firstSegment
  let flag := fun (upper : List (Seg Nat)) (idx : Nat) =>
    let ready := decide (3 ≤ upper.length)
    ExpansionFlag.mk idx ready (ready && absorbs upper idx)
  { current := (views.zip views.tail).zipIdx.filterMap fun ((a,b),i) =>
      if expands a.center b.center then some (flag atomic i) else none
    merged := (gs.zip gs.tail).zipIdx.filterMap fun ((g,h),i) =>
      match g,h with
      | [a],[b] => if expands a.center b.center then some (flag merged i) else none
      | _,_ => none }

structure ConsolidationFlag where
  ready : Bool
  absorbed : Bool
  deriving ToJson, Repr

def consolidationAbsorptionFlags (merged : List (Seg Nat))
    (gs : List (List AtomicView)) : List ConsolidationFlag :=
  ((gs.zip gs.tail).zipIdx).filterMap fun (p, idx) =>
    if p.1.length == 1 && p.2.length == 1 then
      some ⟨3 ≤ merged.length, absorbedAt merged idx⟩
    else none

structure SeqResult where
  key : Array Nat
  valid : Bool
  cuts : List Nat
  groupLengths : List Nat
  kinds : List Nat
  trendLengths : List Nat
  currentPairs : Nat
  currentSame : Nat
  mergedPairs : Nat
  mergedSame : Nat
  currentAlt : Bool
  mergedAlt : Bool
  currentStrict : Bool
  mergedStrict : Bool
  currentJoined : Bool
  mergedJoined : Bool
  currentZigzag : Bool
  mergedZigzag : Bool
  currentUpperCuts : List Nat
  mergedUpperCuts : List Nat
  expansions : ExpansionFlags
  consolidations : List ConsolidationFlag
  deriving ToJson

def evalKey (key : Array Nat) : SeqResult :=
  let xs := prices key.toList
  let bs := rawBlocks xs
  let av? := atomicViews? xs
  let gs := splitViews false (av?.getD [])
  let cur := currentUpper xs bs
  let new := mergedUpper xs gs
  let bounds := groupBounds gs
  { key := key
    valid := av?.isSome
    cuts := selectedCuts xs
    groupLengths := gs.map List.length
    kinds := gs.map fun g => kindCode (groupKind false g)
    trendLengths := (gs.filter fun g => 2 ≤ g.length).map List.length
    currentPairs := max (cur.length - 1) 0
    currentSame := sameDirPairs cur
    mergedPairs := max (new.length - 1) 0
    mergedSame := sameDirPairs new
    currentAlt := alternates cur
    mergedAlt := alternates new
    currentStrict := strictPriceDirs cur
    mergedStrict := strictPriceDirs new
    currentJoined := joinedEndpoints cur
    mergedJoined := joinedEndpoints new
    currentZigzag := zigzagEndpoints cur
    mergedZigzag := zigzagEndpoints new
    currentUpperCuts := rawUpperCuts bs cur
    mergedUpperCuts := mergedUpperCuts bounds new
    expansions := expansionFlags xs (av?.getD []) gs new expandsWith absorbedAt
    consolidations := consolidationAbsorptionFlags new gs }

def parseKey (line : String) : Option (Array Nat) :=
  ((line.splitOn ",").mapM fun (s : String) => s.trimAscii.toString.toNat?).map List.toArray

def runFile (path : String) : IO Unit := do
  let text ← IO.FS.readFile path
  for line in text.splitOn "\n" do
    if !line.trimAscii.isEmpty then
      match parseKey line with
      | none => IO.println "{\"valid\":false}"
      | some key => IO.println (toJson (evalKey key)).compress

def formatOne (key : List Nat) : String :=
  let r := evalKey key.toArray
  s!"key={key}\nvalid={r.valid} cuts={r.cuts} groups={r.groupLengths} kinds={r.kinds}\n" ++
    s!"current=({r.currentSame}/{r.currentPairs}, alt={r.currentAlt}, strict={r.currentStrict}, joined={r.currentJoined}, zig={r.currentZigzag}, cuts={r.currentUpperCuts})\n" ++
    s!"merged=({r.mergedSame}/{r.mergedPairs}, alt={r.mergedAlt}, strict={r.mergedStrict}, joined={r.mergedJoined}, zig={r.mergedZigzag}, cuts={r.mergedUpperCuts})\n" ++
    s!"expansions={repr r.expansions}\nconsolidations={repr r.consolidations}"

end ChanLabTools.TrendTypeLayer
