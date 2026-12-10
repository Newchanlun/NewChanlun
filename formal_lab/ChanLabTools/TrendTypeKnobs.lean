module

public import ChanLabTools.TrendTypeLayer

/-!
# 走势类型层的 #2732 双旋钮求值（#2634 走势类型层）

旋钮一为前枢 `zZone` 是否保留三类离开段；旋钮二为离开后首个后枢从 `k+1` 或 `k+2` 起扫。
四格都重算默认九段规则的行，不改原始段列。为避免把未证的确认稳定定理推广到变体，变体只取
`c + 10 ≤ xs.length` 的切点。吸收判定同样使用对应变体行。这里只是研究读数，不改主线定义。
-/

@[expose] public section

namespace ChanLabTools.TrendTypeKnobs

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.CanonicalTower ChanLab.Tower ChanLab.TrendType ChanLab.Signal
open ChanLabTools.TrendTypeLayer
open Lean

def zoneOfCover (z : Center Nat) (cover : List (Seg Nat)) : CoreHull Nat :=
  (cover.filter fun s => decide (s.dir = z.a.dir)).foldl
    (fun x s => ⟨x.core,
      ⟨min x.hull.lo s.range.lo, max x.hull.hi s.range.hi,
        le_trans (min_le_left _ _) (le_trans x.hull.ordered (le_max_left _ _))⟩,
      le_trans (min_le_left _ _) x.inside.1, le_trans x.inside.2 (le_max_left _ _)⟩)
    ⟨z.core, z.core, le_refl _, le_refl _⟩

def zoneKnob (includeLeave : Bool) (xs : List (Seg Nat)) (z : Center Nat) : CoreHull Nat :=
  if includeLeave then z.zZone else
    let cover := match z.departureIndex? .up xs <|> z.departureIndex? .down xs with
      | some k => if k + 1 == z.stop then z.cover.dropLast else z.cover
      | none => z.cover
    zoneOfCover z cover

def gapUpKnob (includeLeave : Bool) (xs : List (Seg Nat)) (z1 z2 : Center Nat) : Bool :=
  decide (gapUp (zoneKnob includeLeave xs z1).hull z2.zZone.hull)

def gapDownKnob (includeLeave : Bool) (xs : List (Seg Nat)) (z1 z2 : Center Nat) : Bool :=
  decide (gapDown (zoneKnob includeLeave xs z1).hull z2.zZone.hull)

def expandsWithKnob (includeLeave : Bool) (xs : List (Seg Nat)) (z next : Center Nat) : Bool :=
  match relPos (zoneKnob includeLeave xs z) next.zZone with
  | .expansionUp | .expansionDown => true
  | _ => false

def joinKnob (includeLeave : Bool) (xs : List (Seg Nat)) (requireConn : Bool)
    (k : TrendKind) (z1 z2 : Center Nat) : Bool :=
  (!requireConn || decide (z1.stop < z2.start)) &&
    match k with
    | .uptrend => gapUpKnob includeLeave xs z1 z2
    | .downtrend => gapDownKnob includeLeave xs z1 z2
    | .consolidation => false

def earlyTimingPullbackKnob (includeLeave : Bool) (scanOffset : Nat)
    (xs : List (Seg Nat)) (seed j : Nat) : Bool :=
  let ys := xs.take j
  (List.range 7).any fun extra =>
    match Center.window? ys seed (seed + 3 + extra) with
    | none => false
    | some z =>
      ((z.departureIndex? .up ys <|> z.departureIndex? .down ys).bind
        (fun k => firstSeedFrom ys (k + scanOffset))).any fun n =>
        (Center.window? ys n j).any fun next =>
          decide (next.cover.length ≤ 9) && expandsWithKnob includeLeave ys z next

def carryClassKnob (includeLeave : Bool) (scanOffset : Nat)
    (xs : List (Seg Nat)) (i j : Nat) : Option Nat := do
  let seed ← firstSeedFrom xs i
  if j > xs.length || j < seed + 3 then none else
    let cap := seed + 9
    if cap ≤ j && (Center.window? xs seed cap).isSome then
      if j != cap then none
      else if nineEnd? CarryNineParams.default xs seed == some j then some 1
      else some 0
    else if earlyTimingPullbackKnob includeLeave scanOffset xs seed j &&
        blockExtWithin 9 (xs.extract i j) then some 1
    else if cap ≤ j then none
    else match Center.window? xs seed j, xs[j]? with
      | some z, some leave => if decide (¬ z.extendsWith leave) then some 0 else none
      | _, _ => none

def knobRow (includeLeave : Bool) (scanOffset : Nat) (xs : List (Seg Nat)) : List Nat :=
  go xs.length [] 0
where
  go : Nat → List Nat → Nat → List Nat
    | 0, _, _ => []
    | fuel + 1, past, i =>
      let cls := ((List.range (xs.length + 1)).map fun t =>
        carryClassKnob includeLeave scanOffset xs i t).toArray
      let rv := (List.range (xs.length + 1)).toArray.map fun j =>
        match cls[j]! with
        | some 1 => some (if (cls.extract 0 j).any (· == some 1) then 1 else 2)
        | some 0 => some 0
        | _ => none
      let ends := (List.range (xs.length + 1)).filterMap fun j =>
        if i < j then (rv[j]!).map fun sc => (j, sc) else none
      match ends with
      | [] => []
      | _ =>
        let m := ends.foldl (fun acc q => max acc q.2) 0
        match ends.filter (fun q => q.2 == m) with
        | [(j, _)] => j :: go fuel (i :: past) j
        | _ => []

def selectedKnobCuts (includeLeave : Bool) (scanOffset : Nat) (xs : List (Seg Nat)) : List Nat :=
  (knobRow includeLeave scanOffset xs).filter fun c => c + 10 ≤ xs.length

def knobRawBlocks (includeLeave : Bool) (scanOffset : Nat) (xs : List (Seg Nat)) : List RawBlock :=
  (boundsOfCuts (selectedKnobCuts includeLeave scanOffset xs)).map fun (a, b) =>
    ⟨a, b, greedyCenters .maxExt xs a b⟩

def splitKnobViews (includeLeave : Bool) (xs : List (Seg Nat))
    (requireConn : Bool) (views : List AtomicView) : List (List AtomicView) :=
  go [] [] none views
where
  go (acc : List (List AtomicView)) (curRev : List AtomicView)
      (dir : Option TrendKind) : List AtomicView → List (List AtomicView)
    | [] => if curRev.isEmpty then acc.reverse else (curRev.reverse :: acc).reverse
    | v :: rest =>
      match curRev, dir with
      | [], _ => go acc [v] none rest
      | [a], none =>
        if joinKnob includeLeave xs requireConn .uptrend a.center v.center then
          go acc [v, a] (some .uptrend) rest
        else if joinKnob includeLeave xs requireConn .downtrend a.center v.center then
          go acc [v, a] (some .downtrend) rest
        else go ([a] :: acc) [v] none rest
      | last :: _, some k =>
        if joinKnob includeLeave xs requireConn k last.center v.center then
          go acc (v :: curRev) dir rest
        else go (curRev.reverse :: acc) [v] none rest
      | _ :: _, none => []

def groupKindKnob (includeLeave : Bool) (xs : List (Seg Nat))
    (g : List AtomicView) : Option TrendKind :=
  match g with
  | [] => none
  | [_] => some .consolidation
  | a :: b :: _ =>
    if joinKnob includeLeave xs false .uptrend a.center b.center then some .uptrend
    else if joinKnob includeLeave xs false .downtrend a.center b.center then some .downtrend
    else none

def trendCentersKnob (includeLeave : Bool) (xs : List (Seg Nat)) (cs : List (Center Nat)) : Bool :=
  match cs with
  | [] => false
  | [_] => false
  | _ =>
    let pairs := cs.zip cs.tail
    pairs.all (fun p => gapUpKnob includeLeave xs p.1 p.2) ||
      pairs.all (fun p => gapDownKnob includeLeave xs p.1 p.2)

def absorbedAtKnob (includeLeave : Bool) (scanOffset : Nat)
    (upper : List (Seg Nat)) (idx : Nat) : Bool :=
  (boundsOfCuts (knobRow includeLeave scanOffset upper)).any fun (a, b) =>
    a ≤ idx && idx + 2 ≤ b

def knobExpansionFlags (includeLeave : Bool) (scanOffset : Nat) (xs : List (Seg Nat))
    (gs : List (List AtomicView)) (current merged : List (Seg Nat))
    (bs : List RawBlock) : List ExpansionFlag :=
  (bs.zip bs.tail).zipIdx.filterMap fun (p, idx) =>
    match p.1.centers.getLast?, p.2.centers.head? with
    | some z1, some z2 =>
      if expandsWithKnob includeLeave xs z1 z2 then
        let gi1 := (groupBounds gs).findIdx? fun q => q.1 ≤ p.1.first && p.1.stop ≤ q.2
        let gi2 := (groupBounds gs).findIdx? fun q => q.1 ≤ p.2.first && p.2.stop ≤ q.2
        let newAbs := match gi1, gi2 with
          | some i1, some i2 => if i1 == i2 then true else absorbedAtKnob includeLeave scanOffset merged (min i1 i2)
          | _, _ => false
        some ⟨3 ≤ current.length, 3 ≤ merged.length,
          absorbedAtKnob includeLeave scanOffset current idx, newAbs⟩
      else none
    | _, _ => none

def knobConsolidationFlags (includeLeave : Bool) (scanOffset : Nat)
    (merged : List (Seg Nat)) (gs : List (List AtomicView)) : List ConsolidationFlag :=
  ((gs.zip gs.tail).zipIdx).filterMap fun (p, idx) =>
    if p.1.length == 1 && p.2.length == 1 then
      some ⟨3 ≤ merged.length, absorbedAtKnob includeLeave scanOffset merged idx⟩
    else none

structure KnobResult where
  includeLeave : Bool
  scanOffset : Nat
  valid : Bool
  mainRowMismatch : Bool
  cuts : List Nat
  tt0TrendBlocks : Nat
  groupLengths : List Nat
  kinds : List Nat
  mergedPairs : Nat
  mergedSame : Nat
  mergedAlt : Bool
  mergedStrict : Bool
  mergedJoined : Bool
  mergedZigzag : Bool
  expansions : List ExpansionFlag
  consolidations : List ConsolidationFlag
  deriving ToJson

def evalCell (key : Array Nat) (includeLeave : Bool) (scanOffset : Nat) : KnobResult :=
  let xs := prices key.toList
  let bs := knobRawBlocks includeLeave scanOffset xs
  let av? := (bs.mapM atomicViewsOfRaw).map List.flatten
  let gs := splitKnobViews includeLeave xs false (av?.getD [])
  let new := mergedUpper xs gs
  let cur := currentUpper xs bs
  { includeLeave := includeLeave
    scanOffset := scanOffset
    valid := av?.isSome
    mainRowMismatch := if includeLeave && scanOffset == 1 then
      knobRow includeLeave scanOffset xs != ChanLabTools.TowerRewrite.fastRow xs else false
    cuts := selectedKnobCuts includeLeave scanOffset xs
    tt0TrendBlocks := bs.countP fun b => trendCentersKnob includeLeave xs b.centers
    groupLengths := gs.map List.length
    kinds := gs.map fun g => kindCode (groupKindKnob includeLeave xs g)
    mergedPairs := max (new.length - 1) 0
    mergedSame := sameDirPairs new
    mergedAlt := alternates new
    mergedStrict := strictPriceDirs new
    mergedJoined := joinedEndpoints new
    mergedZigzag := zigzagEndpoints new
    expansions := knobExpansionFlags includeLeave scanOffset xs gs cur new bs
    consolidations := knobConsolidationFlags includeLeave scanOffset new gs }

structure KnobSample where
  key : Array Nat
  cells : List KnobResult
  deriving ToJson

def evalKnobKey (key : Array Nat) : KnobSample :=
  ⟨key, [evalCell key false 1, evalCell key false 2, evalCell key true 1, evalCell key true 2]⟩

def runFile (path : String) : IO Unit := do
  let text ← IO.FS.readFile path
  for line in text.splitOn "\n" do
    if !line.trimAscii.isEmpty then
      match parseKey line with
      | none => IO.println "{\"cells\":[]}"
      | some key => IO.println (toJson (evalKnobKey key)).compress

end ChanLabTools.TrendTypeKnobs
