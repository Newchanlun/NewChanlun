import Collide
import ChanTest.Fm2555TrendReachabilityWitnesses
namespace Sweep
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Path Chan.Defs.Level Chan.Defs.Center Chan.Defs.Signal
def mkTowerOfCuts (r : BlockRule.{0}) (dir : CoarseDirPolicy) (base : AltSeq Nat)
    (rows : List (List Nat))
    (hrows : rows.all (fun row => decide (2 ≤ row.length) &&
      decide (row.IsChain (· < ·)) &&
      row.all (fun x => decide (x ≤ base.items.length)) &&
      decide (row.head? = some 0)) = true)
    (hnest : (rows.zip rows.tail).all (fun p => p.2.all (fun j => p.1.contains j)) = true)
    (hreal : (realize dir (Stage.bottom base) rows).isSome = true) :
    LevelTower r dir base := by
  have hmem_row : ∀ row ∈ rows,
      2 ≤ row.length ∧ row.IsChain (· < ·) ∧ (∀ x ∈ row, x ≤ base.items.length) ∧ row.head? = some 0 := by
    intro row hmem
    have h := List.all_eq_true.mp hrows row hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  let chains : List (CutChain base.items.length) :=
    rows.attach.map fun ⟨row, hmem⟩ =>
      let h := hmem_row row hmem
      ⟨row, List.ne_nil_of_length_pos (by omega), h.2.1, h.2.2.1⟩
  have hmarks : chains.map CutChain.marks = rows := by
    simp [chains]
  have hnested : ∀ p ∈ chains.zip chains.tail, ∀ j ∈ p.2.marks, j ∈ p.1.marks := by
    intro p hp j hj
    have hmap : (chains.zip chains.tail).map (fun q => (q.1.marks, q.2.marks)) =
        rows.zip rows.tail := by
      have hz : ∀ (l : List (CutChain base.items.length)),
          (l.zip l.tail).map (fun q => (q.1.marks, q.2.marks)) =
            (l.map CutChain.marks).zip (l.map CutChain.marks).tail := by
        intro l
        simp only [← List.map_tail, List.zip_map]
        rfl
      rw [hz chains, hmarks]
    have hmem_pair : (p.1.marks, p.2.marks) ∈ rows.zip rows.tail := by
      rw [← hmap]
      exact List.mem_map.mpr ⟨p, hp, rfl⟩
    have hsub := List.all_eq_true.mp hnest (p.1.marks, p.2.marks) hmem_pair
    have hct := List.all_eq_true.mp hsub j hj
    exact List.contains_iff_mem.mp hct
  have hanch : ∀ c ∈ chains, c.anchoredZero := by
    intro c hc
    obtain ⟨⟨row, hmem⟩, _, rfl⟩ := List.mem_map.mp hc
    exact (hmem_row row hmem).2.2.2
  exact ⟨⟨chains, hnested⟩, hanch, by simpa only [hmarks] using hreal⟩

def segs (ps : List Nat) : List (Seg Nat) :=
  (ps.zip ps.tail).zipIdx.map fun ((a,b),i) =>
    Seg.ofBounds (if a < b then .up else .down)
      ⟨min a b, max a b, (min_le_left _ _).trans (le_max_left _ _)⟩ ⟨i,i+1,by omega⟩
      a b ⟨min_le_left _ _,le_max_left _ _⟩ ⟨min_le_right _ _,le_max_right _ _⟩

def walk (r : BlockRule.{0}) (j : Nat) (xs : List (Seg Nat)) :
    Nat → List Nat → Nat → List Nat
  | 0, _, i => [i]
  | fuel+1, past, i =>
    match (r.ends j xs past i).find? (fun p => r.preferred j xs past i p.1) with
    | none => [i]
    | some (n,_) => i :: walk r j xs fuel (i::past) n

def makeRows (r : BlockRule.{0}) : Nat → Nat → Stage Nat → List (List Nat)
  | 0, _, _ => []
  | fuel+1, j, stage =>
    let row := (walk r j stage.items stage.items.length [] 0).filterMap (fun i => stage.raw[i]?)
    if row.length < 2 then [] else
    match stage.ascend .firstSegment row with
    | none => []
    | some (_,upper) => row :: makeRows r fuel (j+1) upper

def getTower (r : BlockRule.{0}) (b : AltSeq Nat) : Option (LevelTower r .firstSegment b) := do
  let rows := makeRows r (b.items.length+1) 0 (Stage.bottom b)
  if h : rows.all (fun row => decide (2 ≤ row.length) && decide (row.IsChain (· < ·)) &&
      row.all (fun x => decide (x ≤ b.items.length)) && decide (row.head? = some 0)) = true ∧
      (rows.zip rows.tail).all (fun p => p.2.all (fun j => p.1.contains j)) = true ∧
      (realize .firstSegment (Stage.bottom b) rows).isSome = true then
    let t := mkTowerOfCuts r .firstSegment b rows h.1 h.2.1 h.2.2
    if ValidDecomp t && IsCanonical t then some t else none
  else none

def chooseCenters (xs : List (Seg Nat)) (a b : Nat) : List (Center Nat) := Id.run do
  let mut next := a
  let mut zs := #[]
  for i in [a:b] do
    if next ≤ i && i+3 ≤ b then
      if let some z := Center.window? xs i (i+3) then
        zs := zs.push z
        next := i+3
  return zs.toList

def finished? (xs : List (Seg Nat)) (a b : Nat) : Option (Finished xs) :=
  let zs := chooseCenters xs a b
  if h : (a < b ∧ b ≤ xs.length) ∧
      (∀ z ∈ zs, a ≤ z.start ∧ z.stop ≤ b ∧ xs.extract z.start z.stop = z.cover) ∧
      zs.Pairwise (fun x y => x.stop ≤ y.start) ∧
      (∀ i ∈ List.range b, a ≤ i → i+3 ≤ b → CanSeedCenter xs i = true →
        zs.any (fun z => decide (i < z.stop ∧ z.start < i+3)) = true) then
    some ⟨a,b,h.1,zs,h.2.1,h.2.2.1,h.2.2.2⟩
  else none

def cert (r : BlockRule.{0}) (depth : Nat) (xs : List (Seg Nat)) (ms : List Nat) :
    Option (StageLedger r depth xs ms) := do
  let fs ← (ms.zip ms.tail).mapM (fun (a,b) => finished? xs a b)
  let zs := fs.flatMap Finished.centers ++ chooseCenters xs (ms.getLast?.getD 0) xs.length
  if h : (ms ≠ [] ∧ ms.IsChain (· < ·) ∧ ∀ j ∈ ms, j ≤ xs.length) ∧
      (∀ p ∈ (ms.zip ms.tail).zipIdx, (r.rank depth xs (ms.take p.2).reverse p.1.1 p.1.2).isSome = true) ∧
      (fs.map (fun b => (b.first,b.stop)) = ms.zip ms.tail) ∧
      zs.Pairwise (fun a b => a.stop ≤ b.start) ∧
      (∀ z ∈ zs, z.stop ≤ xs.length ∧ xs.extract z.start z.stop = z.cover) ∧
      (∀ z ∈ zs, ∀ j ∈ ms, j ≤ z.start ∨ z.stop ≤ j) ∧
      (∀ b ∈ fs, zs.filter (fun z => decide (b.first ≤ z.start ∧ z.stop ≤ b.stop)) = b.centers) then
    pure ⟨h.1, fun i => DirectedEndpoints.fromSeg xs[i.val], h.2.1, fs, h.2.2.1, zs,
      h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2, 0, Nat.zero_le _⟩
  else none

structure Stats where
  towers : Nat := 0
  stages : Nat := 0
  rejected : Nat := 0
  origins : Nat := 0
  positive : Nat := 0
  buy : Nat := 0
  sell : Nat := 0
  falseJudge : Nat := 0
  reads : Nat := 0
  diff : Nat := 0
  deriving Repr, Inhabited

def inspect {P : Type} [LinearOrder P] (d : Decomposition P) (s : Stats) : Stats := Id.run do
  let mut stat := { s with stages := s.stages+1 }
  for o in (List.range (d.steps.length+1)).attach do
    have bound : o.val ≤ d.steps.length := by have := List.mem_range.mp o.property; omega
    let dec := {d with ledger := {d.ledger with origin := o.val, originBounded := bound}}
    stat := {stat with origins := stat.origins+1}
    let mut pos := false
    for b in [false,true] do
      let j : StrengthJudge P := fun _ _ _ _ => b
      let u := firstPoint dec j .up o.val
      let v := firstPoint dec j .down o.val
      pos := pos || u || v
      stat := {stat with
        buy := stat.buy + u.toNat
        sell := stat.sell + v.toNat
        falseJudge := stat.falseJudge + ((!b && (u || v)).toNat)}
      for k in [:d.steps.length+2] do
        let bad := ((F.rhythmAt? dec j k).map Collision.rhF != N.rhythmAt? dec j k) ||
          [Dir.up,.down].any fun side =>
            ((F.constructionOutcome? dec j side k).map Collision.outF != N.constructionOutcome? dec j side k) ||
            (F.inConstruction dec j side k != N.inConstruction dec j side k)
        stat := {stat with reads := stat.reads+1, diff := stat.diff+bad.toNat}
    stat := {stat with positive := stat.positive + pos.toNat}
  return stat

def work (r : BlockRule.{0}) (ps : List Nat) (s : Stats) : Stats := Id.run do
  let xs := segs ps
  if halt : xs.IsChain (fun a b => a.dir ≠ b.dir) then
    let b : AltSeq Nat := ⟨xs,halt⟩
    if let some t := getTower r b then
      let mut stat := {s with towers := s.towers+1}
      for dep in [:t.cuts.length+1] do
        if let some d := Decomposition.ofTowerStage? t dep (cert r dep) then
          stat := inspect d stat
        else stat := {stat with rejected := stat.rejected+1}
      return stat
  return s

def paths : Nat → List (List Nat)
  | 0 => [[0],[1],[2]]
  | n+1 => (paths n).flatMap (fun ps => ([0,1,2] : List Nat).filterMap fun x =>
      match ps with
      | a::b::_ => if (b<a && x<a) || (a<b && a<x) then some (x::ps) else none
      | [a] => if x != a then some (x::ps) else none
      | [] => none)

def mainSearch : IO Unit := do
  let pp := (List.range 12).flatMap (fun n => paths (n+1))
  IO.println s!"小折线数 {pp.length}"
  for (name,r) in [("九段",carryNineRule CarryNineParams.default),
      ("同级",sameLevelRule 0 noCapRule),("无封顶",noCapRule)] do
    let s := pp.foldl (fun s ps => work r ps s) {}
    IO.println s!"{name} {repr s}"
  let extra := inspect ChanTest.Fm2555TrendReachabilityWitnesses.joined79DecT {}
  IO.println s!"共端79 {repr extra}"

end Sweep
def main := Sweep.mainSearch
