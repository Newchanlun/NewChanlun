import Towers
import HandFamily
import StmtHelpers

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.RhythmBasics
namespace Seal

structure Row where
  k : Nat
  u : Option ConstructionOutcome
  v : Option ConstructionOutcome
  bu : Bool
  bv : Bool
  stage : Option Rhythm
  tu : Bool
  tv : Bool

def Row.out (x : Row) : Dir → Option ConstructionOutcome
  | .up => x.u | .down => x.v
def Row.ins (x : Row) : Dir → Bool
  | .up => x.bu | .down => x.bv
def Row.third (x : Row) : Dir → Bool
  | .up => x.tu | .down => x.tv

structure Counts where
  live : Array Nat := Array.replicate 17 0
  bad : Array Nat := Array.replicate 17 0
  witnesses : Array Nat := Array.replicate 17 0
  layers : Nat := 0
  decs : Nat := 0
  positive : Nat := 0
  posBuy : Nat := 0
  posSell : Nat := 0
  fail : Nat := 0
  complete : Nat := 0
  posJudge : Array Nat := #[0,0,0]
  negJudge : Array Nat := #[0,0,0]
  edges : Array Nat := Array.replicate 9 0
  deriving Repr, Inhabited

def Counts.test (s : Counts) (t : Nat) (p q : Bool) : Counts :=
  if p then { s with live := s.live.modify t (·+1), bad := s.bad.modify t (·+(!q).toNat) }
  else s

def ri : Rhythm → Nat
  | .bottom => 0 | .middle => 1 | .top => 2

def inspect {P : Type} [LinearOrder P] (d : Decomposition P) (s : Counts) : Counts := Id.run do
  let mut stat := {s with decs := s.decs+1}
  let mut f := false
  let mut g := false
  let mut u := false
  let mut v := false
  let n := d.steps.length
  let o := d.origin
  let judges : List (StrengthJudge P) :=
    [(fun _ _ _ _ => true),(fun _ _ _ _ => false),(fun d _ i j => (i+j+d.depth)%2 == 0)]
  for (j,idx) in judges.zipIdx do
    let up := firstPoint d j .up o
    let dn := firstPoint d j .down o
    u := u || up
    v := v || dn
    stat := {stat with
      posJudge := stat.posJudge.modify idx (·+(up || dn).toNat),
      negJudge := stat.negJudge.modify idx (·+(!(up || dn)).toNat)}
    let rows : List Row := (List.range (n+3)).map fun k =>
      ⟨k, constructionOutcome? d j .up k, constructionOutcome? d j .down k,
        inConstruction d j .up k, inConstruction d j .down k, rhythmAt? d j k,
        thirdOn d .up k,thirdOn d .down k⟩
    for r in rows do
      let k := r.k
      let middle := r.stage == some .middle
      f := f || r.u == some .failed || r.v == some .failed
      g := g || r.u == some .completed || r.v == some .completed
      for side in [Dir.up,.down] do
        let a := r.out side
        let b := r.ins side
        let first := if side == .up then up else dn
        stat := stat.test 0 true (a.isNone == (k < o || n < k || !first))
        stat := stat.test 1 (k == o && first) (a == some .forming)
        stat := stat.test 3 true (b == (a == some .forming))
        stat := stat.test 5 (a == some .completed) (rows.any fun w => o ≤ w.k && w.k ≤ k && w.third side)
        stat := stat.test 6 (a == some .failed) (rows.any fun w => o ≤ w.k && w.k ≤ k && w.third side.flip)
        for q in rows do
          stat := stat.test 2 (k ≤ q.k && q.k ≤ n && a.isSome && a != some .forming) (q.out side == a)
          stat := stat.test 4 (o ≤ k && k ≤ q.k && q.ins side) b
      stat := stat.test 7 true (!(r.u.isSome && r.v.isSome))
      stat := stat.test 8 true ((r.stage == some .bottom) == r.bu)
      stat := stat.test 9 true ((r.stage == some .top) == r.bv)
      stat := stat.test 10 true (middle == ([r.u,r.v].any fun a => a.isSome && a != some .forming))
      stat := stat.test 11 true (r.stage.isNone == (r.u.isNone && r.v.isNone))
      stat := stat.test 12 (k == o) ((r.stage == some .bottom) == up)
      stat := stat.test 13 (k == o) ((r.stage == some .top) == dn)
      for q in rows do
        stat := stat.test 14 (k ≤ q.k && q.k ≤ n && r.stage.isSome) q.stage.isSome
        stat := stat.test 16 (k ≤ q.k && q.k ≤ n && middle) (q.stage == some .middle)
        if q.k == k+1 then
          if let some a := r.stage then
            if let some b := q.stage then
              stat := stat.test 15 true (rhythmStep a b)
              stat := {stat with edges := stat.edges.modify (3*ri a+ri b) (·+1)}
  let witnesses := (List.range 17).foldl
    (fun arr i => arr.modify i (·+(decide (s.live[i]! < stat.live[i]!)).toNat)) stat.witnesses
  return {stat with
    witnesses, positive := stat.positive+(u || v).toNat,
    posBuy := stat.posBuy+u.toNat, posSell := stat.posSell+v.toNat,
    fail := stat.fail+f.toNat, complete := stat.complete+g.toNat}

def anchors {P : Type} [LinearOrder P] (d : Decomposition P) (s : Counts) : Counts := Id.run do
  let mut stat := {s with layers := s.layers+1}
  for o in (List.range (d.steps.length+1)).attach do
    have bound : o.val ≤ d.steps.length := by have := List.mem_range.mp o.property; omega
    let e := {d with ledger := {d.ledger with origin := o.val, originBounded := bound}}
    stat := inspect e stat
  return stat

def small (r : BlockRule.{0}) (ps : List Nat) (s : Counts) : Counts := Id.run do
  let xs := Sweep.segs ps
  if h : xs.IsChain (fun a b => a.dir ≠ b.dir) then
    let base : AltSeq Nat := ⟨xs,h⟩
    if let some t := Sweep.getTower r base then
      let mut stat := s
      for dep in [:t.cuts.length+1] do
        if let some d := Decomposition.ofTowerStage? t dep (Sweep.cert r dep) then
          stat := anchors d stat
        else panic! "层账本未通过"
      return stat
  panic! "未生成规范塔"

def handSweep : IO Counts := do
  let mut stat : Counts := {}
  for (ps,zc) in [(HandCases.failPrices,8),(HandCases.completePrices,9),
      (HandCases.touchPrices,9)] do
    for reverse in [false,true] do
      for depth in [0,1,2] do
        for keep in [true,false] do
          for tail in [[], [6], [6,2,7,1]] do
            let prices := ps ++ tail
            let xs := if reverse then prices.map (14-·) else prices
            match HandCases.certified? xs zc depth keep with
            | none => throw (IO.userError "手工分解认证失败")
            | some d => stat := inspect d {stat with layers := stat.layers+1}
  return stat

def execute : IO Unit := do
  let paths := (List.range 5).flatMap fun i => Sweep.paths (i+1)
  IO.println s!"小折线条数 {paths.length}"
  for (name,r) in [("九段",carryNineRule CarryNineParams.default),
      ("同级",sameLevelRule 0 noCapRule),("无封顶",noCapRule)] do
    let s := paths.foldl (fun s ps => small r ps s) {}
    IO.println s!"{name}: {repr s}"
  IO.println s!"共端79: {repr (anchors ChanTest.Fm2555TrendReachabilityWitnesses.joined79DecT {})}"
  IO.println s!"手工: {repr (← handSweep)}"
end Seal
def main := Seal.execute
