import ChanLab.Proved.Signal.Certifier
import Chan.Defs.Base.Instance
import Mathlib.Data.Rat.Cast.Order
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Level Chan.Defs.Order Chan.Defs.Center
open Chan.Defs.Signal ChanLab.Tower ChanLab.Signal
namespace Fund7a
abbrev rule := carryNineRule CarryNineParams.default
def quotes : List ℚ := [9,57/5,10,11,10,56/5,21/2,25/2,58/5,13]
def segmentTicks (ab : ℚ × ℚ) : List ℚ :=
  (List.range 9).map fun i => if i % 2 = 0 then ab.2 else ab.1
def prices := [9] ++ (quotes.zip quotes.tail).flatMap segmentTicks ++ [12]
def samples (ps : List ℚ) : List (Bar ℚ × Span) :=
  ps.zipIdx.map fun (p,i) => (⟨p,p,le_rfl⟩,⟨i,i,le_rfl⟩)
def base (ps : List ℚ) : AltSeq ℚ :=
  let xs := priceRuns (samples ps)
  ⟨xs.items.dropLast, xs.alternating.prefix (List.dropLast_prefix xs.items)⟩
open Chan.Proofs.CanonicalTower

/-- 收全完整前缀：只取已封口 priceRuns，绝不以活动末段提前建塔。 -/
def tower? (ps : List ℚ) := canonicalTower? rule .firstSegment (base ps)
theorem tower_total (ps : List ℚ) : (tower? ps).isSome := by
  obtain ⟨t,ht,_,_⟩ := canonicalTower?_isSome rule .firstSegment carry_det carry_minThree (base ps)
  exact Option.isSome_iff_exists.mpr ⟨t,ht⟩
def tower (ps : List ℚ) : LocalCanonicalDecomp rule .firstSegment (base ps) :=
  let t := (tower? ps).get (tower_total ps)
  have hc : IsLocalCanonical t = true := by
    obtain ⟨w,hw,hc,_⟩ := canonicalTower?_isSome rule .firstSegment carry_det carry_minThree (base ps)
    have he : tower? ps = some w := hw
    simpa only [t, Option.get_of_eq_some _ he] using hc
  ⟨t, validDecomp_of_localCanonical t hc, hc⟩
def certify (depth : Nat) := certifyStage (P := ℚ) .maxExt rule depth 0
def read (depth : Nat) (ps : List ℚ) :=
  Decomposition.ofTowerStage? (tower ps).val depth (certify depth)
def pre (n : Nat) := prices.take n
def atTime (n : Nat) := read 1 (pre n)
def ph (p : Option Phase) : Nat := match p with
  | some .oscillation => 1 | some .departure => 2 | some .transition => 3 | none => 0
def describe (d : Decomposition ℚ) :=
  (d.marks, d.steps.map (fun s => (s.entry,s.exit)), d.ledger.centers.map (fun z => (z.start,z.stop,z.core.lo,z.core.hi)),
   (List.range (d.steps.length+1)).map fun c => (ph (phaseAt d c), isThirdBuy d c))
end Fund7a
