import Chan.Proxy.Macd
import Chan.Proxy.MaArea
import Chan.Defs.Dynamics.StructImpulse
import Chan.Defs.Dynamics.Divergence
import Chan.Hypotheses.Dynamics
import Chan.Proofs.RealEndpoints
import ChanDyn.Agents
import ChanDyn.Thrust
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.EventuallyConst
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Audit2322
open Chan.Proxy Chan.Defs Chan.Defs.Alt Chan.Defs.Signal Chan.Defs.Level Chan.Defs.Order Chan.Defs.Center Chan.Defs.Dynamics Chan.Defs.Limits Chan.Proofs.RealEndpoints Chan.Hypotheses ChanDyn
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
def price (xs : List ℚ) (t : Nat) := xs.getD t 0
def span (a b : Nat) (h : a ≤ b) : Span := ⟨a,b,h⟩
def leg (a b : Nat) (ab : a < b) (p q : ℚ) : ImpulseLeg :=
  let s := Seg.ofBounds (if p ≤ q then .up else .down) ⟨min p q,max p q, min_le_max⟩ (span a b ab.le) p q
    ⟨min_le_left ..,le_max_left ..⟩ ⟨min_le_right ..,le_max_right ..⟩
  ⟨s, segDirectedEndpoints s, ab⟩
def singleton (a : ImpulseLeg) : ImpulseWindow := ⟨a,[],List.IsChain.singleton _⟩
def specA (a c : Span) (order : a.last ≤ c.first) (conv : EndpointConv) : ForceSpec :=
  ⟨⟨a,c,none,order⟩,⟨fun _ x => x⟩,.endpointDiff,conv⟩
def std (a b c d : Nat) (ab : a ≤ b) (cd : c ≤ d) (bc : b ≤ c) := specA (span a b ab) (span c d cd) bc .interiorOnly
theorem w1 : let x := price [10,14]; let f := fun seed t => emaSeq ⟨1/2, by decide +kernel, by decide +kernel, seed⟩ x t; [f (.priorState 0) 0,f (.priorState 0) 1,f (.atZero 0) 0,f (.atZero 0) 1] = [5,19/2,0,7] := by
  decide +kernel
def band : ZeroAxisBoundData := ⟨fun _ => 101,0,9,by decide +kernel,101,0,by decide +kernel,fun _ _ => by decide +kernel⟩
theorem w2 : let a := (25/27 : ℚ)^9-(11/13 : ℚ)^9; band.delta = 0 ∧ band.dif .firstValue = 0 ∧ band.dif (.priorState 100) = a ∧ 0 < a ∧ band.bound 1 = a ∧ band.SeedWithinDelta (.priorState 100) 1 := by
  decide +kernel
theorem w3 : let f := fun seed t => macdSeq ⟨1,3,3,by decide +kernel,seed,seed,seed⟩ (price [10,14]) t; f .firstValue 0 = ⟨0,0,0⟩ ∧ f .firstValue 1 = ⟨2,1,2⟩ ∧ f (.priorState 0) 0 = ⟨5,5/2,5⟩ := by
  decide +kernel
theorem w4 : endpointDiff (price [1,5]) 1 0 = 0 ∧ posVar (price [1,5]) 1 0 - negVar (price [1,5]) 1 0 = 0 := by
  decide +kernel
theorem w5 : let l := price [10,10]; let b := price [8,6]; let c := price [12,8]; [maAvgForce b l 0 1 (by decide +kernel), maSignedAvgForce b l 0 1 (by decide +kernel),maAvgForce c l 0 1 (by decide +kernel),maSignedAvgForce c l 0 1 (by decide +kernel)] = [3,-3,2,0] := by
  decide +kernel
theorem w6 : let s := Seg.ofBounds .up ⟨0,10,by decide +kernel⟩ (span 0 4 (by decide +kernel)) 2 6 (by decide +kernel) (by decide +kernel); segSlope s (segDirectedEndpoints s) (by decide +kernel) = 1 := by
  decide +kernel
theorem w7 : impulseFromRest .down (singleton (leg 0 1 (by decide +kernel) 10 4)) = ⟨6,6⟩ ∧ impulseFromRest .down (singleton (leg 2 3 (by decide +kernel) 4 2)) = ⟨2,2⟩ := by
  decide +kernel
theorem w8 : let w := singleton (leg 0 1 (by decide +kernel) 0 5); impulseZero .endpointDiff .up 2 w = 3 ∧ impulseZero .posVar .up 2 w = 3 := by
  decide +kernel
def legWindow (a b c : ImpulseLeg)
    (connected : [a,b,c].IsChain ImpulseLeg.followedBy) :
    ImpulseWindow := ⟨a,[b,c],connected⟩


def breakBW := legWindow (leg 0 1 (by decide +kernel) 0 5)
  (leg 1 2 (by decide +kernel) 5 4) (leg 2 3 (by decide +kernel) 4 6) (by decide +kernel)

def breakCW := legWindow (leg 0 1 (by decide +kernel) 0 4)
  (leg 1 2 (by decide +kernel) 4 3) (leg 2 3 (by decide +kernel) 3 7) (by decide +kernel)

def detourCW := legWindow (leg 0 1 (by decide +kernel) 0 4)
  (leg 1 9 (by decide +kernel) 4 3) (leg 9 10 (by decide +kernel) 3 8) (by decide +kernel)

theorem w9 : impulseFromRest .up breakBW = ⟨2,8⟩ ∧ impulseFromRest .up breakCW = ⟨4,9⟩ ∧ impulseFromRest .up (singleton (leg 0 1 (by decide +kernel) 0 4)) = ⟨4,4⟩ ∧ impulseFromRest .up detourCW = ⟨5,73/8⟩ := by
  decide +kernel
theorem w10 : let w : ForceWindow := ⟨span 0 2 (by decide +kernel),span 5 7 (by decide +kernel),some (span 2 5 (by decide +kernel),⟨10,12,by decide +kernel⟩),by decide +kernel⟩; w.anchor.isSome = true ∧ ¬ ((span 5 7 (by decide +kernel)).last ≤ (span 0 2 (by decide +kernel)).first) := by
  decide +kernel
theorem w11 : let s := std 0 1 2 3 (by decide +kernel) (by decide +kernel) (by decide +kernel); let p := {s with potential := ⟨fun _ x => max x 0⟩}; let q := {s with endpoint := EndpointConv.withPredecessor}; evalForce p [10,6] .down .earlier = some 4 ∧ evalForce q [0,10,10,15] .up .earlier = none ∧ forceWeaker .strict q [0,10,10,15] .up = false := by
  decide +kernel
def priceTable (legs : List ImpulseLeg) (i : Fin (legs.map (·.seg)).length) :
    DirectedEndpoints (legs.map (·.seg))[i.val] := by
  have hi : i.val < legs.length := by simpa only [List.length_map] using i.isLt
  rw [List.getElem_map]
  exact legs[i.val].prices


def witnessRule : BlockRule.{0} := ⟨fun _ _ _ _ _ => some 1, fun _ _ _ _ _ => true⟩


def oneFrame (h₀ : List ℚ) (f : DivFrame witnessRule 0 h₀) :
    DivAnalysis witnessRule :=
  fun k h => if hk : k = 0 then if hh : h = h₀ then some (hk.symm ▸ (hh.symm ▸ f)) else none else none


def twoFrames (h₀ h₁ : List ℚ) (f : DivFrame witnessRule 0 h₀)
    (g : DivFrame witnessRule 0 h₁) : DivAnalysis witnessRule :=
  fun k h => (oneFrame h₀ f k h).orElse (fun _ => oneFrame h₁ g k h)


def w13aH : List ℚ := [0,10,6,9,7,11]


def w13aLegs : List ImpulseLeg :=
  [leg 0 1 (by decide +kernel) (price w13aH 0) (price w13aH 1),
   leg 1 2 (by decide +kernel) (price w13aH 1) (price w13aH 2),
   leg 2 3 (by decide +kernel) (price w13aH 2) (price w13aH 3),
   leg 3 4 (by decide +kernel) (price w13aH 3) (price w13aH 4),
   leg 4 5 (by decide +kernel) (price w13aH 4) (price w13aH 5)]


def z13a : Center ℚ :=
  ⟨1, (w13aLegs[1]).seg, (w13aLegs[2]).seg, (w13aLegs[3]).seg, [], by decide +kernel, by
    intro s hs; simp at hs⟩


def w13aASteps : List (Seg ℚ) :=
  ((w13aLegs).take 4).map (·.seg)


def w13aAStage : Decomposition ℚ where
  depth := 0
  rule := witnessRule
  steps := w13aASteps
  closingDir? := fun i => w13aASteps[i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl
  marks := [0]
  ledger := {
    validMarks := by
      refine ⟨by decide +kernel, by decide +kernel, ?_⟩
      intro j h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      decide +kernel
    price := priceTable (w13aLegs.take 4)
    legal := by intro p h; simp at h
    completed := []
    aligned := rfl
    centers := [z13a]
    chronological := by decide +kernel
    actual := by
      intro z h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      decide +kernel
    respectsCuts := by
      intro z h j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h hj
      rcases h with rfl
      (rcases hj with rfl)
      decide +kernel
    accounts := by
      intro b hb
      simp at hb
    origin := 0
    originBounded := by decide +kernel
  }


def w13aAFrame : DivFrame witnessRule 0 w13aH where
  stage := w13aAStage
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 4 at i
    fin_cases i <;> decide +kernel
  chronological := by decide +kernel
  opened := some 4
  boundary := by
    intro j h
    have eq := Option.some.inj h; subst j; exact ⟨by decide +kernel, Or.inl (by decide +kernel)⟩

def w13bH : List ℚ := [16,20,14,24,16,25]


def w13bLegs : List ImpulseLeg :=
  [leg 0 1 (by decide +kernel) (price w13bH 0) (price w13bH 1),
   leg 1 2 (by decide +kernel) (price w13bH 1) (price w13bH 2),
   leg 2 3 (by decide +kernel) (price w13bH 2) (price w13bH 3),
   leg 3 4 (by decide +kernel) (price w13bH 3) (price w13bH 4),
   leg 4 5 (by decide +kernel) (price w13bH 4) (price w13bH 5)]


def z13b : Center ℚ :=
  ⟨0, (w13bLegs[0]).seg, (w13bLegs[1]).seg, (w13bLegs[2]).seg, [], by decide +kernel, by
    intro s hs; simp at hs⟩


def w13bASteps : List (Seg ℚ) :=
  ((w13bLegs).take 4).map (·.seg)


def w13bAStage : Decomposition ℚ where
  depth := 0
  rule := witnessRule
  steps := w13bASteps
  closingDir? := fun i => w13bASteps[i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl
  marks := [0]
  ledger := {
    validMarks := by
      refine ⟨by decide +kernel, by decide +kernel, ?_⟩
      intro j h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      decide +kernel
    price := priceTable (w13bLegs.take 4)
    legal := by intro p h; simp at h
    completed := []
    aligned := rfl
    centers := [z13b]
    chronological := by decide +kernel
    actual := by
      intro z h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      decide +kernel
    respectsCuts := by
      intro z h j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h hj
      rcases h with rfl
      (rcases hj with rfl)
      decide +kernel
    accounts := by
      intro b hb
      simp at hb
    origin := 0
    originBounded := by decide +kernel
  }


def w13bAFrame : DivFrame witnessRule 0 w13bH where
  stage := w13bAStage
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 4 at i
    fin_cases i <;> decide +kernel
  chronological := by decide +kernel
  opened := some 4
  boundary := by
    intro j h
    have eq := Option.some.inj h; subst j; exact ⟨by decide +kernel, Or.inl (by decide +kernel)⟩

def w14H : List ℚ := [0,2,0,2,8,5,10,12,10,12,10,17]


def w14Legs : List ImpulseLeg :=
  [leg 0 1 (by decide +kernel) (price w14H 0) (price w14H 1),
   leg 1 2 (by decide +kernel) (price w14H 1) (price w14H 2),
   leg 2 3 (by decide +kernel) (price w14H 2) (price w14H 3),
   leg 3 4 (by decide +kernel) (price w14H 3) (price w14H 4),
   leg 4 5 (by decide +kernel) (price w14H 4) (price w14H 5),
   leg 5 6 (by decide +kernel) (price w14H 5) (price w14H 6),
   leg 7 8 (by decide +kernel) (price w14H 7) (price w14H 8),
   leg 8 9 (by decide +kernel) (price w14H 8) (price w14H 9),
   leg 9 10 (by decide +kernel) (price w14H 9) (price w14H 10),
   leg 10 11 (by decide +kernel) (price w14H 10) (price w14H 11)]


def p14 : Center ℚ :=
  ⟨0, (w14Legs[0]).seg, (w14Legs[1]).seg, (w14Legs[2]).seg, [], by decide +kernel, by
    intro s hs; simp at hs⟩


def z14 : Center ℚ :=
  ⟨6, (w14Legs[6]).seg, (w14Legs[7]).seg, (w14Legs[8]).seg, [], by decide +kernel, by
    intro s hs; simp at hs⟩


def w14ASteps : List (Seg ℚ) :=
  ((w14Legs).take 9).map (·.seg)


def w14AStage : Decomposition ℚ where
  depth := 0
  rule := witnessRule
  steps := w14ASteps
  closingDir? := fun i => w14ASteps[i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl
  marks := [0]
  ledger := {
    validMarks := by
      refine ⟨by decide +kernel, by decide +kernel, ?_⟩
      intro j h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      decide +kernel
    price := priceTable (w14Legs.take 9)
    legal := by intro p h; simp at h
    completed := []
    aligned := rfl
    centers := [p14,z14]
    chronological := by decide +kernel
    actual := by
      intro z h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      all_goals decide +kernel
    respectsCuts := by
      intro z h j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h hj
      rcases h with rfl | rfl
      all_goals (rcases hj with rfl)
      all_goals decide +kernel
    accounts := by
      intro b hb
      simp at hb
    origin := 0
    originBounded := by decide +kernel
  }


def w14AFrame : DivFrame witnessRule 0 w14H where
  stage := w14AStage
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 9 at i
    fin_cases i <;> decide +kernel
  chronological := by decide +kernel
  opened := some 10
  boundary := by
    intro j h
    have eq := Option.some.inj h; subst j; exact ⟨by decide +kernel, Or.inl (by decide +kernel)⟩


def w15H : List ℚ := [7,14,10,12,10,29/2,11,15]


def w15Legs : List ImpulseLeg :=
  [leg 0 1 (by decide +kernel) (price w15H 0) (price w15H 1),
   leg 1 2 (by decide +kernel) (price w15H 1) (price w15H 2),
   leg 2 3 (by decide +kernel) (price w15H 2) (price w15H 3),
   leg 3 4 (by decide +kernel) (price w15H 3) (price w15H 4),
   leg 4 5 (by decide +kernel) (price w15H 4) (price w15H 5),
   leg 5 6 (by decide +kernel) (price w15H 5) (price w15H 6),
   leg 6 7 (by decide +kernel) (price w15H 6) (price w15H 7)]


def z15 : Center ℚ :=
  ⟨1, (w15Legs[1]).seg, (w15Legs[2]).seg, (w15Legs[3]).seg, [], by decide +kernel, by
    intro s hs; simp at hs⟩


def w15Steps : List (Seg ℚ) :=
  ((w15Legs).take 6).map (·.seg)


def w15Stage : Decomposition ℚ where
  depth := 0
  rule := witnessRule
  steps := w15Steps
  closingDir? := fun i => w15Steps[i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl
  marks := [0]
  ledger := {
    validMarks := by
      refine ⟨by decide +kernel, by decide +kernel, ?_⟩
      intro j h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      decide +kernel
    price := priceTable (w15Legs.take 6)
    legal := by intro p h; simp at h
    completed := []
    aligned := rfl
    centers := [z15]
    chronological := by decide +kernel
    actual := by
      intro z h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      decide +kernel
    respectsCuts := by
      intro z h j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h hj
      rcases h with rfl
      (rcases hj with rfl)
      decide +kernel
    accounts := by
      intro b hb
      simp at hb
    origin := 0
    originBounded := by decide +kernel
  }


def w15Frame : DivFrame witnessRule 0 w15H where
  stage := w15Stage
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 6 at i
    fin_cases i <;> decide +kernel
  chronological := by decide +kernel
  opened := some 6
  boundary := by
    intro j h
    have eq := Option.some.inj h; subst j; exact ⟨by decide +kernel, Or.inl (by decide +kernel)⟩



def w16PH : List ℚ := [0,3,0,3,12,10,12,10,20]


def w16PLegs : List ImpulseLeg :=
  [leg 0 1 (by decide +kernel) (price w16PH 0) (price w16PH 1),
   leg 1 2 (by decide +kernel) (price w16PH 1) (price w16PH 2),
   leg 2 3 (by decide +kernel) (price w16PH 2) (price w16PH 3),
   leg 3 4 (by decide +kernel) (price w16PH 3) (price w16PH 4),
   leg 4 5 (by decide +kernel) (price w16PH 4) (price w16PH 5),
   leg 5 6 (by decide +kernel) (price w16PH 5) (price w16PH 6),
   leg 6 7 (by decide +kernel) (price w16PH 6) (price w16PH 7),
   leg 7 8 (by decide +kernel) (price w16PH 7) (price w16PH 8)]


def p16 : Center ℚ :=
  ⟨0, (w16PLegs[0]).seg, (w16PLegs[1]).seg, (w16PLegs[2]).seg, [], by decide +kernel, by
    intro s hs; simp at hs⟩


def z16 : Center ℚ :=
  ⟨4, (w16PLegs[4]).seg, (w16PLegs[5]).seg, (w16PLegs[6]).seg, [], by decide +kernel, by
    intro s hs; simp at hs⟩


def w16PSteps : List (Seg ℚ) :=
  ((w16PLegs).take 7).map (·.seg)


def w16PStage : Decomposition ℚ where
  depth := 0
  rule := witnessRule
  steps := w16PSteps
  closingDir? := fun i => w16PSteps[i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl
  marks := [0]
  ledger := {
    validMarks := by
      refine ⟨by decide +kernel, by decide +kernel, ?_⟩
      intro j h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      decide +kernel
    price := priceTable (w16PLegs.take 7)
    legal := by intro p h; simp at h
    completed := []
    aligned := rfl
    centers := [p16,z16]
    chronological := by decide +kernel
    actual := by
      intro z h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      all_goals decide +kernel
    respectsCuts := by
      intro z h j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h hj
      rcases h with rfl | rfl
      all_goals (rcases hj with rfl)
      all_goals decide +kernel
    accounts := by
      intro b hb
      simp at hb
    origin := 0
    originBounded := by decide +kernel
  }


def w16PFrame : DivFrame witnessRule 0 w16PH where
  stage := w16PStage
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 7 at i
    fin_cases i <;> decide +kernel
  chronological := by decide +kernel
  opened := some 7
  boundary := by
    intro j h
    have eq := Option.some.inj h; subst j; exact ⟨by decide +kernel, Or.inl (by decide +kernel)⟩



def w16EH : List ℚ := [0,3,0,3,12,10,12,10,20,8,9]


def w16ELegs : List ImpulseLeg :=
  [leg 0 1 (by decide +kernel) (price w16EH 0) (price w16EH 1),
   leg 1 2 (by decide +kernel) (price w16EH 1) (price w16EH 2),
   leg 2 3 (by decide +kernel) (price w16EH 2) (price w16EH 3),
   leg 3 4 (by decide +kernel) (price w16EH 3) (price w16EH 4),
   leg 4 5 (by decide +kernel) (price w16EH 4) (price w16EH 5),
   leg 5 6 (by decide +kernel) (price w16EH 5) (price w16EH 6),
   leg 6 7 (by decide +kernel) (price w16EH 6) (price w16EH 7),
   leg 7 8 (by decide +kernel) (price w16EH 7) (price w16EH 8),
   leg 8 9 (by decide +kernel) (price w16EH 8) (price w16EH 9),
   leg 9 10 (by decide +kernel) (price w16EH 9) (price w16EH 10)]


def z16E : Center ℚ :=
  ⟨4, (w16ELegs[4]).seg, (w16ELegs[5]).seg, (w16ELegs[6]).seg, [(w16ELegs[7]).seg, (w16ELegs[8]).seg], by decide +kernel, by
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> decide +kernel⟩


def w16ESteps : List (Seg ℚ) :=
  ((w16ELegs).take 10).map (·.seg)


def w16Finished : Finished w16ESteps where
  first := 0
  stop := 9
  bounded := by decide +kernel
  centers := [p16,z16E]
  inside := by
    intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    all_goals decide +kernel
  ordered := by decide +kernel
  accounted := by
    intro i _ _ hi seed
    change i + 3 ≤ 9 at hi
    have hh : i ≤ 9 - 3 := by omega
    interval_cases i <;> revert seed <;> decide +kernel



def w16EStage : Decomposition ℚ where
  depth := 0
  rule := witnessRule
  steps := w16ESteps
  closingDir? := fun i => w16ESteps[i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl
  marks := [0,9]
  ledger := {
    validMarks := by
      refine ⟨by decide +kernel, by decide +kernel, ?_⟩
      intro j h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      all_goals decide +kernel
    price := priceTable (w16ELegs.take 10)
    legal := by intro _ _; rfl
    completed := [w16Finished]
    aligned := rfl
    centers := [p16,z16E]
    chronological := by decide +kernel
    actual := by
      intro z h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      all_goals decide +kernel
    respectsCuts := by
      intro z h j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h hj
      rcases h with rfl | rfl
      all_goals (rcases hj with rfl | rfl)
      all_goals decide +kernel
    accounts := by
      intro b hb
      simp only [List.mem_singleton] at hb; subst b; rfl
    origin := 0
    originBounded := by decide +kernel
  }


def w16EFrame : DivFrame witnessRule 0 w16EH where
  stage := w16EStage
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 10 at i
    fin_cases i <;> decide +kernel
  chronological := by decide +kernel
  opened := none
  boundary := by
    intro j h
    cases h
theorem w13 : ConsolDivEntry witnessRule (oneFrame w13aH w13aAFrame) 0 0 w13aH  .up (std 0 1 4 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)) .strict = true ∧ ConsolDivRepeat witnessRule (oneFrame w13bH w13bAFrame) 0 0 w13bH  .up (std 2 3 4 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)) .strict = true := by
  decide +kernel
theorem w14 : TrendDiv witnessRule (oneFrame w14H w14AFrame) 0 0 w14H  .up (std 3 6 10 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)) .strict = true := by
  decide +kernel
theorem w15 : DivConfirmed witnessRule (oneFrame w15H w15Frame) 0 0 w15H [8] .up (std 4 5 6 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)) .strict = true ∧ DivTouchedCore witnessRule (oneFrame w15H w15Frame) 0 0 w15H [8] .up (std 4 5 6 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)) .strict = false := by
  decide +kernel
theorem w16 : trendEndClassify witnessRule (twoFrames w16PH w16EH w16PFrame w16EFrame) 0 0 w16PH [8,9] .up (std 3 4 7 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)) .strict .reverseThird = true := by
  decide +kernel
theorem w19 : PrefixObservable (fun x : Nat → ℚ => ∃ t, x t = 1) := by
  intro x hx
  obtain ⟨t, ht⟩ := hx
  refine ⟨t + 1, fun y hp => ⟨t, ?_⟩⟩
  have e := congrArg (fun xs : List ℚ => xs[t]?) hp
  have bound : t < t + 1 := Nat.lt_succ_self t
  simpa only [prefixOf, List.getElem?_ofFn, dite_eq_left bound,
    Option.some.injEq, ht] using e
def coast (t : Nat) : ℚ := 10 + 5 * (t : ℚ) - (t : ℚ)^2
theorem w25 : ExhaustionHyp (fun i => coast (i+2) - 2*coast (i+1) + coast i - (-2)) .up 0 0 := by
  constructor
  · decide
  · intro n
    have hz (i : ℕ) : coast (i+2) - 2*coast (i+1) + coast i - (-2) = 0 := by simp [coast]; ring
    simp [hz]
theorem w27 : SymUnimodalBarGroupHyp [1,2,2,1] ∧ 2 * halfPeakArea [1,2,2,1] = 6 := by
  exact ⟨⟨by decide +kernel,by decide +kernel,by intro a ha; simp at ha; rcases ha with rfl|rfl|rfl|rfl <;> decide,by decide +kernel⟩,by decide +kernel⟩
def syncA : TaggedMarket :=
  ⟨{⟨0⟩, ⟨1⟩}, (fun t => if t < 2 then [⟨⟨0⟩,.up,10 + (t : ℚ),1⟩,⟨⟨1⟩,.up,10 + (t : ℚ),1⟩] else []),
    (by
      intro t e he
      split at he
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> simp
      · simp at he), 10⟩
theorem w28b : ¬ NonIdenticalTrading syncA := by
  rintro ⟨t, u, a, ha, b, hb, _, excludes⟩
  change a ∈ (if t < 2 then _ else []) at ha
  change b ∈ (if u < 2 then _ else []) at hb
  have ht : t < 2 := by by_contra h; simp [h] at ha
  have hu : u < 2 := by by_contra h; simp [h] at hb
  simp only [ite_eq_left ht, List.mem_cons, List.not_mem_nil, or_false] at ha
  simp only [ite_eq_left hu, List.mem_cons, List.not_mem_nil, or_false] at hb
  have up : a.side = .up := by rcases ha with rfl | rfl <;> rfl
  rcases hb with rfl | rfl
  · exact excludes ⟨⟨0⟩,.up,10 + (t : ℚ),1⟩ (by simp [syncA, ht]) rfl up.symm
  · exact excludes ⟨⟨1⟩,.up,10 + (t : ℚ),1⟩ (by simp [syncA, ht]) rfl up.symm
def restoreA (x : ℚ) : ℚ :=
  if 0 < x then -2 else if x < -1 then 2 else 0


def modelA (rho : ℚ) (force : Nat → ℚ) : Nat → ℚ × ℚ
  | 0 => (1, 0)
  | t + 1 =>
    let (x,v) := modelA rho force t
    let v' := rho * v + restoreA x + force t
    (x + v', v')
def thrust (start : Nat) (f : ℚ) (t : Nat) : ℚ := if t = start then f else 0
def mA (ρ : ℚ) (h : 0 ≤ ρ ∧ ρ ≤ 1) (f : Nat → ℚ) : ThrustModel where
  center := ⟨-1,0,by decide +kernel⟩
  position t := (modelA ρ f t).1
  velocity t := (modelA ρ f t).2
  restoring := restoreA
  thrust := f
  rho := ρ
  rhoBounds := h
  kick _ := rfl
  drift _ := rfl
theorem w29w32 : let m := mA (1/2) (by decide +kernel); (m (thrust 0 (8/3))).position 2 = 0 ∧ (m (thrust 0 3)).position 2 = 1/2 ∧ (mA 1 (by decide +kernel) (thrust 0 (8/3))).position 2 = 1/3 ∧ BudgetBound (m (thrust 0 (8/3))) 0 2 (8/3) (8/3) ∧ BudgetBound (m (thrust 2 1)) 2 2 1 (5/2) := by
  decide +kernel
def vec (a b : ℚ) (j : Fin 2) : ℚ := if j = 0 then a else b


def bOrbit (k0 k1 : ℚ) (x : Fin 1 → Fin 2 → ℚ) : ℕ → Fin 1 → Fin 2 → ℚ
  | 0 => x
  | t + 1 => fun i =>
    let s := bOrbit k0 k1 x t i
    vec ((1 - k0) * s 0 - k1 * s 1) (s 0)


def modelB (k0 k1 : ℚ) : AsyncAgentSystem 1 2 where
  active _ _ := true
  seen t _ := t
  causal _ _ := le_rfl
  contribute _ v := v
  respond _ _ v := vec ((1 - k0) * v 0 - k1 * v 1) (v 0)
  orbit := bOrbit k0 k1
  initial _ := rfl
  update x t i := by
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp [bOrbit]


def bCoord (k0 k1 : ℚ) (x : Fin 1 → Fin 2 → ℚ) (t : ℕ) (j : Fin 2) : ℚ :=
  (modelB k0 k1).orbit x t 0 j

private theorem bCoord_succ_zero (k0 k1 : ℚ) (x : Fin 1 → Fin 2 → ℚ) (t : ℕ) :
    bCoord k0 k1 x (t+1) 0 = (1-k0)*bCoord k0 k1 x t 0-k1*bCoord k0 k1 x t 1 := rfl

private theorem bCoord_succ_one (k0 k1 : ℚ) (x : Fin 1 → Fin 2 → ℚ) (t : ℕ) :
    bCoord k0 k1 x (t+1) 1 = bCoord k0 k1 x t 0 := rfl

private theorem bCoord_two (c : ℚ) (x : Fin 1 → Fin 2 → ℚ) (t : ℕ) (j : Fin 2) :
    bCoord 1 c x (t+2) j = -c * bCoord 1 c x t j := by
  fin_cases j
  · change bCoord 1 c x (t+2) 0 = -c * bCoord 1 c x t 0
    rw [show t+2 = (t+1)+1 by omega, bCoord_succ_zero, bCoord_succ_one]
    ring
  · change bCoord 1 c x (t+2) 1 = -c * bCoord 1 c x t 1
    rw [show t+2 = (t+1)+1 by omega, bCoord_succ_one, bCoord_succ_zero]
    ring

private theorem twoStep_pow (f : ℕ → ℚ) (c : ℚ) (h : ∀ t, f (t+2) = c * f t)
    (n r : ℕ) : f (2*n+r) = c^n * f r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)+r = 2*n+r+2 by omega, h, ih, pow_succ]
    ring

private theorem twoStep_abs (f : ℕ → ℚ) (c : ℚ) (h : ∀ t, f (t+2) = c * f t)
    (t : ℕ) : |f t| = |c|^(t/2) * |f (t%2)| := by
  have he := twoStep_pow f c h (t/2) (t%2)
  rw [show 2*(t/2)+t%2 = t by omega] at he
  rw [he, abs_mul, abs_pow]

private theorem half_lt (f : ℕ → ℚ) (h : ∀ t, f (t+2) = -(1/2) * f t)
    (ε : ℚ) (h0 : |f 0| < ε) (h1 : |f 1| < ε) (t : ℕ) : |f t| < ε := by
  have hr : |f (t%2)| < ε := by
    rcases (show t%2=0 ∨ t%2=1 by omega) with he | he
    · simpa [he] using h0
    · simpa [he] using h1
  rw [twoStep_abs f _ h]
  norm_num
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))).trans_lt hr

private theorem half_eventual (f : ℕ → ℚ) (h : ∀ t, f (t+2) = -(1/2) * f t)
    (ε : ℚ) (he : 0 < ε) : ∃ n : ℕ, ∀ t ≥ n, |f t| < ε := by
  let M := max |f 0| |f 1| + 1
  have hM : 0 < M := by
    have hn : 0 ≤ max |f 0| |f 1| := (abs_nonneg _).trans (le_max_left ..)
    dsimp [M]
    linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos he hM) (show (1/2:ℚ) < 1 by norm_num)
  refine ⟨2*n, fun t ht => ?_⟩
  have hr : |f (t%2)| ≤ M := by
    rcases (show t%2=0 ∨ t%2=1 by omega) with hh | hh
    · rw [hh]
      exact (le_max_left ..).trans (by dsimp [M]; linarith)
    · rw [hh]
      exact (le_max_right ..).trans (by dsimp [M]; linarith)
  have hp : (1/2:ℚ)^(t/2) ≤ (1/2:ℚ)^n := by
    rw [show t/2=n+(t/2-n) by omega, pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  rw [twoStep_abs f _ h]
  norm_num
  calc
    _ ≤ (1/2:ℚ)^n * M := mul_le_mul hp hr (abs_nonneg _) (by positivity)
    _ < ε := (lt_div_iff₀ hM).mp hn


def zeroOne : Fin 1 → Fin 2 → ℚ := fun _ _ => 0

private theorem modelB_half_stable :
    AsymptoticStable (modelB 1 (1/2)) (fun _ => True) zeroOne := by
  refine ⟨trivial, ?_, ?_, ?_⟩
  · intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      funext i d
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      have h0 := congrFun (congrFun ih 0) 0
      have h1 := congrFun (congrFun ih 0) 1
      change bCoord 1 (1/2) zeroOne t 0 = 0 at h0
      change bCoord 1 (1/2) zeroOne t 1 = 0 at h1
      fin_cases d
      · change bCoord 1 (1/2) zeroOne (t+1) 0 = 0
        rw [bCoord_succ_zero, h0, h1]
        ring
      · change bCoord 1 (1/2) zeroOne (t+1) 1 = 0
        rw [bCoord_succ_one, h0]
  · intro ε he
    refine ⟨ε, he, ?_⟩
    intro x _ hx t i d
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change |bCoord 1 (1/2) x t d - 0| < ε
    rw [sub_zero]
    have h0 (j : Fin 2) : |bCoord 1 (1/2) x 0 j| < ε := by
      change |x 0 j| < ε
      simpa [zeroOne] using hx 0 j
    have h1 (j : Fin 2) : |bCoord 1 (1/2) x 1 j| < ε := by
      fin_cases j
      · change |bCoord 1 (1/2) x (0+1) 0| < ε
        rw [bCoord_succ_zero]
        norm_num [abs_mul]
        have hpos := abs_nonneg (bCoord 1 (1/2) x 0 1)
        linarith [h0 1]
      · change |bCoord 1 (1/2) x (0+1) 1| < ε
        exact h0 0
    exact half_lt (fun t => bCoord 1 (1/2) x t d) (fun t => bCoord_two _ _ t d) ε (h0 d) (h1 d) t
  · intro x _ ε he
    obtain ⟨n0, h0⟩ := half_eventual (fun t => bCoord 1 (1/2) x t 0)
      (fun t => bCoord_two _ _ t 0) ε he
    obtain ⟨n1, h1⟩ := half_eventual (fun t => bCoord 1 (1/2) x t 1)
      (fun t => bCoord_two _ _ t 1) ε he
    refine ⟨max n0 n1, ?_⟩
    intro t ht i d
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change |bCoord 1 (1/2) x t d - 0| < ε
    rw [sub_zero]
    fin_cases d
    · exact h0 t ((le_max_left ..).trans ht)
    · exact h1 t ((le_max_right ..).trans ht)

private theorem periodic_not_eventual (f : ℕ → ℚ) (p : ℕ) (hp : 0 < p)
    (period : ∀ t, f (t+p) = f t) (h0 : f 0 = 1) :
    ¬ ∃ n : ℕ, ∀ t ≥ n, |f t| < 1 := by
  have hmul (n : ℕ) : f (p*n) = 1 := by
    induction n with
    | zero => simpa using h0
    | succ n ih => rw [Nat.mul_succ, period, ih]
  rintro ⟨n, hn⟩
  have hle : n ≤ p*n := by simpa using Nat.mul_le_mul_right n (show 1 ≤ p by omega)
  have hbad := hn (p*n) hle
  norm_num [hmul] at hbad

private theorem bNotStable (k0 k1 : ℚ) (x : Fin 1 → Fin 2 → ℚ)
    (hn : ¬ ∃ n : ℕ, ∀ t ≥ n, |bCoord k0 k1 x t 0| < 1) :
    ¬ AsymptoticStable (modelB k0 k1) (fun _ => True) zeroOne := by
  intro h
  apply hn
  obtain ⟨n, ht⟩ := h.2.2.2 x trivial 1 (by norm_num)
  refine ⟨n, fun t hnt => ?_⟩
  simpa [bCoord, zeroOne] using ht t hnt 0 0


def oneOsc : Fin 1 → Fin 2 → ℚ := fun _ => vec 1 (-1)

private theorem modelB_period_four (t : ℕ) (j : Fin 2) :
    bCoord 1 1 oneOsc (t+4) j = bCoord 1 1 oneOsc t j := by
  rw [show t+4 = t+2+2 by omega, bCoord_two, bCoord_two]
  ring

private theorem modelB_alternating (t : ℕ) (j : Fin 2) :
    bCoord (5/2) (1/2) oneOsc (t+1) j = -bCoord (5/2) (1/2) oneOsc t j := by
  induction t generalizing j with
  | zero =>
    fin_cases j <;>
      norm_num [bCoord, modelB, bOrbit, oneOsc, vec]
  | succ t ih =>
    fin_cases j
    · change bCoord (5/2) (1/2) oneOsc (t+1+1) 0 = -bCoord (5/2) (1/2) oneOsc (t+1) 0
      conv_rhs => rw [bCoord_succ_zero]
      rw [bCoord_succ_zero, ih 0, ih 1]
      ring
    · change bCoord (5/2) (1/2) oneOsc (t+1+1) 1 = -bCoord (5/2) (1/2) oneOsc (t+1) 1
      conv_rhs => rw [bCoord_succ_one]
      rw [bCoord_succ_one, ih 0]
def cancelA : AsyncAgentSystem 2 1 where
  active _ _ := true
  seen t _ := t
  causal _ _ := le_rfl
  contribute _ v := v
  respond i x _ d := if i = 0 then x d + 1 else x d - 1
  orbit x t i d := if i = 0 then x i d + (t : ℚ) else x i d - (t : ℚ)
  initial x := by funext i d; split <;> simp
  update x t i := by
    funext d
    by_cases h : i = 0 <;> simp [h, Nat.cast_add] <;> ring
theorem w34w35 : AsymptoticStable (modelB 1 (1/2)) (fun _ => True) zeroOne ∧ (∀ t j, bCoord 1 1 oneOsc (t+4) j = bCoord 1 1 oneOsc t j) ∧ ¬ AsymptoticStable (modelB 1 1) (fun _ => True) zeroOne ∧ (∀ t j, bCoord (5/2) (1/2) oneOsc (t+1) j = -bCoord (5/2) (1/2) oneOsc t j) ∧ ¬ AsymptoticStable (modelB (5/2) (1/2)) (fun _ => True) zeroOne ∧ ¬ AsymptoticStable cancelA (fun _ => True) (fun _ _ => 0) := by
  refine ⟨modelB_half_stable, modelB_period_four, ?_, modelB_alternating, ?_,
    ?_⟩
  · exact bNotStable 1 1 oneOsc (periodic_not_eventual (fun t => bCoord 1 1 oneOsc t 0) 4
      (by decide +kernel) (fun t => modelB_period_four t 0) rfl)
  · apply bNotStable (5/2) (1/2) oneOsc
    apply periodic_not_eventual _ 2 (by decide +kernel) _ rfl
    intro t
    rw [show t+2 = t+1+1 by omega, modelB_alternating, modelB_alternating, neg_neg]
  · intro h
    obtain ⟨n, hn⟩ := h.2.2.2 (fun _ _ => 0) trivial 1 (by norm_num)
    have ht := hn (n+1) (by omega) 0 0
    have nonneg : (0 : ℚ) ≤ (n : ℚ) := by positivity
    simp [cancelA, Nat.cast_add, abs_of_nonneg (by linarith : 0 ≤ (n : ℚ) + 1)] at ht
    linarith


end Audit2322
