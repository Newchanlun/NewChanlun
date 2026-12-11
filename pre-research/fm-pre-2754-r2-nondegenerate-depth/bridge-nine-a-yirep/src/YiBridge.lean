module
public import YiReader
@[expose] public section
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center Chan.Defs.Order
open Scratch.W5M9
universe u
variable {P : Type u} [LinearOrder P]
namespace Yi

structure ClosedTriple (p : TrendTypeParams) (sub : BlockRule.{u}) (xs : List (Seg P)) (a : Nat) : Prop where
  startCut : a ∈ subRow (R p sub) 0 xs
  stopCut : a+3 ∈ subRow (R p sub) 0 xs
  adjacent : ∀ c ∈ subRow (R p sub) 0 xs, a<c → a+3≤c
  reading : trendTypeAt? p (ruleBing sub) 0 xs a = some (.consolidation,a+3,true)
  confirmed : (R p sub).confirmed 0 xs [] a (a+3) = true
  book : ∃ (z : Center P) (b : Finished xs), Center.window? xs a (a+3) = some z ∧
    b.first=a ∧ b.stop=a+3 ∧ b.centers=blockCenters xs a (a+3) ∧ b.centers=[z] ∧ classifyTrend b=some .consolidation

theorem triple (zz : Zigzag P) (p : TrendTypeParams) (hp : p.units = .rep)
    (sub : BlockRule.{u}) {a : Nat} (hi : a ∈ subRow (R p sub) 0 zz.val.items)
    (seed : CanSeedCenter zz.val.items a = true)
    (next : ∃ t, a+3 ≤ t ∧ CanSeedCenter zz.val.items t = true) : ClosedTriple p sub zz.val.items a := by
  have h := readAndAdvance zz p hp sub hi seed next
  exact ⟨hi,h.1,h.2.1,h.2.2.1,h.2.2.2,bookAt zz seed⟩

theorem threeClosed (zz : Zigzag P) (p : TrendTypeParams) (hp : p.units = .rep)
    (sub : BlockRule.{u}) {i : Nat} (hi : i ∈ subRow (R p sub) 0 zz.val.items)
    (hg : NineGeneric zz.val.items i) :
    ClosedTriple p sub zz.val.items i ∧ ClosedTriple p sub zz.val.items (i+3) ∧
    ClosedTriple p sub zz.val.items (i+6) := by
  have h1 := triple zz p hp sub hi (seeds zz hg) ⟨_,le_rfl,hg.seed3⟩
  have h2 := triple zz p hp sub h1.stopCut hg.seed3 ⟨_,le_rfl,hg.seed6⟩
  exact ⟨h1,h2,triple zz p hp sub h2.stopCut hg.seed6 hg.after⟩
end Yi

namespace Scratch.W5M9
theorem bridge2_yi_three_consolidations (p : TrendTypeParams) (sub0 : BlockRule.{u})
    (hp : p.units = .rep) (zz : Zigzag P) (i : Nat)
    (hi : i ∈ subRow (trendTypeRuleWith p (ruleBing sub0)) 0 zz.toAltSeq.items)
    (hg : NineGeneric zz.toAltSeq.items i) (dir : CoarseDirPolicy) :
    let xs := zz.toAltSeq.items
    let row := subRow (trendTypeRuleWith p (ruleBing sub0)) 0 xs
    (i + 3 ∈ row ∧ i + 6 ∈ row ∧ i + 9 ∈ row) ∧
    (trendKindAt? p (ruleBing sub0) 0 xs i = some .consolidation ∧
     trendKindAt? p (ruleBing sub0) 0 xs (i + 3) = some .consolidation ∧
     trendKindAt? p (ruleBing sub0) 0 xs (i + 6) = some .consolidation) ∧
    ∃ s1 s2 s3 : Seg P,
      BlockRule.coarsen xs i (i + 3) dir = some s1 ∧
      BlockRule.coarsen xs (i + 3) (i + 6) dir = some s2 ∧
      BlockRule.coarsen xs (i + 6) (i + 9) dir = some s3 ∧
      CanSeedCenter [s1, s2, s3] 0 = true := by
  obtain ⟨a,b,c⟩ := Yi.threeClosed zz p hp sub0 hi hg
  obtain ⟨s1,s2,s3,h1,h2,h3,seed,_⟩ := Yi.coarsened hg dir
  let kind := fun x : Option (TrendKind × Nat × Bool) => x.map Prod.fst
  exact ⟨⟨a.stopCut,b.stopCut,c.stopCut⟩,
    ⟨congrArg kind a.reading,congrArg kind b.reading,congrArg kind c.reading⟩,
    s1,s2,s3,h1,h2,h3,seed⟩
end Scratch.W5M9
