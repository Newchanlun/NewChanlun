import NineExistence
import NineACut
import NineRepair
namespace Nine.Test
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center Chan.Defs.Path Chan.Defs.Order
open Chan.Proofs.CanonicalTower
open Scratch.WF1M9Rev ChanLab.Tower

-- 只有末组三段不成核；换最后一个价格可恢复。
def bad : Zigzag Nat := ⟨⟨prices [50,52,49,54,51,58,52,54,50,51], by decide +kernel⟩,by decide +kernel⟩
def good : Zigzag Nat := ⟨⟨prices [50,52,49,54,51,58,52,54,50,53], by decide +kernel⟩,by decide +kernel⟩
def pulse (n : Nat) : List Nat := (List.range (n+1)).map (fun i => if i%2=0 then 1 else 3)
def sample (n : Nat) : List (Seg Nat) := prices (pulse n)
def twenty : AltSeq Nat := ⟨sample 20, by decide +kernel⟩
def twentyOne : AltSeq Nat := ⟨sample 21, by decide +kernel⟩

set_option maxRecDepth 200000
set_option maxHeartbeats 15000000

theorem repaired_shared_rows :
    canonicalCuts (B .relay) .firstSegment good.val = [[0,3,6,9],[0,9]] ∧
    confirmedCuts (B .relay) .firstSegment good.val = [[0,3,6]] :=
  let h := Nine.originalTower good .relay .firstSegment (by decide +kernel) (by decide +kernel) (by decide +kernel)
  ⟨h.2.2.1,h.2.2.2.1⟩

theorem dropped_last_seed :
    nineAt bad.val.items 0 = true ∧ CanSeedCenter bad.val.items 3 = true ∧
    CanSeedCenter bad.val.items 6 = false ∧
    canonicalCuts (B .relay) .firstSegment bad.val = [[0,3,6]] ∧
    confirmedCuts (B .relay) .firstSegment bad.val = [[0,3]] := by decide +kernel

theorem sharp :
    confirmedCuts (B .relay) .firstSegment twentyOne = [[0,3,6,9,12,15,18],[0,9]] := by decide +kernel

theorem beforeSharp :
    canonicalCuts (B .relay) .firstSegment twenty = [[0,3,6,9,12,15,18],[0,9,18]] ∧
    confirmedCuts (B .relay) .firstSegment twenty = [[0,3,6,9,12,15]] := by decide +kernel


def lead : Zigzag Nat := ⟨⟨prices [5,15,0,4,2,4,2,4,2,4,2], by decide +kernel⟩,by decide +kernel⟩
theorem leadDiscriminates :
    firstSeedFrom lead.val.items 0 = some 1 ∧ nineAt lead.val.items 1 = true ∧
    canonicalCuts C .firstSegment lead.val = [[0,10]] ∧
    walkRow bingRule 0 lead.val.items [] 0 = [] ∧
    walkRow (Scratch.W5M9.ruleBing nullRule) 0 lead.val.items [] 0 = [4,7,10] := by decide +kernel

/-- 恰十二段：终结第三格需要的后继三段已到，同级三块已确认，但高层仍未发布。 -/
def twelve : AltSeq Nat := ⟨sample 12, by decide +kernel⟩
theorem twelveRows :
    canonicalCuts (B .relay) .firstSegment twelve = [[0,3,6,9,12],[0,9]] ∧
    confirmedCuts (B .relay) .firstSegment twelve = [[0,3,6,9]] ∧
    confirmedCuts (trendTypeRuleWith ⟨.witnessed,.ownRow⟩ bingRule) .firstSegment twelve = [[0,3,6,9]] := by
  decide +kernel

/-- 21 段见证对 B 原稿的两轴四档均有效；并非任意 21 段都能发块。 -/
theorem allSharp (p : TrendTypeParams) :
    confirmedCuts (trendTypeRuleWith p bingRule1) .firstSegment twentyOne =
      [[0,3,6,9,12,15,18],[0,9]] := by
  obtain ⟨m,ps⟩:=p;cases m <;> cases ps <;> decide +kernel

-- 从实际粗化字段产生上层盘整对象，不靠切点间隔推测。
theorem threeLegs (zz : Zigzag Nat) (dir : CoarseDirPolicy) (h : cleanNineAt zz.val.items 0=true) :
    ∃ a b c : Seg Nat,
      BlockRule.coarsen zz.val.items 0 3 dir = some a ∧
      BlockRule.coarsen zz.val.items 3 6 dir = some b ∧
      BlockRule.coarsen zz.val.items 6 9 dir = some c ∧
      ∃ v : Finished [a,b,c], v.first=0 ∧ v.stop=3 ∧ classifyTrend v=some .consolidation := by
  obtain ⟨a,b,c,h1,h2,h3,_,w⟩ := Chan.Proofs.CleanSplit.cleanNine_coarsen_upper_seeds zz.val.items
    (i:=0) (s:=0) (by decide) h dir
  obtain ⟨z,hz⟩:=Option.isSome_iff_exists.mp w
  obtain ⟨v,ha,hb,_,hc⟩:=Nine.finishedThree (s:=0) hz
  exact ⟨a,b,c,h1,h2,h3,v,ha,hb,hc⟩

/-- 三格拎出的各自原枢，同时是原稿块内贪心账和正式完成块的整本账。 -/
theorem exactBooks {P : Type*} [LinearOrder P] (zz : Zigzag P)
    (w : (Center.window? zz.val.items 0 9).isSome=true) (w6 : CanSeedCenter zz.val.items 6=true) :
    ∀ i ∈ [0,3,6], ∃ (z : Center P) (b : Finished zz.val.items),
      Center.window? zz.val.items i (i+3) = some z ∧ b.first=i ∧ b.stop=i+3 ∧
      b.centers = blockCenters zz.val.items i (i+3) ∧ b.centers=[z] ∧
      classifyTrend b = some .consolidation := by
  obtain ⟨a,ha⟩:=Option.isSome_iff_exists.mp w
  have h0:=Nine.seedOfLong ha
  have h3:=Chan.Proofs.CleanSplit.zigzag_window9_imp_mid_seed zz w
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  have h : CanSeedCenter zz.val.items i = true := by rcases hi with rfl|rfl|rfl <;> assumption
  obtain ⟨z,hz⟩:=Option.isSome_iff_exists.mp ((Chan.Proofs.CenterBasics.canSeedCenter_iff_window3 _ _).1 h)
  obtain ⟨b,hf,hs,hl,hk⟩:=Nine.finishedThree hz
  exact ⟨z,b,hz,hf,hs,hl.trans (Nine.centersThree hz).symm,hl,hk⟩

#print axioms exactBooks
#print axioms Scratch.WF1M9Rev.bridge2_033_16_base
#print axioms Scratch.WF1M9Rev.bridge2_033_16_tower
#print axioms Scratch.W5M9.bridge2_jia_same_cut
#print axioms leadDiscriminates
#print axioms allSharp
#print axioms twelveRows
#print axioms Nine.originalTower
#print axioms Nine.towerWitness
#print axioms Nine.aCut
#print axioms Nine.secondNeeds21
#print axioms dropped_last_seed
#print axioms sharp
#print axioms beforeSharp
#print axioms threeLegs
end Nine.Test
