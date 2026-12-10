import CallTree.Trading
import Mathlib.Probability.ProbabilityMassFunction.Constructions
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level ChanLab.Tower R2.CanonDeep R2.Vertices R2.SurfaceTowers
namespace R2.CallTree
noncomputable section
set_option maxRecDepth 10000
/-- 一份在 244 个叶上归一的概率分布；真实测度也可直接取此分布。 -/
def treeLaw : PMF Leaf := PMF.ofFintype (fun w=>ENNReal.ofReal (mass w)) (by
 rw [←ENNReal.ofReal_sum_of_nonneg (fun w _=>(massPos w).le),total];simp)
theorem treeLawAt (w:Leaf) : (treeLaw w).toReal=mass w:=ENNReal.toReal_ofReal (massPos _).le
theorem spineMass (t:Time):atomSum t none (fun _=>1)=stay^t.val:=by
 rw [liveAtom (w:=none) rfl,spineEval oneBack];simp
theorem childFractions (t:Pre):
 atomSum t.succ none (fun _=>1)/atomSum t.castSucc none (fun _=>1)=stay ∧
 ∀z:Side,mass (some (t,z))/atomSum t.castSucc none (fun _=>1)=residual t z := by
 have h:(0:ℝ)<stay^t.val:=pow_pos (by norm_num [stay]) _
 rw [spineMass,spineMass]
 constructor
 · change stay^(t.val+1)/stay^t.val=stay;rw [pow_succ];field_simp
 · intro z;change (stay^t.val*residual t z)/stay^t.val=residual t z;field_simp
def readStock : AltSeq ℝ := ⟨original (fun t=>stock t none),stockBase.alternating⟩
def readCall : AltSeq ℝ := ⟨original pricedAlong,by rw [recovered];exact optionBase.alternating⟩
theorem quotesFromSingleLaw :
 (∀t:Time,cond t none terminalStock=stockR t) ∧ (∀t:Time,cond t none terminalCall=actual t):=by
 exact ⟨fun t=>allStock t none,fun t=>allCall t none⟩
theorem replayCertificate : Finance.Margin surface state (fun t=>stock t none) 20 ∧
 Finance.Tie surface state (fun t=>stock t none) 20 ∧
 VAgree 20 (fun t=>stock t none) pricedAlong := by rw [sameStock,recovered];exact ⟨margin,ties,band20⟩
private theorem sameBase {A:Type} [LinearOrder A] {s t:AltSeq A} (h:s.items=t.items):s=t:=by
 cases s;cases t;congr
theorem treeReads :
 (canonicalCuts rule .firstSegment readStock).take 2 = [0::Case.fineCuts,[0,72]] ∧
 (canonicalCuts rule .firstSegment readCall).take 2 = [0::Case.fineCuts,[0,81]] ∧
 (confirmedCuts rule .firstSegment readStock).take 2 = [0::Case.fineCuts,[0,72]] ∧
 (confirmedCuts rule .firstSegment readCall).take 2 = [0::Case.fineCuts,[0,81]] := by
 have t:readCall=optionBase:=sameBase (congrArg original recovered)
 rw [t];exact realResults
#print axioms treeLawAt
#print axioms treeReads
#print axioms replayCertificate
end
end R2.CallTree
