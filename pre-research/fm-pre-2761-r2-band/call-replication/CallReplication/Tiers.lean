import CallReplication.Fair
import CallReplication.Approx
open R2.CallTree
namespace R2.CallReplication
noncomputable section
set_option maxRecDepth 10000
theorem sameContract (t:Time)(w:Leaf):price 900 t w=call t w:=allCall t w
/-- 每重已经持有的股数与自由现金分账后相加；相同节点去同一张支付表作比较。 -/
theorem tierMiss {n:ℕ} (q cash:Fin n→ℝ)(hq:∀i,0≤q i)(hn:∃i,0<q i)
 {W T:Time→Leaf→ℝ}(sw:CanTrade W)(st:CanTrade T)(t:Pre)
 (target:Funds T t none ⟨∑ i,cash i,∑ i,q i,[]⟩)
 (b:Book)(hb:Funds W t none b)(hs:b.shares=0)(hp:Pure b.calls):
 ∃z:Side,0<mass (some (t,z))/atomSum t.castSucc none (fun _=>1) ∧ W 81 (some (t,z))≠T 81 (some (t,z)):=by
 obtain ⟨i,hi⟩:=hn
 have hsum:0<∑i,q i:=Finset.sum_pos' (fun j _=>hq j) ⟨i,Finset.mem_univ _,hi⟩
 exact positiveMiss sw st t _ _ hsum target b hb hs hp
/-- 在不属于本树的终端股价 600 上，这组多空合约只支付 300。 -/
theorem outsideSupport : 2*intrinsic 450 600-intrinsic 900 600=300:=by norm_num [intrinsic]
#print axioms tierMiss
#print axioms sameContract
#print axioms outsideSupport
end
end R2.CallReplication
