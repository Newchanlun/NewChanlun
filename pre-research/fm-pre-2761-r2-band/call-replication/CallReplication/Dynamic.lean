import CallReplication.Static
open R2.CallTree
namespace R2.CallReplication
noncomputable section
set_option maxRecDepth 10000
structure Book where
 cash : ℝ
 shares : ℝ
 calls : List Leg
def quote : List Leg → Time → Leaf → ℝ
 | [],_,_=>0
 | g::gs,t,w=>qty g*price g.strike t w+quote gs t w
def marked (b:Book)(t:Time)(w:Leaf):ℝ:=b.cash+b.shares*stock t w+quote b.calls t w
def finalAt (b:Book)(s:ℝ):ℝ:=b.cash+b.shares*s+payout b.calls s
/-- 当前选定的同一账簿必须自融资，并持过所有与当前信息相容的一个时步。 -/
def Funds (W:Time→Leaf→ℝ)(t:Pre)(w:Leaf)(b:Book):Prop:=
 W t.castSucc w=marked b t.castSucc w ∧
 ∀ v,seen t.castSucc v=seen t.castSucc w → W t.succ v=marked b t.succ v
def CanTrade (W:Time→Leaf→ℝ):Prop:=∀ t w,∃ b,Funds W t w b
theorem frozenQuote (gs:List Leg){t:Time}{w:Leaf}{j:Pre}{z:Side}(h:seen t w=some (j,z)):
 quote gs t w=payout gs (underlying z):=by
 induction gs with
 | nil=>rfl
 | cons g gs ih=>
   change qty g*CallTree.cond t w (terminal g.strike)+_=_
   rw [condSide h,ih];rfl
theorem frozenBook (b:Book){t:Time}{w:Leaf}{j:Pre}{z:Side}(h:seen t w=some (j,z)):
 marked b t w=finalAt b (underlying z):=by
 unfold marked finalAt;rw [frozenQuote _ h];simp [stock,value,h]
theorem constantAfter {W:Time→Leaf→ℝ}(sf:CanTrade W)(t:Time)(j:Pre)(z:Side)(ht:j.val<t.val):
 W t (some (j,z))=W 81 (some (j,z)):=by
 have go:∀ t:Time,j.val<t.val → W t (some (j,z))=W 81 (some (j,z)):=by
  apply Fin.reverseInduction
  · intro _;rfl
  · intro i ih h
    change j.val < i.val at h
    let w:Leaf:=some (j,z)
    obtain ⟨b,h0,hn⟩:=sf i w
    have h1:=hn w rfl
    have e0:seen i.castSucc w=some (j,z):=ite_eq_left h
    have e1:seen i.succ w=some (j,z):=ite_eq_left (show j.val < i.val+1 by omega)
    rw [frozenBook b e0] at h0;rw [frozenBook b e1] at h1
    exact h0.trans (h1.symm.trans (ih (by change j.val < i.val+1;omega)))
 exact go t ht
theorem immediateExit {W:Time→Leaf→ℝ}(sf:CanTrade W)(t:Pre){b:Book}(hb:Funds W t none b)(z:Side):
 W 81 (some (t,z))=finalAt b (underlying z):=by
 have h:=hb.2 (some (t,z)) (by simp [seen])
 rw [←constantAfter sf t.succ t z (by simp),h,frozenBook b (show seen t.succ (some (t,z))=some (t,z) by simp [seen])]
/-- 目标也可在下一拍以后调仓。仅当前合计股数、现金与交易前的信息固定。 -/
theorem noDynamicReplica {W T:Time→Leaf→ℝ} (sw:CanTrade W)(st:CanTrade T)(t:Pre)
 (B Q:ℝ)(hq:0<Q)(target:Funds T t none ⟨B,Q,[]⟩)
 (b:Book)(hb:Funds W t none b)(stockless:b.shares=0)(h:Pure b.calls):
 ∃ z:Side,W 81 (some (t,z))≠T 81 (some (t,z)):=by
 by_contra! hn
 apply noLongThree b.calls h b.cash B Q hq
 intro z;have e:=hn z
 rw [immediateExit sw t hb,immediateExit st t target] at e
 simpa [finalAt,stockless,payout] using e
/-- 任意等期限后的一个动态反例分支都以严格正的条件概率发生。 -/
theorem positiveMiss {W T:Time→Leaf→ℝ} (sw:CanTrade W)(st:CanTrade T)(t:Pre)
 (B Q:ℝ)(hq:0<Q)(target:Funds T t none ⟨B,Q,[]⟩)
 (b:Book)(hb:Funds W t none b)(stockless:b.shares=0)(h:Pure b.calls):
 ∃z:Side, 0<mass (some (t,z))/atomSum t.castSucc none (fun _=>1) ∧
   W 81 (some (t,z))≠T 81 (some (t,z)):=by
 obtain ⟨z,hz⟩:=noDynamicReplica sw st t B Q hq target b hb stockless h
 exact ⟨z,div_pos (massPos _) (atomPositive _ _),hz⟩
#print axioms positiveMiss
end
end R2.CallReplication
