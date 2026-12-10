import PriceGate
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt Chan.Proofs.PenBridge
namespace R2.SegEmpty
universe u
variable {P:Type u} [LinearOrder P]
/-- 首三笔闭区间相交恰是首方向的不严格推进。 -/
theorem three (a b c:Pen P) (ab:linked (a:=a) (b:=b)) (bc:linked (a:=b) (b:=c))
 (ha:advances a.dir a.start.pivot.extreme a.stop.pivot.extreme=true)
 (hb:advances b.dir b.start.pivot.extreme b.stop.pivot.extreme=true)
 (hc:advances c.dir c.start.pivot.extreme c.stop.pivot.extreme=true):
 overlapsList a.range [b.range,c.range] ↔ ¬advances a.dir c.stop.pivot.extreme a.start.pivot.extreme=true:=by
 obtain ⟨dab,eab⟩:=ab;obtain ⟨dbc,ebc⟩:=bc
 cases da:a.dir <;> cases db:b.dir <;> cases dc:c.dir <;> simp_all only [ne_eq]
 all_goals simp only [advances,↓reduceIte,decide_eq_true_eq] at *
 all_goals simp only [overlapsList,Pen.range,List.foldl_cons,List.foldl_nil,eab,ebc]
 all_goals grind
theorem batchPrices (r:PenRule) (bars:List (MergedBar P)) (tie:PenTiePolicy)
 (a b c:Pen P) (t:List (Pen P)) (e:parsePens r bars tie=a::b::c::t):
 segmentTrace .main (parsePens r bars tie) 0≠[] ↔
 (¬ advances a.dir c.stop.pivot.extreme a.start.pivot.extreme=true) ∧ later a.dir a.start.pivot.extreme c t:=by
 have chain:=parsePens_isChain_dir_links r bars tie
 have allAdv:=parsePens_advances r bars tie
 rw [e] at chain allAdv
 rw [firstOnly _ (parsePens_isChain_links _ _ _) (parsePens_penGeometry _ _ _),e,gateIff a b c t chain]
 rw [three a b c (List.isChain_cons_cons.mp chain).1 (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp chain).2).1
        (allAdv a (by simp)) (allAdv b (by simp)) (allAdv c (by simp))]
#print axioms batchPrices
end R2.SegEmpty
