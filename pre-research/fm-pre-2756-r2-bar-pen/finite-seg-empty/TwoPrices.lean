import Geom
import Mathlib.Tactic.FinCases
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt Chan.Proofs.PenBridge Chan.Proofs.SegLand
namespace R2.SegEmpty
theorem weakStrong2 (a b c:Pen (Fin 2))
 (ab:linked (a:=a) (b:=b)) (bc:linked (a:=b) (b:=c))
 (ha:advances a.dir a.start.pivot.extreme a.stop.pivot.extreme=true)
 (hb:advances b.dir b.start.pivot.extreme b.stop.pivot.extreme=true)
 (hc:advances c.dir c.start.pivot.extreme c.stop.pivot.extreme=true):
 (¬ advances a.dir c.stop.pivot.extreme a.start.pivot.extreme=true) ∧ advances a.dir a.start.pivot.extreme c.stop.pivot.extreme=true:=by
 obtain ⟨dab,eab⟩:=ab;obtain ⟨dbc,ebc⟩:=bc
 rw [eab] at ha;rw [ebc] at hb
 cases da:a.dir <;> cases db:b.dir <;> cases dc:c.dir <;> simp_all [advances] <;> omega
theorem finTwoBatch (r:PenRule) (bs:List (MergedBar (Fin 2))) (tie:PenTiePolicy):
 let ps:=parsePens r bs tie
 segmentTrace .main ps 0≠[] ↔ 3≤ps.length:=by
 dsimp only
 constructor
 · intro h;obtain ⟨k,hk,_,_⟩:=(firstOnly _ (parsePens_isChain_links _ _ _) (parsePens_penGeometry _ _ _)).mp h
   have v:=sizeMem.mp hk;omega
 · intro h
   obtain ⟨a,b,c,t,e⟩:∃a b c t,parsePens r bs tie=a::b::c::t:=by
     cases ep:parsePens r bs tie with
     | nil=>simp_all
     | cons a l=>cases l with
       | nil=>simp_all
       | cons b l=>cases l with
         | nil=>simp_all
         | cons c t=>exact ⟨_,_,_,_,rfl⟩
   apply (batchPrices _ _ _ _ _ _ _ e).mpr
   have chain:=parsePens_isChain_dir_links r bs tie
   have adv:=parsePens_advances r bs tie
   rw [e] at chain adv
   have first:=List.isChain_cons_cons.mp chain
   have both:=weakStrong2 a b c first.1 (List.isChain_cons_cons.mp first.2).1 (adv _ (by simp)) (adv _ (by simp)) (adv _ (by simp))
   exact ⟨both.1,0,c,rfl,both.2⟩
#print axioms finTwoBatch
end R2.SegEmpty
