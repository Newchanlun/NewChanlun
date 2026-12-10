import Barrier
import Mathlib.Data.Finset.Card
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec Chan.Proofs.PenInvariantsBase
namespace R2.Future
universe u
variable {P:Type u} [LinearOrder P]
theorem interior (r:PenRule) (bs:List (K P)) (o y z:Fr P) (ed:ValidPenPair r bs o y)
 (mem:z∈scanLocalFractals bs) (lo:o.center≤z.center) (hi:z.center≤y.center):
 Between o.extreme y.extreme z.extreme:=by
 have get:=List.getElem?_eq_some_iff.mp (scanLocalFractals_bars_getElem? bs mem).2.1
 have inside:=get.1
 have bound:z.center-o.center<(bs.drop o.center).length:=by simp only [List.length_drop] at *;omega
 have inner:z.middle∈(bs.drop o.center).take (y.center-o.center+1):=by
   have i:z.center-o.center<((bs.drop o.center).take (y.center-o.center+1)).length:=by simp only [List.length_take,List.length_drop] at *;omega
   have e:((bs.drop o.center).take (y.center-o.center+1))[z.center-o.center]=z.middle:=by
     rw [List.getElem_take,List.getElem_drop];simpa [Nat.add_sub_of_le lo] using get.2
   exact e ▸ List.getElem_mem i
 have g:=List.all_eq_true.mp ed.2.2.2.2.2.2 z.middle inner
 simp only [Bool.and_eq_true,decide_eq_true_eq] at g
 unfold Between;cases k:z.kind
 · simpa only [LocalFractal.extreme,k] using And.intro (g.1.trans z.middle.range.ordered) g.2
 · simpa only [LocalFractal.extreme,k] using And.intro g.1 (z.middle.range.ordered.trans g.2)
theorem deadForever (r:PenRule) (bs:List (K P)) (a x b:Fr P) (newWins:penPivots.betterExtreme x a=true)
 (mem:x∈scanLocalFractals bs) (le:a.center≤x.center) (le':x.center≤b.center):¬ValidPenPair r bs a b:=by
 intro ed
 have no:=(noBetterInside r bs a b a x ed ⟨rfl,rfl⟩ (interior r bs a b x ed mem le le')).2
 rw [no] at newWins;contradiction
/-- 一次真实可连的跨界桥失去其旧帧：seen 是固定切点后至成桥的所有候选；more 是下一段同一 fold 的输入。 -/
def Loss (r:PenRule) (bs:List (K P)) (cut:Nat) (seen more:List (Fr P)) (s:st P):Prop:=
 ∃o y back b old,
  y∈seen ∧ o.center≤cut ∧ (∀z∈seen,z∈scanLocalFractals bs ∧ cut≤z.center ∧ z.center≤y.center) ∧
  ValidPenPair r bs o y ∧ Shared o b.first.1 ∧ Anchored (y,back) b old s ∧
  ¬Anchored (y,back) b old (more.foldl (penPivots.stepPivots (fun a v=>decide (ValidPenPair r bs a v))) s)
def prices (xs:List (Fr P)):Finset P:=(xs.map LocalFractal.extreme).toFinset
theorem fresh (r:PenRule) (bs:List (K P)) (cut:Nat) (seen more:List (Fr P)) (s:st P)
 (lost:Loss r bs cut seen more s):∃x∈more,x.extreme∉prices seen:=by
 obtain ⟨o,y,back,b,old,_,lo,inside,ed,sh,anch,fail⟩:=lost
 by_contra! no
 apply fail
 apply corridor _ _ _ o y back b old _ ed sh anch
 intro z hz
 have m:=no z hz
 simp only [prices,List.mem_toFinset,List.mem_map] at m
 obtain ⟨w,hw,eq⟩:=m;rw [←eq]
 obtain ⟨mem,ge,le⟩:=inside w hw
 exact interior r bs o y _ ed mem (lo.trans ge) le
def walk (r:PenRule) (bs:List (K P)) (s:st P) (xs:List (Fr P)):=xs.foldl (penPivots.stepPivots (fun a b=>decide (ValidPenPair r bs a b))) s
/-- 同一真实折栈连续执行。idle 可任长；在每次损桥后接着前一个状态，而非重新建栈。 -/
def Episodes (r:PenRule) (bs:List (K P)) (cut:Nat):
 List (Fr P)→st P→List (List (Fr P)×List (Fr P))→Prop
 | _,_,[]=>True
 | seen,s,(idle,more)::rest=>
   Loss r bs cut (seen++idle) more (walk r bs s idle) ∧
   Episodes r bs cut (seen++idle++more) (walk r bs (walk r bs s idle) more) rest
theorem grows (r:PenRule) (bs:List (K P)) (cut:Nat) (seen idle more:List (Fr P)) (s:st P)
 (z:Loss r bs cut (seen++idle) more s):(prices seen).card<(prices (seen++idle++more)).card:=by
 obtain ⟨p,hm,new⟩:=fresh r bs cut _ more s z
 apply Finset.card_lt_card
 refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
 · simp [prices]
 · intro eq;apply new
   have add:p.extreme∈prices (seen++idle++more):=by simp [prices];exact Or.inr (Or.inr ⟨p,hm,rfl⟩)
   rw [←eq] at add;simpa [prices] using (Finset.mem_union_left (prices idle) add)
theorem finiteLosses (n:Nat) (r:PenRule) (bs:List (K (Fin n))) (cut:Nat) (seen:List (Fr (Fin n))) (s:st (Fin n))
 (episodes:List (List (Fr (Fin n))×List (Fr (Fin n)))) (valid: Episodes r bs cut seen s episodes):
 episodes.length+(prices seen).card≤n:=by
 induction episodes generalizing seen s with
 | nil=>simpa using Finset.card_le_univ (prices seen)
 | cons append t ih=>
   rcases append with ⟨idle,more⟩
   rcases valid with ⟨lose,later⟩
   have lt:=grows r bs cut seen idle more _ lose
   have limit:=ih _ _ later;simp only [List.length_cons];omega
#print axioms deadForever
#print axioms finiteLosses
end R2.Future
