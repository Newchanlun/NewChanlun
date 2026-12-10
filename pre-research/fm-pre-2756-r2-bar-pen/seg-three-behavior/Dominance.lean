import Erosion
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future
namespace R2.TernObs
universe u
variable {P:Type u} [LinearOrder P]
def Dom (a b:Fr P):Prop:=a.kind=b.kind ∧ (if a.kind=.bottom then b.extreme≤a.extreme else a.extreme≤b.extreme)
theorem drefl (a:Fr P):Dom a a:=by simp [Dom]
theorem dtrans {a b c:Fr P} (h:Dom a b) (j:Dom b c):Dom a c:=by
 obtain ⟨h,i⟩:=h;obtain ⟨j,k⟩:=j;refine ⟨h.trans j,?_⟩;rw [←h] at k;by_cases eq:a.kind=.bottom <;> simp only [eq,ite_true,ite_false] at *
 · exact k.trans i
 · exact i.trans k
theorem eqDom {x a:Fr P} (eq:penPivots.equalExtreme x a=true):Dom a x:=by
 simp only [penPivots.equalExtreme,Bool.and_eq_true,decide_eq_true_eq] at eq;simp [Dom,eq.1,eq.2]
theorem prefDom {tie:PenTiePolicy} {x a:Fr P} (eq:penPivots.preferPivot tie x a=true):Dom a x:=by
 simp only [penPivots.preferPivot,Bool.or_eq_true,Bool.and_eq_true] at eq
 rcases eq with h|h
 · simp only [penPivots.betterExtreme,Bool.and_eq_true,decide_eq_true_eq] at h
   rcases h with ⟨hk,hi⟩;refine ⟨hk.symm,?_⟩;cases k:a.kind <;> simp_all <;> exact hi.le
 · exact eqDom h.1
inductive Emb:List (Fr P)→List (Fr P)→Prop
 | nil (ys):Emb [] ys
 | keep {a b xs ys}:Dom a b→Emb xs ys→Emb (a::xs) (b::ys)
 | skip {b xs ys}:Emb xs ys→Emb xs (b::ys)
theorem erefl (l:List (Fr P)):Emb l l:=by induction l with | nil=>exact .nil _ | cons a t h=>exact .keep (drefl a) h
theorem etrans {x y z:List (Fr P)} (a:Emb x y) (b:Emb y z):Emb x z:=by
 induction b generalizing x with
 | nil ys=>cases a;exact .nil _
 | keep rel _ ih=>cases a with
   | nil=>exact .nil _
   | keep eq p=>exact .keep (dtrans eq rel) (ih p)
   | skip p=>exact .skip (ih p)
 | skip _ ih=>exact .skip (ih a)
theorem repairEmbed (tie:PenTiePolicy) (e:Fr P→Fr P→Bool) (all:List (Fr P)) (xs:List (Fr P))
 (prior:Option (Fr P)) (ys:List (Fr P)) (rep:penPivots.penRepair tie e all prior xs=some ys):Emb xs ys:=by
 induction xs generalizing prior ys with
 | nil=>exact .nil _
 | cons a rest ih=>
   unfold penPivots.penRepair at rep;dsimp only at rep
   split at rep
   · rename_i x y hit
     cases Option.some.inj rep
     split at hit
     · obtain ⟨z,_,hz⟩:=List.exists_of_findSome?_eq_some hit
       split at hz
       · rename_i ok;obtain ⟨u,_,eq⟩:=Option.map_eq_some_iff.mp hz;cases eq
         exact .skip (.keep (eqDom ((Bool.and_eq_true _ _).mp ok).1) (erefl _))
       · contradiction
     · contradiction
   · rename_i x y hap _
     have empty:rest=[]:=by cases rest <;> simp_all
     subst rest;cases Option.some.inj rep
     simp only [List.head?_nil,Option.isNone_none,↓reduceIte] at hap
     obtain ⟨z,_,hz⟩:=List.exists_of_findSome?_eq_some hap
     split at hz
     · rename_i ok;obtain ⟨u,_,eq⟩:=Option.map_eq_some_iff.mp hz;cases eq
       exact .keep (eqDom ((Bool.and_eq_true _ _).mp ok).1) (.nil _)
     · contradiction
   · split at rep
     · rename_i x hx;cases Option.some.inj rep
       have p:=List.find?_some hx;exact .keep (prefDom ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp p).1).1) (erefl _)
     · split at rep
       · cases Option.some.inj rep;exact .keep (drefl _) (.skip (.skip (erefl _)))
       · obtain ⟨zs,hr,rfl⟩:=Option.map_eq_some_iff.mp rep
         exact .keep (drefl _) (ih _ _ hr)
theorem satEmbed (tie:PenTiePolicy) (e:Fr P→Fr P→Bool) (all:List (Fr P)) (fuel:Nat) (xs:List (Fr P)):
 Emb xs (penPivots.saturatePivots tie e all fuel xs):=by
 induction fuel generalizing xs with
 | zero=>exact erefl _
 | succ n ih=>rw [penPivots.saturatePivots];split
              · exact erefl _
              · rename_i ys z;exact etrans (repairEmbed _ _ _ _ _ _ z) (ih _)
#print axioms satEmbed
end R2.TernObs
