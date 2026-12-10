import TernaryBelt
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future
namespace R2.TernObs
def bit (pol:InitIncludePolicy) (tie:PenTiePolicy) (x:List (Bar F)) := (segView 3 pol ⟨oldPenRule,tie⟩ .main x).isEmpty
def OpenWord (pol:InitIncludePolicy) (tie:PenTiePolicy) (x:List (Bar F)):Prop:=∃u,bit pol tie (x++u)=true
def Terrain (pol:InitIncludePolicy) (h:List (Bar F)):Prop:=
 (oldSuffix pol h).length≤1 ∨ ∃hi,(∀x∈oldSuffix pol h,belt hi (mark x)) ∧ (oldSuffix pol h).IsChain (OnTape hi (stableBars pol h))
theorem oneClass (pol:InitIncludePolicy) (tie:PenTiePolicy) (a b:List (Bar F)) (la:Locked (base pol a)) (lb:Locked (base pol b)):
 ¬Distinguishes (bit pol tie) a b:=by
 rintro ⟨t,h⟩;exact h ((allSuffixes pol tie a la t).trans (allSuffixes pol tie b lb t).symm)
theorem sameClosed {pol:InitIncludePolicy} {tie:PenTiePolicy} {a b:List (Bar F)} (ha:¬OpenWord pol tie a) (hb:¬OpenWord pol tie b):
 ¬Distinguishes (bit pol tie) a b:=by
 rintro ⟨u,h⟩;cases x:bit pol tie (a++u) <;> cases y:bit pol tie (b++u)
 · exact h (x.trans y.symm)
 · exact hb ⟨u,y⟩
 all_goals exact ha ⟨u,x⟩
/-- 原三档无限右商，等价于在尚可读空且具有单带约束的历史中构造整条无限族。
    这不是只给无限族的每对找一侧满足约束。 -/
theorem narrowedFamily (pol:InitIncludePolicy) (tie:PenTiePolicy):
 NerodeInfinite (bit pol tie) ↔ ∃hs:Nat→List (Bar F),
  (∀i,OpenWord pol tie (hs i) ∧ Terrain pol (hs i)) ∧ Pairwise fun i j=>Distinguishes (bit pol tie) (hs i) (hs j):=by
 constructor
 · rintro ⟨hs,pairs⟩
   by_cases co:∀i,OpenWord pol tie (hs i)
   · exact ⟨hs,(fun i=>⟨co i,exactRemaining _ _ _ (co i)⟩),pairs⟩
   · push Not at co;obtain ⟨bad,closed⟩:=co
     let g:=fun i:Nat=>bad+1+i
     have hs0:∀i,OpenWord pol tie (hs (g i)):=by
       intro i;by_contra h
       exact (sameClosed closed h) (pairs (by unfold g;omega : bad≠g i))
     exact ⟨hs∘g,(fun i=>⟨hs0 i,exactRemaining _ _ _ (hs0 i)⟩),fun i j neq=>pairs (show g i≠g j by unfold g;omega)⟩
 · rintro ⟨hs,_,sep⟩;exact ⟨hs,sep⟩
#print axioms narrowedFamily
end R2.TernObs
