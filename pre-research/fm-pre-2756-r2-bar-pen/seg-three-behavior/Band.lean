import Protected
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future Chan.Proofs.PenInvariantsBase
namespace R2.TernObs
def Low (x:V):Prop:=x=bottom ∨ x=(.top,1)
def High (x:V):Prop:=x=top ∨ x=(.bottom,1)
def Narrow (w:List V):Prop:=(∀v∈w,Low v) ∨ (∀v∈w,High v)
def Crossing (w:List V):Prop:=∃l a b t,w=l++a::b::t ∧ Twin a b
instance (a b:V):Decidable (Twin a b):=inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _)))
instance (a:V):Decidable (Low a):=inferInstanceAs (Decidable (_ ∨ _))
instance (a:V):Decidable (High a):=inferInstanceAs (Decidable (_ ∨ _))
theorem disjointBand (a:V) (l:Low a) (h:High a):False:=by rcases l with rfl|rfl <;> rcases h with eq|eq <;> contradiction
theorem place {a b:V} (ed:Geo a b): (Low a ∧ Low b) ∨ (High a ∧ High b) ∨ Twin a b:=by
 rcases a with ⟨ak,p⟩;rcases b with ⟨bk,q⟩;cases ak <;> cases bk <;> revert p q <;> decide +kernel
theorem divide (w:List V) (c:w.IsChain Geo):w.length≤1 ∨ Narrow w ∨ Crossing w:=by
 match w with
 | []|[_]=>simp
 | a::b::t=>
   right
   obtain ⟨ab,tail⟩:=List.isChain_cons_cons.mp c
   rcases place ab with lo|hi|tw
   · rcases divide (b::t) tail with small|band|p
     · cases t with
       | nil=>exact Or.inl (Or.inl (by simpa using lo))
       | cons d ds=>simp at small
     · rcases band with l|h
       · exact .inl (.inl (by simpa using And.intro lo.1 l))
       · exact (disjointBand b lo.2 (h _ (by simp))).elim
     · obtain ⟨l,u,v,r,eq,tw⟩:=p;exact .inr ⟨a::l,u,v,r,by simp [eq],tw⟩
   · rcases divide (b::t) tail with small|band|p
     · cases t with
       | nil=>exact Or.inl (Or.inr (by simpa using hi))
       | cons d ds=>simp at small
     · rcases band with l|h
       · exact (disjointBand b (l _ (by simp)) hi.2).elim
       · exact .inl (.inr (by simpa using And.intro hi.1 h))
     · obtain ⟨l,u,v,r,eq,tw⟩:=p;exact .inr ⟨a::l,u,v,r,by simp [eq],tw⟩
   · exact .inr ⟨[],a,b,t,rfl,tw⟩
termination_by w.length
def inside (s:st F):=((spine s).reverse).drop 2
theorem crossLock (s:st F) (h:Crossing (inside s)):Locked s:=by
 obtain ⟨l,a,b,t,eq,pair⟩:=h
 let f:=fun c:C F=>mark c.first.1
 have raw:inside s=(s.reverse.map f).drop 2:=by simp [inside,spine,f,List.map_reverse]
 rw [raw] at eq
 let keep:=(s.reverse.map f).take 2
 have whole:s.reverse.map f=(keep++l)++a::b::t:=by
   rw [List.append_assoc,←eq,List.take_append_drop]
 obtain ⟨old,bs,el,ep,er⟩:=List.map_eq_append_iff.mp whole
 obtain ⟨x,cs,ec,xx,ex⟩:=List.map_eq_cons_iff.mp er
 obtain ⟨y,new,ed,yy,_⟩:=List.map_eq_cons_iff.mp ex
 have fit:2≤old.length:=by
   have g:=congrArg List.length ep;have i:=congrArg List.length eq
   simp [keep] at g;simp at i;omega
 have se:s=new.reverse++y::x::old.reverse:=by
   have zz:=congrArg List.reverse el;rw [ec,ed] at zz;simp [List.append_assoc] at zz;simpa [List.append_assoc] using zz
 refine ⟨y.first,x,old.reverse,⟨new.reverse,y.laterRev,by rw [se]⟩,?_,by simpa using fit⟩
 change Twin (f y) (f x);rw [yy,xx];rcases pair with ⟨a,b⟩|⟨a,b⟩
 · exact .inr ⟨b,a⟩
 · exact .inl ⟨b,a⟩
theorem anchorChain (r:PenRule) (bars:List (K F)):(R2.Wipe.anchor (stack r bars)).IsChain (ValidPenPair r bars):=by
 let e:=fun a b=>decide (ValidPenPair r bars a b)
 let all:=scanLocalFractals bars
 have z:StackInv all e (stack r bars):=(foldl_stepPivots_inv e all (fun _ h=>h) [] (by simp [StackInv])).1
 cases eq:stack r bars with
 | nil=>exact .nil
 | cons a t=>
   rw [eq] at z
   have ed:=(z a (by simp) a.first (by simp)).2.2
   exact ed.imp (fun {_ _} g=>of_decide_eq_true g)
theorem insideChain (r:PenRule) (bars:List (K F)):(inside (stack r bars)).IsChain Geo:=by
 unfold inside;rw [←anchorSpine _ (actual r bars)];apply List.IsChain.drop
 exact (List.isChain_map _).mpr ((anchorChain r bars).imp (fun {_ _} h=>geo h))
/-- 若一个后缀能令真段表为空，稳定旧栈除去最早两帧，只能留在同一相邻二档。 -/
theorem remaining (pol:InitIncludePolicy) (tie:PenTiePolicy) (h:List (Bar F))
 (canBlank:∃u,(segView 3 pol ⟨oldPenRule,tie⟩ .main (h++u)).isEmpty=true):
 (inside (base pol h)).length≤1 ∨ Narrow (inside (base pol h)):=by
 rcases divide _ (insideChain oldPenRule ((norm pol h).dropLast)) with short|narrow|cross
 · exact .inl short
 · exact .inr narrow
 · obtain ⟨u,e⟩:=canBlank
   have z:=allSuffixes pol tie h (crossLock _ cross) u
   rw [z] at e;contradiction
#print axioms remaining
end R2.TernObs
