import Band
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future Chan.Proofs.KlineBasics
namespace R2.TernObs
def belt (hi:Bool) (a:V):Prop:=if hi then High a else Low a
def leftP (hi:Bool):F:=if hi then 1 else 0
def rightP (hi:Bool):F:=if hi then 2 else 1
def InBand (hi:Bool) (bar:Bar F):Prop:=leftP hi≤bar.lo ∧ bar.hi≤rightP hi
def Pulse (hi:Bool) (a b:Bar F):Prop:=
 a.lo=a.hi ∧ b.lo=b.hi ∧ ((a.lo=leftP hi ∧ b.lo=rightP hi) ∨ (a.lo=rightP hi ∧ b.lo=leftP hi))
theorem pulse (hi:Bool) (a b:Bar F) (sa:InBand hi a) (sb:InBand hi b)
 (c:a.strictUp b ∨ a.strictDown b):Pulse hi a b:=by
 rcases a with ⟨al,ah,ao⟩;rcases b with ⟨bl,bh,bo⟩
 cases hi <;> simp only [InBand,leftP,rightP,ite_true,ite_false,Bool.false_eq_true,Bar.strictUp,Bar.strictDown,Pulse] at *
 all_goals rcases c with ⟨l,h⟩|⟨l,h⟩
 all_goals simp only [Fin.le_def,Fin.lt_def,Fin.ext_iff] at *
 all_goals change _ at *;omega
def OnTape (hi:Bool) (bars:List (K F)) (a b:Fr F):Prop:=
 ∀ (i : Nat), a.center ≤ i → i < b.center → ∀ x y, bars[i]? = some x → bars[i+1]? = some y → Pulse hi x.range y.range
theorem singleSpan (r:PenRule) (bars:List (K F)) (hi:Bool) (a b:Fr F)
 (strict:bars.IsChain (fun x y=>x.range.strictUp y.range ∨ x.range.strictDown y.range))
 (ed:ValidPenPair r bars a b) (al:belt hi (mark a)) (bl:belt hi (mark b)):OnTape hi bars a b:=by
 have range (x:V) (hx:belt hi x):leftP hi≤x.2 ∧ x.2≤rightP hi:=by
   cases hi <;> simp only [belt,ite_true,ite_false,Bool.false_eq_true,Low,High] at hx <;> rcases hx with rfl|rfl <;> decide
 have ba:=range _ al;have bb:=range _ bl
 have getBand (j:Nat) (l:a.center≤j) (h:j≤b.center) (x:K F) (get:bars[j]?=some x):InBand hi x.range:=by
   obtain ⟨size,eq⟩:=List.getElem?_eq_some_iff.mp get
   have i:j-a.center<((bars.drop a.center).take (b.center-a.center+1)).length:=by simp only [List.length_take,List.length_drop];omega
   have loc:((bars.drop a.center).take (b.center-a.center+1))[j-a.center]=x:=by
     rw [List.getElem_take,List.getElem_drop];simpa [Nat.add_sub_of_le l] using eq
   have bp:=List.all_eq_true.mp ed.2.2.2.2.2.2 x (loc ▸ List.getElem_mem i)
   simp only [Bool.and_eq_true,decide_eq_true_eq] at bp
   exact ⟨(le_min ba.1 bb.1).trans bp.1,bp.2.trans (max_le ba.2 bb.2)⟩
 intro j l h x y ex ey
 obtain ⟨nx,ex'⟩:=List.getElem?_eq_some_iff.mp ex;obtain ⟨ny,ey'⟩:=List.getElem?_eq_some_iff.mp ey
 have ab:=List.isChain_iff_getElem.mp strict j ny;rw [ex',ey'] at ab
 exact pulse hi _ _ (getBand j l h.le _ ex) (getBand (j+1) (by omega) (by omega) _ ey) ab
def stableBars (pol:InitIncludePolicy) (h:List (Bar F)) := (norm pol h).dropLast
def oldSuffix (pol:InitIncludePolicy) (h:List (Bar F)):List (Fr F):=(R2.Wipe.anchor (base pol h)).drop 2
theorem exactRemaining (pol:InitIncludePolicy) (tie:PenTiePolicy) (h:List (Bar F))
 (canBlank:∃u,(segView 3 pol ⟨oldPenRule,tie⟩ .main (h++u)).isEmpty=true):
 (oldSuffix pol h).length≤1 ∨ ∃hi,(∀x∈oldSuffix pol h,belt hi (mark x)) ∧ (oldSuffix pol h).IsChain (OnTape hi (stableBars pol h)):=by
 have eq:(oldSuffix pol h).map mark=inside (base pol h):=by rw [oldSuffix,List.map_drop,base,anchorSpine _ (actual _ _)];rfl
 rcases remaining pol tie h canBlank with short|narrow
 · exact .inl (by rw [←eq,List.length_map] at short;exact short)
 right
 have b:∃hi,∀x∈oldSuffix pol h,belt hi (mark x):=by
   rw [←eq] at narrow
   rcases narrow with lo|hi
   · exact ⟨false,fun x hx=>lo _ (List.mem_map.mpr ⟨x,hx,rfl⟩)⟩
   · exact ⟨true,fun x hx=>hi _ (List.mem_map.mpr ⟨x,hx,rfl⟩)⟩
 obtain ⟨hi,all⟩:=b;refine ⟨hi,all,?_⟩
 have c: (oldSuffix pol h).IsChain (ValidPenPair oldPenRule (stableBars pol h)):=(anchorChain oldPenRule (stableBars pol h)).drop 2
 have st:= (klineNormalize_adjacent_strict pol h).dropLast
 rw [List.isChain_iff_getElem] at c ⊢;intro j size
 exact singleSpan oldPenRule _ hi _ _ st (c j size) (all _ (List.getElem_mem _)) (all _ (List.getElem_mem _))
#print axioms exactRemaining
end R2.TernObs
