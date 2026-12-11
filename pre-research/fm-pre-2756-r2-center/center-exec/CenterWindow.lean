import CenterRead
namespace Chan.Exec
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Order
universe u
variable {P:Type u} [LinearOrder P]
abbrev tryOne (a:Option (CenterAcc P)) (s:Seg P):Option (CenterAcc P):=a.bind (·.extend? s)
theorem foldEmpty (ls:List (Seg P)):ls.foldl tryOne (none:Option (CenterAcc P))=none:=by induction ls <;> simp_all
theorem foldValid (a:CenterAcc P) (ls:List (Seg P)):
 ls.foldl tryOne (some a)=(if ∀s∈ls,overlaps a.core s.range then some (ls.foldl CenterAcc.absorb a) else none):=by
 induction ls generalizing a with
 | nil=>simp
 | cons b t ih=>
   simp only [List.foldl_cons,tryOne,Option.bind_some,CenterAcc.extend?]
   by_cases hb:overlaps a.core b.range
   · simp only [hb,ite_true,ih,(absorbFields a b).2.1,List.forall_mem_cons,true_and]
   · simp only [hb,ite_false,foldEmpty,List.forall_mem_cons,false_and]
theorem dropSlice {A:Type u} (xs:List A) (i j:Nat):
 (xs.extract i j).drop 3=xs.extract (i+3) j:=by
 simp only [List.extract,List.drop_take,List.drop_drop];congr 1
theorem fullWindow (xs:List (Seg P)) (i j:Nat):
 CenterAcc.ofWindow? xs i j=(Center.window? xs i j).map CenterAcc.ofCenter:=by
 by_cases over:xs.length<j
 · simp [CenterAcc.ofWindow?,Center.window?,over]
 by_cases short:j<i+3
 · have bad:window? xs i j=none:=by
     cases w:window? xs i j with
     | none=>rfl
     | some z=>have := Chan.Proofs.CanonicalTower.win_fields w;omega
   simp [CenterAcc.ofWindow?,bad,short]
 have sz:(xs.extract i j).length=j-i:=by simp [List.extract];omega
 obtain ⟨a,b,c,tail,cut⟩:∃a b c t,xs.extract i j=a::b::c::t:=by
   rcases w:xs.extract i j with _|⟨a,l⟩ <;> rw [w] at sz
   · simp at sz;omega
   rcases l with _|⟨b,l⟩
   · simp at sz;omega
   rcases l with _|⟨c,t⟩
   · simp at sz;omega
   exact ⟨_,_,_,_,rfl⟩
 have atIndex (n:Nat) (h:n<3):(xs.extract i j)[n]?=xs[i+n]?:=by
   simp [List.extract,List.getElem?_drop,show n<j-i by omega]
 have ha:=atIndex 0 (by decide);have hb:=atIndex 1 (by decide);have hc:=atIndex 2 (by decide)
 rw [cut] at ha hb hc;simp at ha hb hc
 have ht:xs.extract (i+3) j=tail:=by rw [←dropSlice,cut];rfl
 simp only [CenterAcc.ofWindow?,over,short,or_self,ite_false,ht,CenterAcc.seed?,←ha,←hb,←hc,
   Center.window?,cut]
 by_cases k:(seedBounds a b c).1≤(seedBounds a b c).2
 · simp only [k,↓reduceDIte]
   let initial:CenterAcc P:=⟨i,a.dir,⟨_,_,k⟩,⟨_,_,k⟩,0,le_refl _,le_refl _⟩
   let acc:CenterAcc P:=[a,b,c].foldl CenterAcc.absorb initial
   have core:acc.core=initial.core:=(accFields initial _).2.1
   change tail.foldl tryOne (some acc)=_
   rw [foldValid,core]
   split
   all_goals rfl
 · simp only [k,↓reduceDIte,Option.map_none];exact foldEmpty _
theorem ofWindow_eq_window (xs : List (Seg P)) (i j : Nat) :
    (CenterAcc.ofWindow? xs i j).map (fun acc => (acc.start, acc.stop, acc.zZone)) =
      (Center.window? xs i j).map (fun z => (z.start, z.stop, z.zZone)) := by
 rw [fullWindow];cases window? xs i j with
 | none=>rfl
 | some z=>have zz:(CenterAcc.ofCenter z).zZone=z.zZone:=execZZone_eq z
           simp only [Option.map_some,(ofFields z).1,(ofFields z).2.2,zz]
theorem ofWindow_relPos_eq (xs ys : List (Seg P)) (i j i' j' : Nat) (acc₁ acc₂ : CenterAcc P)
    (z w : Center P) (h1 : CenterAcc.ofWindow? xs i j = some acc₁) (h2 : CenterAcc.ofWindow? ys i' j' = some acc₂)
    (hz : Center.window? xs i j = some z) (hw : Center.window? ys i' j' = some w) :
    relPos acc₁.zZone acc₂.zZone = relPos z.zZone w.zZone := by
  have e1 := ofWindow_eq_window xs i j
  have e2 := ofWindow_eq_window ys i' j'
  rw [h1, hz] at e1
  rw [h2, hw] at e2
  simp only [Option.map, Option.some.injEq, Prod.mk.injEq] at e1 e2
  rw [e1.2.2, e2.2.2]

#print axioms ofWindow_eq_window
#print axioms ofWindow_relPos_eq
end Chan.Exec
