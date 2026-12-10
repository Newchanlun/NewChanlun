import BandRows
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order Chan.Defs.Path
open Chan.Proofs.SmallModelSegs Chan.Proofs.InterfaceLaws Chan.Proofs.CanonicalTower ChanLab.Tower R2.CanonDeep
namespace R2.BandCert
universe u v t
variable {A : Type u} {B : Type v} {C : Type t} [LinearOrder A] [LinearOrder B] [LinearOrder C]
theorem agreeSymm {xs : List (Seg A)} {ys : List (Seg B)} {Q:EIdx→EIdx→Prop}
 (h:AgreeOn Q xs ys) : AgreeOn Q ys xs := by
 refine ⟨h.1.symm,?_,?_⟩
 · intro i a b ha hb;obtain ⟨d,s⟩:=h.2.1 _ _ _ hb ha;exact ⟨d.symm,s.symm⟩
 · intro i j hij a b c d ha hb hc hd;exact (h.2.2 i j hij c d a b hc hd ha hb).symm
theorem agreeTrans {xs : List (Seg A)} {ys : List (Seg B)} {zs : List (Seg C)} {Q:EIdx→EIdx→Prop}
 (h:AgreeOn Q xs ys) (g:AgreeOn Q ys zs) : AgreeOn Q xs zs := by
 have middle {i:Nat} {a:Seg A} (ha:xs[i]?=some a):∃b,ys[i]?=some b:=by
   obtain ⟨_,_⟩:=List.getElem?_eq_some_iff.mp ha
   exact ⟨_,List.getElem?_eq_getElem (by rw [←h.1];assumption)⟩
 refine ⟨h.1.trans g.1,?_,?_⟩
 · intro i a c ha hc;obtain ⟨b,hb⟩:=middle ha;obtain ⟨d,s⟩:=h.2.1 _ _ _ ha hb
   obtain ⟨d',s'⟩:=g.2.1 _ _ _ hb hc;exact ⟨d.trans d',s.trans s'⟩
 · intro i j hij a b c d ha hb hc hd
   obtain ⟨e,he⟩:=middle ha;obtain ⟨f,hf⟩:=middle hb
   exact (h.2.2 i j hij a b e f ha hb he hf).trans (g.2.2 i j hij e f c d he hf hc hd)
theorem mapAgree (Q:EIdx→EIdx→Prop) (xs:List (Seg A)) (f:OrderEmb A B) :
 AgreeOn Q xs (xs.map (Seg.mapEmb f)) := by
 have mp (s:Seg A) (k:Fin 4): segPrice (s.mapEmb f) k=f.apply (segPrice s k):=by
   match k with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ =>rfl
 refine ⟨(List.length_map _).symm,?_,?_⟩
 · intro i a b ha hb;simp [List.getElem?_map,ha] at hb;subst b;exact ⟨rfl,rfl⟩
 · intro i j _ a b c d ha hb hc hd
   simp [List.getElem?_map,ha] at hc;simp [List.getElem?_map,hb] at hd;subst c d
   rw [mp,mp];exact (f.le_iff _ _).symm
theorem model (xs:List (Seg A)): ∃ n, ∃cs:List (Seg (Fin n)), SegImage cs xs := by
 obtain ⟨ys,ht⟩:=seg_model_exists xs
 obtain ⟨n,_,cs,hx,_⟩:=common_seg_model.mp ht
 exact ⟨n,cs,hx⟩
theorem pairMap (xs:List (Seg A)) (f:OrderEmb A B) (p:List Nat) (i j:Nat):
 (carryScore prm (xs.map (Seg.mapEmb f)) p i j,(carryNineRule prm).confirmed 0 (xs.map (Seg.mapEmb f)) p i j)=
 (carryScore prm xs p i j,(carryNineRule prm).confirmed 0 xs p i j):=by
 simp only [carryNineRule, carryScore_mapEmb,atCarryCap_mapEmb,carryClass_mapEmb]

theorem pairsAll (xs:Zigzag A) (ys:List (Seg B)) (h:AgreeOn (Band 19) xs.val.items ys)
 (p:List Nat) (i j:Nat):
 (carryScore prm xs.val.items p i j,(carryNineRule prm).confirmed 0 xs.val.items p i j)=
 (carryScore prm ys p i j,(carryNineRule prm).confirmed 0 ys p i j) := by
 obtain ⟨_,cs,f,hf⟩:=model xs.val.items
 obtain ⟨_,ds,g,hg⟩:=model ys
 have hc:=mapAgree (Band 19) cs f;rw [hf] at hc
 have hd:=mapAgree (Band 19) ds g;rw [hg] at hd
 obtain ⟨ac,zc⟩:=zigTransfer (agreeSymm hc) (by decide) xs.val.alternating xs.2
 let c:Zigzag _:=⟨⟨cs,ac⟩,zc⟩
 have hp:=rankConfirm c ds (agreeTrans (agreeTrans hc h) (agreeSymm hd)) p i j
 rw [←hf,←hg,pairMap,pairMap]
 exact hp

/-- 任意同宇宙线序价域；任意 k 都指本次输入行，不指粗化后各层。 -/
theorem band19 {A B : Type u} [LinearOrder A] [LinearOrder B] (xs:Zigzag A) (ys:List (Seg B))
 (h:AgreeOn (Band 19) xs.val.items ys):
 (∀ k p i,walkRow (carryNineRule prm) k xs.val.items p i=walkRow (carryNineRule prm) k ys p i) ∧
 ∀ k,confirmedRow (carryNineRule prm) k xs.val.items=confirmedRow (carryNineRule prm) k ys := by
 have rk (k p i j) : (carryNineRule prm).rank k ys p i j=(carryNineRule prm).rank k xs.val.items p i j :=
   (congrArg Prod.fst (pairsAll xs ys h p i j)).symm
 have cf (k p i j) : (carryNineRule prm).confirmed k ys p i j=(carryNineRule prm).confirmed k xs.val.items p i j :=
   (congrArg Prod.snd (pairsAll xs ys h p i j)).symm
 exact ⟨fun k p i=>(walkRowOfEq k _ _ h.1 (rk k) p i).symm,
   fun k=>(confirmedWalkOfEq k _ _ h.1 (rk k) (cf k) [] 0).symm⟩
#print axioms band19
end R2.BandCert
