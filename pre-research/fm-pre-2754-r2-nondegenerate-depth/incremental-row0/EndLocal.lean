import Stream
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.InterfaceLaws Chan.Proofs.CanonicalTower ChanLab.Tower R2.CanonDeep
namespace R2.RowZero
variable {P:Type} [LinearOrder P]
theorem seed_back {xs ys:List (Seg P)} {i s:Nat} (hp:xs<+:ys)
  (hy:firstSeedFrom ys i=some s) (hs:s+3≤xs.length) : firstSeedFrom xs i=some s := by
 have inf:=firstSeedFrom_info hy
 cases hx:firstSeedFrom xs i with
 | some u=>have e:=firstSeedFrom_prefix hp hx;rw [hy] at e;exact e.symm
 | none=>
   unfold firstSeedFrom at hx
   obtain ⟨z,hz⟩:=Option.isSome_iff_exists.mp inf.2.1
   rw [window?_prefix hp hs] at hz
   have mem:s∈(List.range (xs.length-i)).map (i+·):=List.mem_map.mpr ⟨s-i,List.mem_range.mpr (by have:=inf.1;omega),by have:=inf.1;omega⟩
   have hn:=(List.find?_eq_none.mp hx) s mem
   simp [hz] at hn
theorem class_seed {ys:List (Seg P)} {i j:Nat} {past:List Nat}
 (hc:carryClass prm ys past i j=some 1):
 ∃s,firstSeedFrom ys i=some s ∧ s+3≤j := by
 unfold carryClass at hc;rw [seedEq] at hc
 cases hs:firstSeedFrom ys i with
 | none=>simp [hs] at hc
 | some s=>
   refine ⟨s,rfl,?_⟩
   by_contra! h;simp [hs,h] at hc
theorem class_local {xs ys:List (Seg P)} {i j:Nat} {past:List Nat}
 (hp:xs<+:ys) (hj:j≤xs.length) :
 (carryClass prm ys past i j=some 1) ↔ (carryClass prm xs past i j=some 1) := by
 constructor
 · intro hy
   obtain ⟨s,hs,hl⟩:=class_seed hy
   exact (carryClass_eq_one_prefix (p:=prm) hp (seed_back hp hs (by omega)) hj).mp hy
 · intro hx
   obtain ⟨s,hs,_⟩:=class_seed hx
   exact (carryClass_eq_one_prefix (p:=prm) hp hs hj).mpr hx
theorem cap_local {xs ys:List (Seg P)} {i j:Nat} (hp:xs<+:ys) (hj:j≤xs.length) :
 atCarryCap prm ys i j = atCarryCap prm xs i j := by
 unfold atCarryCap;rw [seedEq,seedEq]
 cases hx:firstSeedFrom xs i with
 | some s=>rw [firstSeedFrom_prefix hp hx];simp [window?_prefix hp hj]
 | none=>
   cases hy:firstSeedFrom ys i with
   | none=>rfl
   | some s=>
     by_cases he:j=s+9
     · have hh:=seed_back hp hy (by omega);rw [hx] at hh;contradiction
     · simp [he]
def upgrades (xs:List (Seg P)) (past:List Nat) (i j:Nat) :=
 (List.range j).any fun t=>carryClass prm xs past i t == some 1
theorem formula (xs:List (Seg P)) (p:List Nat) (i j:Nat) :
 rule.confirmed 0 xs p i j=
 ((carryClass prm xs p i j==some 1 || atCarryCap prm xs i j) && !upgrades xs p i j) := by
 change (carryScore prm xs p i j == some 2 || (true && atCarryCap prm xs i j && !upgrades xs p i j))=_
 unfold carryScore
 generalize hu:upgrades xs p i j=u
 have h':(List.range j).any (fun t=>carryClass prm xs p i t ==some 1)=u:=hu
 rw [h']
 cases hc:carryClass prm xs p i j with
 | none=>simp
 | some n=>cases n with
           | zero=>simp
           | succ n=>cases n <;> cases u <;> simp
theorem confirm_local {xs ys:List (Seg P)} {i j:Nat} {p:List Nat} (hp:xs<+:ys) (hj:j≤xs.length):
 rule.confirmed 0 ys p i j=rule.confirmed 0 xs p i j := by
 rw [formula,formula,cap_local hp hj]
 have e (t) (ht:t≤xs.length) :
   (carryClass prm ys p i t==some 1)=(carryClass prm xs p i t==some 1) := by
   apply Bool.eq_iff_iff.mpr;simp only [beq_iff_eq];exact class_local hp ht
 rw [e j hj];congr 2
 unfold upgrades
 apply Bool.eq_iff_iff.mpr
 simp only [List.any_eq_true]
 constructor <;> rintro ⟨t,ht,he⟩ <;> refine ⟨t,ht,?_⟩
 · rw [←e t (by have:=List.mem_range.mp ht;omega)];exact he
 · rw [e t (by have:=List.mem_range.mp ht;omega)];exact he
theorem confirm_shift (pre xs:List (Seg P)) (p:List Nat) (i j:Nat) :
 rule.confirmed 0 (pre++xs) p (pre.length+i) (pre.length+j)=rule.confirmed 0 xs [] i j := by
 rw [formula,formula,classPre]
 have cap: atCarryCap prm (pre++xs) (pre.length+i) (pre.length+j)=atCarryCap prm xs i j := by
   unfold atCarryCap;rw [seedEq,seedEq,seedPre]
   cases firstSeedFrom xs i with
   | none=>rfl
   | some s=>simp [Nat.add_assoc,beqAdd,winPre]
 rw [cap]
 have ups : upgrades (pre++xs) p (pre.length+i) (pre.length+j)=upgrades xs p i j := by
   unfold upgrades;rw [List.range_add,List.any_append]
   have hf : (List.range pre.length).any (fun t=>carryClass prm (pre++xs) p (pre.length+i) t == some 1)=false := by
     simp [List.any_eq_false];intro t ht;rw [smallClass p ht];simp
   simp [hf,List.any_map,Function.comp_def,classPre]
 rw [ups];rfl
theorem bounds {xs:List (Seg P)} {p:List Nat} {i j:Nat} (hc:rule.confirmed 0 xs p i j=true):
 i<j ∧ j≤xs.length :=
 carryNine_contracts prm 0 xs p i j (carryNine_stable prm 0 xs xs p i j hc (List.prefix_refl _)).1
theorem wins {xs:List (Seg P)} {p:List Nat} {i j:Nat} (hc:rule.confirmed 0 xs p i j=true):
 winners rule 0 xs p i=[j] := by
 have st:=carryNine_stable prm 0 xs xs p i j hc (List.prefix_refl _)
 obtain ⟨sc,hsc⟩:=Option.isSome_iff_exists.mp st.1
 have hm:=ranked_mem rule (bounds hc).1 (bounds hc).2 hsc
 have hw:j∈winners rule 0 xs p i:=List.mem_map.mpr ⟨(j,sc),List.mem_filter.mpr ⟨hm,st.2.1⟩,rfl⟩
 have hl:(winners rule 0 xs p i).length=1:=by simpa [winners] using carry_det 0 xs p i (List.ne_nil_of_mem hm)
 obtain ⟨v,hv⟩:=List.length_eq_one_iff.mp hl
 rw [hv] at hw;simpa [List.mem_singleton.mp hw] using hv
theorem noWalk {xs:List (Seg P)} {p:List Nat} {i:Nat}
  (hn:∀ j,rule.confirmed 0 xs p i j=false):confirmedWalk rule 0 xs p i=[] := by
 rcases confirmedWalk_cases rule 0 xs p i with h|⟨j,_,hc,_⟩
 · exact h
 · rw [hn] at hc;contradiction
#print axioms confirm_local
#print axioms confirm_shift
end R2.RowZero
