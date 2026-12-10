import Towers
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Level Chan.Defs.Order Chan.Defs.Limits Chan.Defs.Path
open Chan.Proofs.InterfaceLaws Chan.Proofs.CanonicalTower ChanLab.Tower
open Scratch.WF1M9RevLive R2.CanonDeep R2.StreamDepth
namespace R2.UniversalStream
theorem canonicalAt (k N:Nat) (hn:0<N)
 (t:LocalCanonicalDecomp rule .firstSegment (base (clock k N))) :
 t.val.cuts[k]?=some (marks N (width k)) := by
 obtain ⟨r,hr,hp⟩:=(confirmedCuts_prefix_canonicalCuts (carryNine_interfaceLaws prm) carry_det _ k (confirmedAt k N hn))
 rw [←localCanonical_carry_default_cuts_eq t.val t.property.2] at hr
 have hEq:marks N (width k)=r := by
   apply hp.eq_of_length_le
   by_contra! hmore
   have hm:N<(marks N (width k)).length:=by simp [marks]
   have hn1:N+1<r.length:=by simp [marks] at hmore;omega
   have hlast:=getElem?_of_prefix hp hm
   rw [List.getElem?_eq_getElem hm,List.getElem?_eq_getElem (by omega : N<r.length),Option.some.injEq] at hlast
   have gt: r[N]<r[N+1] := (List.isChain_iff_getElem.mp (row_props _ hr).1) N hn1
   have bd:=towerBound _ hr _ (List.getElem_mem (l:=r) (n:=N+1) hn1)
   have e:(base (clock k N)).items=items (edge 0) (width k*N) 1:=units _
   rw [e,items,vl_len] at bd
   simp only [marks,vl_get] at hlast
   rw [←hlast,Nat.mul_comm N] at gt;omega
 rw [hEq,hr]

theorem readsAt (k N:Nat) (hn:0<N) :
 reader.val.confirmedOn k (prefixOf x (clock k N)) =
   vlist N (fun j=>(j*width k,j*width k+width k)) := by
 change pairs (((confirmedCuts rule .firstSegment (base (clock k N)))[k]?).getD [])=_
 rw [confirmedAt k N hn];exact consecutive _ _
theorem settledBlock (k j:Nat) :
 Settled rule .firstSegment closedTicks (prefixOf x (clock k (j+1))) (idAt k j) := by
 apply pairsSound (p:=(j*width k,j*width k+width k))
 have e:=readsAt k (j+1) (by omega)
 change _∈reader.val.confirmedOn k _
 rw [e]
 simpa using (List.getElem_mem (l:=vlist (j+1) (fun i=>(i*width k,i*width k+width k))) (n:=j) (by simp))
theorem temporalCount (n:Nat) : (base n).items.length = n-2 := by
 match n with
 | 0=>rfl
 | 1=>rfl
 | n+2=>rw [units n];simp [items]
theorem absentEarly (k j n:Nat) (hn:n<clock k (j+1))
 (t:LocalCanonicalDecomp rule .firstSegment (base n)) :
 ¬InCanonRow t.val.cuts (idAt k j) := by
 intro hp
 have bd:=pairBound t hp
 change j*width k+width k≤_ at bd
 rw [temporalCount] at bd
 have pos:0<width k:=by unfold width;positivity
 simp [clock,Nat.mul_add,Nat.mul_comm (width k) j] at hn
 omega
theorem realBPremise (k:Nat) : SettledPrefixUnbounded rule .firstSegment closedTicks x k := by
 intro N
 let M:=N+1
 refine ⟨clock k M,marks M (width k),fun t=>canonicalAt k M (by dsimp [M];omega) t,
   by simp [marks,M];omega,?_⟩
 intro i hi a b ha hb
 have h1:i<(marks M (width k)).length:=by simp [marks,M];omega
 have h2:i+1<(marks M (width k)).length:=by simp [marks,M];omega
 rw [List.getElem?_eq_getElem h1,Option.some.injEq] at ha
 rw [List.getElem?_eq_getElem h2,Option.some.injEq] at hb
 simp only [marks,vl_get,Nat.add_mul,Nat.one_mul] at ha hb
 subst a;subst b
 apply settled_mono (hs:=settledBlock k i)
 apply prefixMono
 unfold clock
 have : i+1≤M:=by dsimp [M];omega
 exact Nat.add_le_add_right (Nat.mul_le_mul_left _ this) 2
theorem firstPublication (k j n:Nat) :
 ((idAt k j).first,(idAt k j).stop) ∈ reader.val.confirmedOn k (prefixOf x n) ↔
   clock k (j+1)≤n := by
 constructor
 · intro hm
   by_contra! hn
   obtain ⟨t,_⟩:=localCanonical_carry_default_unique (dir:=.firstSegment) (base:=base n)
   exact absentEarly k j n hn t (pairsSound hm _ (List.prefix_refl _) t)
 · intro he
   apply (pairsHistory (prefixMono _ he) k).subset
   change _∈reader.val.confirmedOn k _
   rw [readsAt k (j+1) (by omega)]
   simpa [ids,idAt] using (List.getElem_mem (l:=ids k (j+1)) (n:=j) (by simp [ids]))

theorem tableEveryPrefix (k n:Nat) :
 reader.val.confirmedOn k (prefixOf x n) = ids k ((n-2)/width k) := by
 let N:=(n-2)/width k
 let L:=reader.val.confirmedOn k (prefixOf x n)
 have pos:0<width k:=by unfold width;positivity
 have before:n<clock k (N+1):=by
   have e:=Nat.lt_mul_div_succ (n-2) pos
   change n<width k*(N+1)+2
   dsimp [N];omega
 have upper:L <+: ids k (N+1) := by
   have p:=pairsHistory (prefixMono x (Nat.le_of_lt before)) k
   change L <+: reader.val.confirmedOn k _ at p
   rw [readsAt k (N+1) (Nat.zero_lt_succ _)] at p;exact p
 have lower:ids k N <+: L := by
   cases hn:N with
   | zero=>exact List.nil_prefix
   | succ z=>
     have hp:clock k (z+1)≤n := by
       have h:=Nat.div_mul_le_self (n-2) (width k)
       change N*width k≤n-2 at h
       rw [hn,Nat.mul_comm (z+1) (width k)] at h
       have hz:=Nat.mul_pos pos (Nat.zero_lt_succ z)
       change width k*(z+1)+2≤n
       change width k*(z+1)≤n-2 at h
       change 0<width k*(z+1) at hz
       omega
     have p:=pairsHistory (prefixMono x hp) k
     change reader.val.confirmedOn k _ <+: L at p
     rw [readsAt k (z+1) (by omega)] at p;exact p
 change L=ids k N
 symm;apply lower.eq_of_length_le
 by_contra! bad
 have idx:N<L.length:=by simpa [ids] using bad
 have hh:=getElem?_of_prefix upper idx
 rw [List.getElem?_eq_getElem idx,List.getElem?_eq_getElem (by simp [ids]),Option.some.injEq] at hh
 have hm:=List.getElem_mem (l:=L) idx
 rw [hh] at hm
 have notyet:= (firstPublication k N n).1 (by simpa [ids,idAt] using hm)
 omega
theorem amountEveryPrefix (k n:Nat) :
  (reader.val.confirmedOn k (prefixOf x n)).length=(n-2)/width k := by
 rw [tableEveryPrefix];simp [ids]

/-- 同一条无限价格历史同时满足所有深度；S 与 x 均置于 ∀k 之前。 -/
theorem universalStream :
 ∃ (S:CompletedBlockStream rule .firstSegment closedTicks) (p:InfPath ℚ), ∀ k,
    SettledPrefixUnbounded rule .firstSegment closedTicks p k ∧
    (∀ n,S.val.confirmedOn k (prefixOf p n)=ids k ((n-2)/width k)) ∧
    (∀ j n,((idAt k j).first,(idAt k j).stop)∈S.val.confirmedOn k (prefixOf p n) ↔ clock k (j+1)≤n) ∧
    (∀ N,∃ n,N≤(S.val.confirmedOn k (prefixOf p n)).length) := by
 refine ⟨reader,x,fun k=>⟨realBPremise k,tableEveryPrefix k,firstPublication k,?_⟩⟩
 intro N
 refine ⟨clock k (N+1),?_⟩
 rw [readsAt k (N+1) (Nat.zero_lt_succ _),vl_len];omega
#print axioms realBPremise
#print axioms tableEveryPrefix
#print axioms universalStream
end R2.UniversalStream
