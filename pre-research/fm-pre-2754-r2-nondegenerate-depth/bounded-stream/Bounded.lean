import Labels
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Level Chan.Defs.Path Chan.Defs.Limits Chan.Defs.Order
open ChanLab.Tower Chan.Proofs.InterfaceLaws Chan.Proofs.CanonicalTower R2.CanonDeep R2.StreamDepth
open Scratch.WF1M9RevLive
namespace R2.BoundedStream
theorem readers (k n:Nat) :
 reader.val.confirmedOn k (prefixOf p n)=reader.val.confirmedOn k (prefixOf UniversalStream.x n) := by
 change pairs (((confirmedCuts rule .firstSegment (mb n))[k]?).getD []) =
   pairs (((confirmedCuts rule .firstSegment (UniversalStream.base n))[k]?).getD [])
 rw [base_map,cuts]
theorem count (n:Nat) : (mb n).items.length=n-2 := by
 rw [base_map];simpa [AltSeq.mapEmb] using UniversalStream.temporalCount n
theorem unlockedTail (n:Nat) :
 (mb n).items=((tickBase (P:=ℚ)).build (timeTicks (prefixOf p n))).seq.items.dropLast ∧
   (mb n).items.length=n-2 := ⟨tick_actual _,count n⟩
theorem confirmedAt (k N:Nat) (hn:0<N) :
 (confirmedCuts rule .firstSegment (mb (clock k N)))[k]?=some (marks N (width k)) := by
 rw [base_map,cuts];exact UniversalStream.confirmedAt _ _ hn
theorem canonicalAt (k N:Nat) (hn:0<N)
 (t:LocalCanonicalDecomp rule .firstSegment (mb (clock k N))) :
 t.val.cuts[k]?=some (marks N (width k)) := by
 obtain ⟨r,hr,hp⟩:=(confirmedCuts_prefix_canonicalCuts (carryNine_interfaceLaws prm) carry_det _ k (confirmedAt k N hn))
 rw [←localCanonical_carry_default_cuts_eq t.val t.property.2] at hr
 have eq:marks N (width k)=r := by
   apply hp.eq_of_length_le
   by_contra! hmore
   have hm:N<(marks N (width k)).length:=by simp [marks]
   have hn1:N+1<r.length:=by simp [marks] at hmore;omega
   have hlast:=getElem?_of_prefix hp hm
   rw [List.getElem?_eq_getElem hm,List.getElem?_eq_getElem (by omega : N<r.length),Option.some.injEq] at hlast
   have gt: r[N]<r[N+1] := (List.isChain_iff_getElem.mp (row_props _ hr).1) N hn1
   have bd:=towerBound _ hr _ (List.getElem_mem (l:=r) (n:=N+1) hn1)
   rw [count] at bd
   simp only [marks,vl_get] at hlast
   rw [←hlast,Nat.mul_comm N] at gt
   simp [clock] at bd
   omega
 rw [eq,hr]
theorem settled (k:Nat) : SettledPrefixUnbounded rule .firstSegment closedTicks p k := by
 intro N
 let M:=N+1
 refine ⟨clock k M,marks M (width k),fun t=>canonicalAt k M (by dsimp [M];omega) t,
   by simp [marks,M];omega,?_⟩
 intro i hi a b ha hb
 apply pairsSound (p:=(a,b))
 change (a,b) ∈ reader.val.confirmedOn k (prefixOf p (clock k M))
 rw [readers,UniversalStream.readsAt k M (by dsimp [M];omega)]
 have h1:i<(marks M (width k)).length:=by simp [marks,M];omega
 have h2:i+1<(marks M (width k)).length:=by simp [marks,M];omega
 rw [List.getElem?_eq_getElem h1,Option.some.injEq] at ha
 rw [List.getElem?_eq_getElem h2,Option.some.injEq] at hb
 simp only [marks,vl_get,Nat.add_mul,Nat.one_mul] at ha hb
 subst a;subst b
 change _ ∈ List.ofFn (fun j : Fin M => (j.val*width k,j.val*width k+width k))
 exact List.mem_ofFn.mpr ⟨⟨i,by dsimp [M];omega⟩,rfl⟩
theorem labelsAt (k N:Nat) (hN:0<N) :
 ∃ s t:Stage ℚ, Through k (Stage.bottom (mb (clock k N))) s ∧
   CertifiedAt s t (marks N (width k)) (marks N 9) ∧
   ∀ j<N,∃ b:Finished s.items, b.first=9*j ∧ b.stop=9*j+9 ∧
     s.raw[b.first]?=some (idAt k j).first ∧ s.raw[b.stop]?=some (idAt k j).stop ∧
     classifyTrend b=some (if j%2=0 then .uptrend else .downtrend) := by
 obtain ⟨th,ce,lab⟩:=UniversalStream.labelsAt k N hN
 refine ⟨_,_,?_,cert embed ce,?_⟩
 · rw [base_map,bottom];exact through embed th
 · intro j hj;obtain ⟨b,bf,bt,br,be,cl⟩:=lab j hj
   exact ⟨fm embed b,bf,bt,br,be,(classify embed b).trans cl⟩
theorem oneBoundedMarket :
 ∃ (y:InfPath ℚ) (S:CompletedBlockStream rule .firstSegment closedTicks),
  (∀ i,1<y i ∧ y i<3) ∧ ∀ k,
   SettledPrefixUnbounded rule .firstSegment closedTicks y k ∧
   (∀ n,S.val.confirmedOn k (prefixOf y n)=ids k ((n-2)/width k)) ∧
   (∀ j n,((idAt k j).first,(idAt k j).stop)∈S.val.confirmedOn k (prefixOf y n) ↔
      clock k (j+1)≤n) ∧
   (∀ N,∃ n,N≤(S.val.confirmedOn k (prefixOf y n)).length) ∧
   ∀ N,0<N→∃ s t:Stage ℚ,
     Through k (Stage.bottom (closedTicks (prefixOf y (clock k N)))) s ∧
     CertifiedAt s t (marks N (width k)) (marks N 9) ∧
     ∀ j<N,∃ b:Finished s.items, b.first=9*j ∧ b.stop=9*j+9 ∧
        s.raw[b.first]?=some (idAt k j).first ∧ s.raw[b.stop]?=some (idAt k j).stop ∧
        classifyTrend b=some (if j%2=0 then .uptrend else .downtrend) := by
 refine ⟨p,reader,fun i=>chart_band _,fun k=>⟨settled k,fun n=>(readers k n).trans
   (UniversalStream.tableEveryPrefix k n),?_,?_,labelsAt k⟩⟩
 · intro j n;rw [readers,UniversalStream.firstPublication]
 · intro N;refine ⟨clock k (N+1),?_⟩;rw [readers,UniversalStream.readsAt k (N+1) (by omega),vl_len];omega
theorem finite_observation (k n:Nat) (h:n≤k) : reader.val.confirmedOn k (prefixOf p n)=[] := by
 rw [readers,UniversalStream.finiteObservation _ _ h]
#print axioms unlockedTail
#print axioms through
#print axioms classify
#print axioms readers
#print axioms settled
#print axioms oneBoundedMarket
#print axioms finite_observation
end R2.BoundedStream
