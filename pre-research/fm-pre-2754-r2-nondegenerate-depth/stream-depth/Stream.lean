import Flow
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Level Chan.Defs.Order Chan.Defs.Limits Chan.Defs.Path
open Chan.Proofs.InterfaceLaws Chan.Proofs.CanonicalTower ChanLab.Tower
open Scratch.WF1M9RevLive R2.CanonDeep
namespace R2.StreamDepth
set_option linter.unusedSimpArgs false
def timeTicks (h:List ℚ) : (tickBase (P:=ℚ)).Input :=
 ⟨h.zipIdx.map (fun p=>⟨p.2,p.1⟩),by
   rw [List.isChain_iff_getElem];intro i hi
   simp only [List.getElem_map,List.getElem_zipIdx,Nat.zero_add];omega⟩
theorem tick_actual (h:List ℚ) :
 (closedTicks h).items=((tickBase (P:=ℚ)).build (timeTicks h)).seq.items.dropLast := by
 have obs (i:Nat) (l:List ℚ) :
      obsFrom i l = (l.zipIdx i).map (fun p=>point p.1 p.2) := by
   induction l generalizing i with
   | nil=>rfl
   | cons x l ih=>simp [obsFrom,List.zipIdx,ih]
 rw [closedTicks,closed_actual,obs];simp [tickBase,timeTicks,List.map_map,point,Function.comp_def]

def finishedPairs (k:Nat) (h:History ℚ) :=
 pairs (((confirmedCuts rule .firstSegment (closedTicks h))[k]?).getD [])
theorem pairsMono {a b:List Nat} (hp:a<+:b) : pairs a <+: pairs b := by
 apply zip_prefix hp
 cases a with
 | nil=>exact List.nil_prefix
 | cons x xs=>obtain ⟨t,rfl⟩:=hp;exact List.prefix_append _ _
theorem pairsHistory {h g:History ℚ} (hp:h<+:g) (k:Nat) :
  finishedPairs k h <+: finishedPairs k g := by
 unfold finishedPairs
 cases hr:(confirmedCuts rule .firstSegment (closedTicks h))[k]? with
 | none=>exact List.nil_prefix
 | some row=>
   obtain ⟨r,he,hp'⟩:=(confirmedCuts_stable (carryNine_interfaceLaws prm) carry_det (closedMono hp) k hr).2
   rw [he];exact pairsMono hp'
theorem pairsSound {h:History ℚ} {k:Nat} {p:Nat×Nat} (hm:p∈finishedPairs k h):
 Settled rule .firstSegment closedTicks h ⟨k,p.1,p.2⟩ := by
 unfold finishedPairs at hm
 cases hr:(confirmedCuts rule .firstSegment (closedTicks h))[k]? with
 | none=>simp [hr,pairs] at hm
 | some row=>
   simp only [hr,Option.getD_some] at hm
   intro g hp t
   obtain ⟨r,he,hp'⟩:=(confirmedCuts_stable (carryNine_interfaceLaws prm) carry_det (closedMono hp) k hr).1
   exact ⟨r,(localCanonical_carry_default_cuts_eq t.val t.property.2) ▸ he,(pairsMono hp').subset hm⟩
theorem towerBound {base:AltSeq ℚ} (t:LevelTower rule .firstSegment base) {k:Nat} {row:List Nat}
 (he:t.cuts[k]?=some row) : ∀ b∈row,b≤base.items.length := by
 unfold LevelTower.cuts at he;rw [List.getElem?_map] at he
 cases hh:t.partition.rows[k]? with
 | none=>simp [hh] at he
 | some c=>simp [hh] at he;subst row;exact c.bounded
theorem pairBound {base:AltSeq ℚ} {k a b:Nat} (t:LocalCanonicalDecomp rule .firstSegment base)
  (hp:InCanonRow t.val.cuts ⟨k,a,b⟩) : b≤base.items.length := by
 obtain ⟨r,hr,hm⟩:=hp
 have hh := (List.of_mem_zip hm).2
 exact towerBound _ hr _ (List.mem_of_mem_tail hh)
theorem canonicalMilestone (k N:Nat) (hn:0<N)
 (t:LocalCanonicalDecomp rule .firstSegment (baseAt k (clock k N))) :
 t.val.cuts[k]?=some (marks N (width k)) := by
 obtain ⟨r,hr,hp⟩:=(confirmedCuts_prefix_canonicalCuts (carryNine_interfaceLaws prm) carry_det _ k (confirmedMilestone k N hn))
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
   rw [base_milestone,items,vl_len] at bd
   simp only [marks,vl_get] at hlast
   rw [←hlast,Nat.mul_comm N] at gt;omega
 rw [hEq,hr]

def reader : CompletedBlockStream rule .firstSegment closedTicks := by
 refine ⟨⟨finishedPairs,fun k h t=>pairsHistory (List.prefix_append h t) k,
             fun k h=>pairs_chain _,?_⟩,fun _ _ _ hp=>pairsSound hp⟩
 intro k h p hh
 unfold finishedPairs at hh
 cases hr:(confirmedCuts rule .firstSegment (closedTicks h))[k]? with
 | none=>simp [hr,pairs] at hh
 | some r=>
   rw [hr] at hh
   change (pairs r).head?=some p at hh
   obtain ⟨cr,crh,hp⟩:=(confirmedCuts_prefix_canonicalCuts (carryNine_interfaceLaws prm) carry_det _ k hr)
   obtain ⟨t,_⟩:=localCanonical_carry_default_unique (dir:=.firstSegment) (base:=closedTicks h)
   rw [←localCanonical_carry_default_cuts_eq t.val t.property.2] at crh
   have hc:=(row_props _ crh).2
   cases r with
   | nil=>simp [pairs] at hh
   | cons a rs=>
     obtain ⟨tail,rfl⟩:=hp
     simp at hc
     cases rs with
     | nil=>simp [pairs] at hh
     | cons b bs=>simp [pairs] at hh;subst p;exact hc

theorem readersMilestone (k N:Nat) (hn:0<N) :
 reader.val.confirmedOn k (prefixOf (pathAt k) (clock k N)) =
   vlist N (fun j=>(j*width k,j*width k+width k)) := by
 change pairs (((confirmedCuts rule .firstSegment (baseAt k (clock k N)))[k]?).getD [])=_
 rw [confirmedMilestone k N hn];exact consecutive _ _
theorem prefixMono (x:InfPath ℚ) {a b:Nat} (hle:a≤b) : prefixOf x a <+: prefixOf x b := by
 induction b with
 | zero=>
   have e : a=0:=by omega
   rw [e]
 | succ b ih=>
   by_cases h:a≤b
   · apply (ih h).trans
     change vlist b x <+: vlist (b+1) x
     rw [vl_end];exact List.prefix_append _ _
   · have e:a=b+1:=by omega
     rw [e]
def idAt (k j:Nat):BlockId := ⟨k,j*width k,j*width k+width k⟩
theorem settledAt (k j:Nat) :
 Settled rule .firstSegment closedTicks (prefixOf (pathAt k) (clock k (j+1))) (idAt k j) := by
 apply pairsSound (p:=(j*width k,j*width k+width k))
 have e:=readersMilestone k (j+1) (by omega)
 change _∈reader.val.confirmedOn k _
 rw [e]
 simpa using (List.getElem_mem (l:=vlist (j+1) (fun i=>(i*width k,i*width k+width k))) (n:=j) (by simp))
theorem countPath (k n:Nat) : (baseAt k n).items.length = n-2 := by
 match n with
 | 0=>rfl
 | 1=>rfl
 | n+2=>rw [baseAt,pathAt,ticks_path _ (waveStrict _) (waveSeam _) n];simp [items]
theorem absentBefore (k j n:Nat) (hn:n<clock k (j+1))
 (t:LocalCanonicalDecomp rule .firstSegment (baseAt k n)) :
 ¬InCanonRow t.val.cuts (idAt k j) := by
 intro hp
 have bd:=pairBound t hp
 change j*width k+width k≤_ at bd
 rw [countPath] at bd
 have pos:0<width k:=by unfold width;positivity
 simp [clock,Nat.mul_add,Nat.mul_comm (width k) j] at hn
 omega
theorem livePremise (k:Nat) : SettledPrefixUnbounded rule .firstSegment closedTicks (pathAt k) k := by
 intro N
 let M:=N+1
 refine ⟨clock k M,marks M (width k),fun t=>canonicalMilestone k M (by dsimp [M];omega) t,
   by simp [marks,M];omega,?_⟩
 intro i hi a b ha hb
 have h1:i<(marks M (width k)).length:=by simp [marks,M];omega
 have h2:i+1<(marks M (width k)).length:=by simp [marks,M];omega
 rw [List.getElem?_eq_getElem h1,Option.some.injEq] at ha
 rw [List.getElem?_eq_getElem h2,Option.some.injEq] at hb
 simp only [marks,vl_get,Nat.add_mul,Nat.one_mul] at ha hb
 subst a;subst b
 apply settled_mono (hs:=settledAt k i)
 apply prefixMono
 unfold clock
 have : i+1≤M:=by dsimp [M];omega
 exact Nat.add_le_add_right (Nat.mul_le_mul_left _ this) 2
#print axioms tick_actual
#print axioms reader
#print axioms readersMilestone
#print axioms absentBefore
#print axioms livePremise
end R2.StreamDepth
