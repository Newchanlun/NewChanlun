import Stream
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Level Chan.Defs.Order Chan.Defs.Limits Chan.Defs.Path
open Chan.Proofs.InterfaceLaws Chan.Proofs.CanonicalTower ChanLab.Tower
open Scratch.WF1M9RevLive R2.CanonDeep
namespace R2.StreamDepth
def ids (k N:Nat) := vlist N (fun j=>(j*width k,j*width k+width k))
theorem blockFirst (k j n:Nat) :
 ((idAt k j).first,(idAt k j).stop) ∈ reader.val.confirmedOn k (prefixOf (pathAt k) n) ↔
   clock k (j+1)≤n := by
 constructor
 · intro hm
   by_contra! hn
   obtain ⟨t,_⟩:=localCanonical_carry_default_unique (dir:=.firstSegment) (base:=baseAt k n)
   exact absentBefore k j n hn t (pairsSound hm _ (List.prefix_refl _) t)
 · intro he
   apply (pairsHistory (prefixMono _ he) k).subset
   change _∈reader.val.confirmedOn k _
   rw [readersMilestone k (j+1) (by omega)]
   simpa [ids,idAt] using (List.getElem_mem (l:=ids k (j+1)) (n:=j) (by simp [ids]))

theorem allPrefixes (k n:Nat) :
 reader.val.confirmedOn k (prefixOf (pathAt k) n) = ids k ((n-2)/width k) := by
 let N:=(n-2)/width k
 let L:=reader.val.confirmedOn k (prefixOf (pathAt k) n)
 have pos:0<width k:=by unfold width;positivity
 have before:n<clock k (N+1):=by
   have e:=Nat.lt_mul_div_succ (n-2) pos
   change n<width k*(N+1)+2
   dsimp [N];omega
 have upper:L <+: ids k (N+1) := by
   have p:=pairsHistory (prefixMono (pathAt k) (Nat.le_of_lt before)) k
   change L <+: reader.val.confirmedOn k _ at p
   rw [readersMilestone k (N+1) (Nat.zero_lt_succ _)] at p;exact p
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
     have p:=pairsHistory (prefixMono (pathAt k) hp) k
     change reader.val.confirmedOn k _ <+: L at p
     rw [readersMilestone k (z+1) (by omega)] at p;exact p
 change L=ids k N
 symm;apply lower.eq_of_length_le
 by_contra! bad
 have idx:N<L.length:=by simpa [ids] using bad
 have hh:=getElem?_of_prefix upper idx
 rw [List.getElem?_eq_getElem idx,List.getElem?_eq_getElem (by simp [ids]),Option.some.injEq] at hh
 have hm:=List.getElem_mem (l:=L) idx
 rw [hh] at hm
 have notyet:= (blockFirst k N n).1 (by simpa [ids,idAt] using hm)
 omega
theorem countEveryPrefix (k n:Nat) :
  (reader.val.confirmedOn k (prefixOf (pathAt k) n)).length=(n-2)/width k := by
 rw [allPrefixes];simp [ids]

theorem labels (k N:Nat) (hn:0<N) :
 Through k (Stage.bottom (baseAt k (clock k N))) (st (wave 1) (9*N) (9^k)) ∧
 CertifiedAt (st (wave 1) (9*N) (9^k)) (st mother N (width k)) (marks N (width k)) (marks N 9) ∧
 ∀ j<N, ∃ b:Finished (st (wave 1) (9*N) (9^k)).items,
   b.first=9*j ∧ b.stop=9*j+9 ∧
   (st (wave 1) (9*N) (9^k)).raw[b.first]?=some (idAt k j).first ∧
   (st (wave 1) (9*N) (9^k)).raw[b.stop]?=some (idAt k j).stop ∧
   classifyTrend b=some (if j%2=0 then .uptrend else .downtrend) := by
 constructor
 · rw [bottom_milestone];simpa using actualStages k N 1 hn (by decide)
 have ew:width k=9*9^k:=by simp [width,pow_succ,Nat.mul_comm]
 constructor
 · rw [ew];exact fixedStep (wave 0) hn (by positivity) (waveStrict 0 N)
 intro j hj
 obtain ⟨b,hb,ht,hc⟩:=certifiedRow (wave 0) (waveStrict _ N) j hj (h:=9^k)
 refine ⟨b,hb,ht,?_,?_,?_⟩
 · rw [hb];change (marks (9*N) (9^k))[9*j]?=_
   rw [List.getElem?_eq_getElem (by simp [marks];omega)]
   simp only [marks,vl_get,idAt,ew,Option.some.injEq];ring
 · rw [ht];change (marks (9*N) (9^k))[9*j+9]?=_
   rw [List.getElem?_eq_getElem (by simp [marks];omega)]
   simp only [marks,vl_get,idAt,ew,Option.some.injEq];ring
 · apply hc.trans;by_cases e:j%2=0 <;> simp [wave,mother,e,kind]

/-- 同一个可计算的 reader、每个预定 k 一条无限价格历史；各个前缀不是各自另选样本。 -/
theorem fixedDepthStream :
 ∃ S:CompletedBlockStream rule .firstSegment closedTicks, ∀ k, ∃ x:InfPath ℚ,
    SettledPrefixUnbounded rule .firstSegment closedTicks x k ∧
    (∀ n,(S.val.confirmedOn k (prefixOf x n)).length=(n-2)/width k) ∧
    (∀ j n,((idAt k j).first,(idAt k j).stop)∈S.val.confirmedOn k (prefixOf x n) ↔ clock k (j+1)≤n) ∧
    (∀ N,∃ n,N≤(S.val.confirmedOn k (prefixOf x n)).length) := by
 refine ⟨reader,fun k=>⟨pathAt k,livePremise k,countEveryPrefix k,blockFirst k,?_⟩⟩
 intro N
 refine ⟨clock k (N+1),?_⟩
 rw [readersMilestone k (N+1) (Nat.zero_lt_succ _),vl_len];omega
#print axioms blockFirst
#print axioms countEveryPrefix
#print axioms labels
#print axioms fixedDepthStream
end R2.StreamDepth
