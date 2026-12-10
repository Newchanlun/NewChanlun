import Nested
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Limits
open R2.CanonDeep R2.StreamDepth Scratch.WF1M9RevLive
namespace R2.UniversalStream
/-- 同一见证的一体表述：同一 x、同一 S，同一行中的身份和分类，不在存在量词后更换行情。 -/
theorem oneMarket :
 ∃ (p:InfPath ℚ) (S:CompletedBlockStream rule .firstSegment closedTicks), ∀ k,
   SettledPrefixUnbounded rule .firstSegment closedTicks p k ∧
   (∀ n,S.val.confirmedOn k (prefixOf p n)=ids k ((n-2)/width k)) ∧
   (∀ j n,((idAt k j).first,(idAt k j).stop)∈S.val.confirmedOn k (prefixOf p n) ↔
      clock k (j+1)≤n) ∧
   (∀ N,∃ n,N≤(S.val.confirmedOn k (prefixOf p n)).length) ∧
   ∀ N,0<N→∃ s t:Stage ℚ,
     Through k (Stage.bottom (closedTicks (prefixOf p (clock k N)))) s ∧
     CertifiedAt s t (marks N (width k)) (marks N 9) ∧
     ∀ j<N,∃ b:Finished s.items, b.first=9*j ∧ b.stop=9*j+9 ∧
        s.raw[b.first]?=some (idAt k j).first ∧ s.raw[b.stop]?=some (idAt k j).stop ∧
        classifyTrend b=some (if j%2=0 then .uptrend else .downtrend) := by
 refine ⟨x,reader,fun k=>⟨realBPremise k,tableEveryPrefix k,firstPublication k,?_,?_⟩⟩
 · intro N;refine ⟨clock k (N+1),?_⟩
   rw [readsAt k (N+1) (Nat.zero_lt_succ _),vl_len];omega
 · intro N hN;exact ⟨_,_,labelsAt k N hN⟩
/-- 不存在一段有限前缀会在无穷多层同时有块：n 笔时每个 k≥n 的行均为空。 -/
theorem finiteObservation (k n:Nat) (hn:n≤k) : reader.val.confirmedOn k (prefixOf x n)=[] := by
 rw [tableEveryPrefix]
 have h:∀ j,j<width j:=by
   intro j;induction j with | zero=>decide | succ j ih=>rw [width_next];omega
 rw [Nat.div_eq_of_lt (by have:=h k;omega)];rfl
#print axioms oneMarket
#print axioms finiteObservation
end R2.UniversalStream
