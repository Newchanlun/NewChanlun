import Program
open Chan.Defs.Limits R2.WholeDeep R2.StreamDepth R2.UniversalStream
namespace R2.Delayed
set_option maxHeartbeats 15000000
set_option maxRecDepth 1000000
-- 同一原始前缀上，“成功后缀域的已发”与“任意后缀的可发”同时实测。
theorem canAndCannot :
 [(0,21)] <+: archive p33 ∧ snap p53=none ∧ ¬Settled p33 (0,21) :=by
 have offered33 : offered p33=[(0,21)]:=by
   unfold offered
   rw [doubleReal.1];change ((rawAt p33 1).map _).getD []=_;rw [doubleReal.2.2.1];rfl
 constructor
 · rw [←offered33];exact latestIn doubleReal.2.1
 refine ⟨clear44,?_⟩
 apply noPubOfDrop (h:=p33) (tail:=(p44.drop 33)++(p53.drop 44))
 have e:p33++(p44.drop 33++p53.drop 44)=p53:=by decide +kernel
 rw [e];exact clear44

#print axioms canAndCannot
#print axioms strictPositive
#print axioms fork
#print axioms afterPubNoChange
#print axioms finiteFuture
#print axioms rawGood
#print axioms healthyEvery
#print axioms archiveMono
#print axioms archiveGood
#print axioms continuous
#eval (pStuck.length, observed pStuck, snap pStuck)
#eval (rawAt (R2.Nested.market.take 32) 1, offered p33, snap p44, observed p53, snap p53)
#eval ((archive (prefixOf x 29)), (archive (prefixOf x 38)))
end R2.Delayed
