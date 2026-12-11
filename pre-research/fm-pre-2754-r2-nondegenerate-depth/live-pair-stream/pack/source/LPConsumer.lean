import LPFeedback
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Limits Chan.Proofs.CanonicalTower
open R2.CanonDeep R2.StreamDepth R2.Nested R2.ND R2.Delayed R2.Whole R2.WholeDeep
namespace R2.LivePair

theorem distinctIDs (n:Nat) : (ids n).Nodup := by
  apply List.nodup_ofFn.mpr
  intro a b eq
  have la := congrArg Prod.fst eq
  change 21*a.val=21*b.val at la
  apply Fin.ext;omega

/-- 先固定行情，再量化所有报价前缀与所有发布序号。 -/
theorem sameTapeOnline :
    (∀ j,100≤theTick j) ∧
    (∀ q, (result 0 (tape q)).isSome=true ∧
      archive (hist q)=ids ((q-12)/21) ∧ (archive (hist q)).Nodup ∧
      ∀ i, i<(archive (hist q)).length → OnBooks (tape q) 0 i) ∧
    (∀ i q, i<(archive (hist q)).length ↔ 21*(i+1)+12≤q) :=
  ⟨marketPositive,fun q=>⟨healthyEveryQuote q,everyClock q,(everyClock q) ▸ distinctIDs _,fun i=>actualEvery i q⟩,entryTime⟩

/-- 对所有有理后缀永久定案是另一命题：本条活跃行情上没有这样的拍。 -/
theorem noUnconditional (q:Nat) (p:Nat×Nat) : ¬Settled (hist q) p := by
  intro assumed
  let n := (observed (hist q)).length+q+1
  have order : q≤21*n+2 := by dsimp [n];omega
  obtain ⟨tail,eq⟩:=prefixMono theTick order
  have held:=afterPubNoChange assumed tail
  change hist q++tail=hist (21*n+2) at eq
  rw [eq,observedBase,show coords (row 0 (21*n) 1)=bounds n from conf21 0 n 1 0 (by decide)] at held
  have len:=congrArg List.length held
  simp only [bounds,vl_len] at len
  dsimp [n] at len;omega

/-- 归并中间拍的实返父账与冻结档案分别求值。 -/
def sample (q:Nat) := (q,observed (hist q),snap (hist q),archive (hist q))
#eval [32,33,44,53,54].map sample
#check R2.Delayed.archiveMono
#check R2.Delayed.archiveGood
#print axioms R2.Delayed.archiveMono
#print axioms R2.Delayed.archiveGood
#print axioms marksRestrict
#print axioms wallRead
#print axioms entryTime
#print axioms everyClock
#print axioms actualEvery
#print axioms sameTapeOnline
#print axioms noUnconditional
#print axioms upperLatest
#print axioms upperAfter

end R2.LivePair
