import Seed
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Order Chan.Defs.Level
open Chan.Proofs.Fm10bExpandBranch
open Chan.Audit.Separation.Fm60bLegacyTally
namespace R2.Event60
variable {P : Type _} [LinearOrder P]
private theorem inFold {α:Type _} [BEq α] [LawfulBEq α] (l acc:List α) (q:α) :
 q∈l.foldl (fun a e=>if a.contains e then a else a++[e]) acc ↔ q∈acc ∨ q∈l := by
 induction l generalizing acc with
 | nil=>simp
 | cons e l ih=>
   simp only [List.foldl_cons,List.mem_cons,ih]
   by_cases he:e∈acc
   · simp [he];aesop
   · simp [he,or_assoc]
theorem eventsMem (xs:List (Seg P)) (k:Nat) (d:Dir) :
 (k,d)∈legacyEvents xs ↔ ∃ n<xs.length,∃ h, legacyScanHit? xs n=some h ∧ h.k=k ∧ h.side=d := by
 unfold legacyEvents
 rw [inFold]
 simp only [List.not_mem_nil,false_or,List.mem_filterMap,List.mem_range,Option.map_eq_some_iff,Prod.mk.injEq]
theorem formalMem (xs:List (Seg P)) (k:Nat) (d:Dir) :
 eventClass xs (k,d)=.formal ↔
 ∃ n<xs.length,((legacyScanHit? xs n).map triple)=some (k,d,.formal) := by
 have cls : eventClass xs (k,d)=.formal ↔ .formal∈eventClasses xs (k,d) := by
   unfold eventClass
   dsimp only
   split_ifs <;> simp_all
 rw [cls,eventClasses,List.mem_filterMap]
 simp only [List.mem_range]
 constructor
 · rintro ⟨n,hn,h⟩;refine ⟨n,hn,?_⟩
   cases hh:legacyScanHit? xs n with
   | none=>simp [hh] at h
   | some u=>
     simp only [hh,Option.bind_some] at h
     split at h <;> simp_all [triple]
 · rintro ⟨n,hn,h⟩
   obtain ⟨u,hu,eq⟩:=Option.map_eq_some_iff.mp h
   simp only [triple,Prod.mk.injEq] at eq
   obtain ⟨rfl,rfl,cl⟩:=eq
   exact ⟨n,hn,by simp [hu,cl]⟩

/-- 旧 T 档按 (实际离开段,方向) 去重且至少有一个一致种子，恰是主线曾正式接受的事件。 -/
theorem eventClass_formal_iff (xs : List (Seg P)) (k : Nat) (d : Dir) :
    ((k,d)∈legacyEvents xs ∧ eventClass xs (k,d)=.formal) ↔
    ∃ n<xs.length,((Center.window? xs n (n+extRun xs n)).bind fun z=>z.departureIndex? d xs)=some k := by
 constructor
 · rintro ⟨_,hc⟩
   obtain ⟨n,hn,h⟩:=(formalMem xs k d).mp hc
   exact ⟨n,hn,(legacy_formal_iff_departure xs n k d).mp h⟩
 · rintro ⟨n,hn,dep⟩
   have h:=(legacy_formal_iff_departure xs n k d).mpr dep
   refine ⟨(eventsMem xs k d).mpr ?_,(formalMem xs k d).mpr ⟨n,hn,h⟩⟩
   obtain ⟨u,hu,eq⟩:=Option.map_eq_some_iff.mp h
   simp only [Prod.mk.injEq] at eq
   exact ⟨n,hn,u,hu,eq.1,eq.2.1⟩

#print axioms legacy_formal_iff_departure
#print axioms eventClass_formal_iff
#print axioms Chan.Audit.Separation.Fm60bLegacyTally.perSeed_fourSeg_counts_accepted
#print axioms Chan.Audit.Separation.Fm60bLegacyTally.dedupe_minSeed_disagrees
end R2.Event60
