import GRConsume

open Chan.Defs Chan.Defs.Alt Chan.Defs.Level
open R2.Delayed R2.WholeDeep R2.AllDepth
namespace R2.GeneralRead

/-- 只给旧报价里确已发布的身份，就能保证以后有当前 stage。
    在这个 stage 上，“原求解成功”与“从原实返的同位父对象读回旧身份”恰好等价。 -/
theorem usableIff {h g : List ℚ} (p : h <+: g) (k : Nat) {i : Nat} {id : Nat×Nat}
    (saved : (readHistory h k)[i]?=some id) :
    ∃ u : S, here g k=some u ∧
      ((result k u).isSome=true ↔
        ∃ (path : List Nat) (ps : List (Finished u.items)) (f : Finished u.items),
          result k u=some (path,ps) ∧ ps[i]?=some f ∧ (f.first,f.stop)=id) := by
  rcases finiteSound h k with e|⟨s,last,_,_⟩
  · unfold readHistory at saved
    rw [e] at saved
    change ([] : Table)[i]?=some id at saved
    simp at saved
  have atH : here h k=some s := by simp [here,lastFrame,last]
  obtain ⟨u,atG,_⟩ := persists p k atH
  refine ⟨u,atG,?_⟩
  constructor
  · intro success
    obtain ⟨⟨path,ps⟩,sol⟩ := Option.isSome_iff_exists.mp success
    obtain ⟨f,pick,eq⟩ := readParent p k atG sol saved
    exact ⟨path,ps,f,sol,pick,eq⟩
  · rintro ⟨path,ps,_,sol,_,_⟩
    rw [sol]; rfl

#print axioms usableIff
end R2.GeneralRead
