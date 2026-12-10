import DirectionalRows
import DirectionalBooks
namespace R2.Directional
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower ChanLab.Tower ChanLab.Signal
universe u
variable {P : Type u} [LinearOrder P] {xs : List (Seg P)}

/-- 只铺已确认前缀。尾后可能仍有未结段，故不以整个输入长度冒充其终点。 -/
def Tiled (a b : Nat) : List (Finished xs) → Prop
  | [] => a=b
  | g::gs => g.first=a ∧ (classifyTrend g).isSome = true ∧ Tiled g.stop b gs

private theorem appendTiled {a c b : Nat} {p q : List (Finished xs)}
    (l : Tiled a c p) (r : Tiled c b q) : Tiled a b (p++q) := by
  induction p generalizing a with
  | nil => exact (show a=c from l) ▸ r
  | cons g gs ih => exact ⟨l.1,l.2.1,ih l.2.2⟩

private theorem validTiled {pol : CenterPolicy} {a b : Nat} {q : Choice xs}
    (v : Valid pol xs a b q) : Tiled a b q.parts := by
  unfold Valid at v
  cases m : q.mode <;> rw [m] at v
  · obtain ⟨g,k,e,fa,fb,hk,_⟩ := v
    rw [e];exact ⟨fa,by simp [hk],fb⟩
  · obtain ⟨_,g,e,fa,fb,hk⟩ := v
    rw [e];exact ⟨fa,by simp [hk],fb⟩
  · have cv := v.2.2.1
    have consol (parts : List (Finished xs)) (a : Nat) (h : R2.Atomize.Cover a b parts) :
        Tiled a b parts := by
      induction parts generalizing a with
      | nil => exact h
      | cons g gs ih => exact ⟨h.1,by simp [h.2.1],ih _ h.2.2⟩
    exact consol q.parts a cv

private theorem liftTiled {ys : List (Seg P)} (pre : xs <+: ys) {a b : Nat} {p : List (Finished xs)}
    (v : Tiled a b p) : Tiled a b (p.map (extendBook pre)) := by
  induction p generalizing a with
  | nil => exact v
  | cons g gs ih => exact ⟨v.1,v.2.1,ih v.2.2⟩

/-- 输出可下游导入的真正 Finished，保留全部来源及中枢证明，而不只是类型标签。 -/
def readCertified (pol : CenterPolicy) (xs : List (Seg P)) : Nat → List Nat → Option (List (Finished xs))
  | _,[] => some []
  | a,b::cs => do
    let q ← readBlock pol xs a b
    let rest ← readCertified pol xs b cs
    return q.parts.map (extendBook (List.take_prefix b xs)) ++ rest

theorem confirmedTiling (pol : CenterPolicy) (xs : List (Seg P)) (k : Nat) :
    let cs := confirmedRow (carryNineRule CarryNineParams.default) k xs
    ∃ parts, readCertified pol xs 0 cs = some parts ∧ Tiled 0 (cs.getLastD 0) parts := by
  let r := carryNineRule CarryNineParams.default
  have walk : ∀ (cs past : List Nat) (a : Nat), confirmedWalk r k xs past a = cs →
      ∃ parts, readCertified pol xs a cs = some parts ∧ Tiled a (cs.getLastD a) parts := by
    intro cs; induction cs with
    | nil => intro past a _; exact ⟨[],rfl,rfl⟩
    | cons j js ih =>
      intro past a eq
      rcases confirmedWalk_cases r k xs past a with empty|⟨t,win,_,step⟩
      · simp [eq] at empty
      rw [eq] at step
      obtain ⟨rfl,tail⟩ := List.cons.inj step
      obtain ⟨sc,hm⟩ := winner_mem r k xs win
      obtain ⟨_,_,hs⟩ := mem_ends r k xs hm
      obtain ⟨q,hq,valid⟩ := ranked_read_total pol xs a j (k:=k) (past:=past)
        (by change (r.rank k xs past a j).isSome=true; simp [hs])
      obtain ⟨rest,hr,c⟩ := ih (a::past) j tail.symm
      refine ⟨q.parts.map (extendBook (List.take_prefix j xs)) ++ rest,by simp [readCertified,hq,hr],?_⟩
      rw [List.getLastD_cons]
      exact appendTiled (liftTiled (List.take_prefix j xs) (validTiled valid)) c
  exact walk _ [] 0 rfl
#print axioms confirmedTiling
end R2.Directional
