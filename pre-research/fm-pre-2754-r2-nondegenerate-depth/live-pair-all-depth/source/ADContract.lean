import ADGeometry
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower
open R2.CanonDeep R2.StreamDepth R2.Nested R2.ND R2.Delayed R2.Whole R2.WholeDeep R2.LivePair
namespace R2.AllDepth

/-- 重读所需的兼容性：旧段表和原坐标表都是当前的前缀。 -/
def Compatible (s u : S) := s.items <+: u.items ∧ s.raw <+: u.raw
def LegalAt (xs : List Frame) (u : S) := ∀ s : S, some s ∈ xs → Compatible s u

theorem offeredBooks {k : Nat} {s u : S} (pre : s.items <+: u.items)
    {path : List Nat} {ps : List (Finished u.items)} (now : result k u=some (path,ps)) :
    offer k s <+: ps.map fun f=>(f.first,f.stop) := by
  let ms:=R2.Whole.marks rule k s.items
  let ns:=R2.Whole.marks rule k u.items
  unfold offer
  change ((((publishAt s k (ms.length-3)).map _).map _).getD []) <+: _
  cases pub : publishAt s k (ms.length-3) with
  | none => exact List.nil_prefix
  | some p =>
    have inc := onSuccessfulFuture pre pub now
    cases br : netBank u.items ns with
    | none =>
      change (netBank u.items ns).bind _=_ at now
      rw [br] at now; contradiction
    | some gs =>
      change (netBank u.items ns).bind _=_ at now
      rw [br] at now
      have dec : decompose (fixedF u.items ns gs) (ns.length-1)=some (path,ps) := now
      rw [witness_values (v:=0) (show ns[0]?=some 0 from rfl) (recovered dec).2]
      apply pairsMono
      apply (List.prefix_cons_inj 0).mpr
      refine extendRaw ?_ inc ?_
      · change R2.Whole.marks rule k s.items <+: R2.Whole.marks rule k u.items
        rw [levelCoords,levelCoords]
        exact coordsPre pre
      · intro j hj
        have bound := nextCutFits pub hj
        exact (Nat.lt_succ_self _).trans bound

/-- 已经过的输入若均与当前 stage 兼容，且其 result 成功，所有已发身份都仍在实际父表中。 -/
theorem reread (xs : List Frame) {k : Nat} {u : S} (ok : LegalAt xs u)
    {path : List Nat} {ps : List (Finished u.items)} (now : result k u=some (path,ps)) :
    (run k xs).saved <+: ps.map fun f=>(f.first,f.stop) := by
  induction xs using List.reverseRecOn with
  | nil => exact List.nil_prefix
  | append_singleton xs a ih =>
    have earlier := ih (fun s h=>ok s (List.mem_append_left _ h))
    rw [runSnoc]
    cases a with
    | none => exact earlier
    | some s =>
      change advanceTable _ _ <+: _
      unfold advanceTable;split
      · exact offeredBooks (ok s (by simp)).1 now
      · exact earlier

theorem repeatInput (z : State) (k : Nat) (f : Frame) :
    push k (push k z f) f=push k z f := by
  cases f with
  | none => rfl
  | some s =>
    by_cases e : z.saved <+: offer k s
    · apply idle
      change offer k s <+: advanceTable _ _
      simp [advanceTable,e]
    · have hold : push k z (some s)=z := by simp [push,advanceTable,e]
      rw [hold];exact hold

end R2.AllDepth
