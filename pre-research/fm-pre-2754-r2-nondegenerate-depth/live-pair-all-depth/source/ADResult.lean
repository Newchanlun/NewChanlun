import ADTime
import ADContract
open Chan.Defs.Limits Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower
open R2.CanonDeep R2.StreamDepth R2.Nested R2.ND R2.Delayed R2.Whole R2.WholeDeep R2.LivePair
namespace R2.AllDepth

theorem liftEmpty (s : S) : liftPrefix s []=none := by
  unfold liftPrefix
  cases e:s.raw[0]? with
  | none => simp [e]
  | some a => simp [e,Stage.ascend]

/-- 每一拍重从当前下层 stage 用整份已发前缀粗化，与事件流缓存的当前上层完全相等。 -/
theorem liveLift (q k : Nat) :
    (current theTick q k).bind (fun s => liftPrefix s (book theTick q k)) =
      current theTick q (k+1) := by
  rw [bookExact,currentNext]
  split
  · rename_i zero
    rw [zero]
    cases current theTick q k with
    | none => rfl
    | some s => exact liftEmpty s
  · rename_i ne
    have fit : 21*count q (k+1)≤count q k := by dsimp [count,quota];omega
    have pos : 0<count q k := by omega
    rw [present pos]
    simpa only [Option.bind_some,pow_succ,Nat.mul_comm (21^k) 21] using
      liftIds k (count q k) (count q (k+1)) (21^k) fit (by omega) (by positivity)

theorem secondAgrees (q : Nat) : current theTick q 1=sealedRise q := by
  rw [currentNext q 0]
  have eq : (archive (hist q)).length=count q 1 := by
    change (archive (prefixOf theTick q)).length=_
    rw [←baseAgrees,bookExact];simp [R2.LivePair.ids]
  split
  · rename_i z
    have empty := List.length_eq_zero_iff.mp (eq.trans z)
    simp [sealedRise,empty,Stage.ascend]
  · rename_i p
    exact (feedbackAt q (n:=count q 1) eq (Nat.pos_of_ne_zero p)).symm

theorem stepCap (q k : Nat) : 21*count q (k+1)≤count q k := by dsimp [count,quota];omega

theorem rawCap (q d : Nat) : 21^d*count q d≤q-2 := by
  induction d with
  | zero => simp [count]
  | succ d ih =>
    rw [pow_succ,Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (stepCap q d)).trans ih

theorem closedCount (q d : Nat) :
    count q d = (q-((21^d-1)/2+2))/21^d := by
  let h:=21^d
  let lag:=(h-1)/2+2
  have pos:0<h:=by dsimp [h];positivity
  have iff (i : Nat) : i+1≤count q d ↔ i+1≤(q-lag)/h := by
    rw [threshold d (i+1) q (by omega),clockClosed,Nat.le_div_iff_mul_le pos]
    change h*(i+1)+(h-1)/2+2≤q ↔ (i+1)*h≤q-lag
    rw [Nat.mul_comm (i+1) h]
    have nonzero : 0<h*(i+1):=Nat.mul_pos pos (by omega)
    dsimp only [lag];omega
  change count q d=(q-lag)/h
  apply Nat.le_antisymm
  · by_contra! bad
    exact (Nat.not_succ_le_self _) ((iff _).1 bad)
  · by_contra! bad
    exact (Nat.not_succ_le_self _) ((iff _).2 bad)

theorem currentHealthy {q k : Nat} {s : S} (hit : current theTick q k=some s) :
    (result k s).isSome=true := by
  have eq : result k s=result 0 s := by unfold result;rw [levelCoords k]
  rw [eq,identify hit];exact healthyRow _ _ _ (by positivity)

theorem coordRaw (k m j : Nat) (le : j≤m) :
    (row k m (21^k)).raw[j]?=some (21^k*j) := by
  change (R2.CanonDeep.marks m (21^k))[j]?=_
  rw [List.getElem?_eq_getElem (by simp [R2.CanonDeep.marks];omega)]
  simp [R2.CanonDeep.marks,Nat.mul_comm]

/-- 实际组账、已确认三界、原段坐标、实际路径中旧父尾仍在——同一拍、同一个 stage。 -/
theorem allBooks (q k i : Nat) (pub : i<(book theTick q k).length) :
    ∃ s, current theTick q k=some s ∧ OnBooks s k i ∧
      s.raw[21*i]?=some (21^k*(21*i)) ∧
      s.raw[21*i+10]?=some (21^k*(21*i+10)) ∧
      s.raw[21*i+21]?=some (21^k*(21*i+21)) ∧
      ∀ path ps,result k s=some (path,ps) → evens 0 (i+1) <+: path := by
  have time:=(firstArchive q k i).1 pub
  have le := (threshold k (21*(i+1)+10) q (by omega)).2 time
  refine ⟨_,present (by omega),realAt k (21^k) k i (count q k) (by positivity) le,
    coordRaw k _ _ (by omega),coordRaw k _ _ (by omega),coordRaw k _ _ (by omega),?_⟩
  intro path ps now
  exact onSuccessfulFuture (itemsPre k (21^k) le) (latestWall k (21^k) k i (by positivity)) now

/-- 在恰好的发布时间上，两种首次的充分性用的正是最新接缝，而非任选过往接缝。 -/
theorem atRelease (k i : Nat) :
    let q:=deadline (k+1) (i+1)
    let n:=i+1
    let s:=row k (21*n+10) (21^k)
    current theTick q k=some s ∧
    publishAt s k ((R2.Whole.marks rule k s.items).length-3)=some (evens 0 n) ∧
    offer k s=R2.LivePair.ids n ∧ book theTick q k=R2.LivePair.ids n := by
  intro q n s
  have num : count q k=21*n+10 := exactCount k _ (by omega)
  have here:=present (q:=q) (k:=k) (by rw [num];omega)
  rw [num] at here
  exact ⟨here,latestWall k _ k i (by positivity),offerWall k _ k i (by positivity),
    (bookExact q k).trans (congrArg R2.LivePair.ids (exactCount (k+1) n (by dsimp [n];omega)))⟩

end R2.AllDepth
