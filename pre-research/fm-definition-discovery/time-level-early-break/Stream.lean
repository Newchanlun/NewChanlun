import Monitor

namespace AfterBreak
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.InterfaceLaws ChanLab.Tower
variable {P : Type} [LinearOrder P]

private theorem eligible_prefix {xs ys : List (Seg P)} (hp : xs <+: ys)
    {i s b m : Nat} {old : CoreHull P} (le : m ≤ xs.length) :
    Eligible ys i s b old m ↔ Eligible xs i s b old m := by
  unfold Eligible
  simp only [window?_prefix hp le,extract_prefix hp le]
  constructor
  · rintro ⟨ge,n,z,fs,win,bound,rel,budget⟩
    refine ⟨ge,n,z,?_,win,bound,rel,budget⟩
    have lo := (firstSeedFrom_info fs).1
    have hi := (window?_le_len win).1
    cases hx : firstSeedFrom xs b with
    | some k => exact (firstSeedFrom_prefix hp hx).symm.trans fs
    | none =>
      have mem : n ∈ (List.range (xs.length-b)).map (b+·) :=
        List.mem_map.mpr ⟨n-b,List.mem_range.mpr (by omega),by omega⟩
      have miss := List.find?_eq_none.mp hx n mem
      have yes := (firstSeedFrom_info fs).2.1
      rw [window?_prefix hp (by omega : n+3 ≤ xs.length)] at yes
      exact (miss yes).elim
  · rintro ⟨ge,n,z,fs,win,bound,rel,budget⟩
    exact ⟨ge,n,z,firstSeedFrom_prefix hp fs,win,bound,rel,budget⟩

/-- 从已经认证的脱核边界开始；只消费已发布的子片。尾部无事件不作强制结片。 -/
def firstCut (st : Cursor P) : List (Seg P) → Option (Nat × Nat)
  | [] => none
  | v::vs =>
    match accept st v with
    | .wait t => firstCut t vs
    | .never => none
    | .publish i j => some (i,j)

private def MinAfter (p : Nat → Prop) (start m : Nat) : Prop :=
  start < m ∧ p m ∧ ∀ t, start < t → t < m → ¬ p t

private theorem suffix_exact (zz : Zigzag P) (pre post more : List (Seg P))
    (hx : zz.toAltSeq.items = pre++post++more) {i s m : Nat} (hi : i ≤ pre.length)
    (old : CoreHull P) :
    firstCut (checkpoint pre post i s old) more = some (i,m) ↔
      MinAfter (Eligible zz.toAltSeq.items i s pre.length old) (pre++post).length m := by
  let E := Eligible zz.toAltSeq.items i s pre.length old
  induction more generalizing post with
  | nil =>
    simp only [List.append_nil] at hx
    constructor
    · intro h; contradiction
    · rintro ⟨lt,⟨_,n,z,_,w,_,_,_⟩,_⟩
      have := (window?_le_len w).2
      rw [hx] at this; omega
  | cons v vs ih =>
    let next := post++[v]
    let k := (pre++next).length
    have hk : k = (pre++post).length + 1 := by simp [k,next,Nat.add_assoc]
    have hx' : zz.toAltSeq.items = (pre++next)++vs := by simp [hx,next,List.append_assoc]
    have hp : (pre++next) <+: zz.toAltSeq.items := hx' ▸ List.prefix_append _ _
    have pub : reply (checkpoint pre next i s old) = .publish i k ↔ E k :=
      (publish_iff pre next hi old).trans (eligible_prefix hp (le_refl _)).symm
    simp only [firstCut,accept,advance_checkpoint]
    change (match reply (checkpoint pre next i s old) with
      | .wait t => firstCut t vs | .never => none | .publish a j => some (a,j)) = some (i,m) ↔
      MinAfter E (pre++post).length m
    cases hr : reply (checkpoint pre next i s old) with
    | publish a j =>
      have ids : a = i ∧ j = k := by
        unfold reply at hr
        split at hr
        · cases hr; exact ⟨rfl,by simp [k,checkpoint]⟩
        · split at hr <;> contradiction
      obtain ⟨ha,hj⟩ := ids
      subst a j
      have hit := pub.mp hr
      constructor
      · intro h
        have eq := congrArg Prod.snd (Option.some.inj h)
        change k = m at eq
        subst m
        exact ⟨by omega,hit,fun _ lo lt => by omega⟩
      · rintro ⟨after,_,least⟩
        have eq : k = m := by
          by_contra ne
          exact least k (by omega) (by omega) hit
        subst m; rfl
    | never =>
      have miss : ¬ E k := fun hit => by have bad := (pub.mpr hit).symm.trans hr; contradiction
      have dead := never_later (m := m) pre next hi old hr vs zz hx'
      constructor
      · intro h; contradiction
      · rintro ⟨after,hit,_⟩
        by_cases eq : m = k
        · exact (miss (eq ▸ hit)).elim
        · exact (dead (by omega : k < m) hit).elim
    | wait st =>
      have eq : st = checkpoint pre next i s old := by
        unfold reply at hr
        split at hr
        · contradiction
        · split at hr
          · contradiction
          · cases hr; rfl
      subst st
      have miss : ¬ E k := fun hit => by have bad := (pub.mpr hit).symm.trans hr; contradiction
      refine (ih next hx').trans ?_
      change MinAfter E k m ↔ MinAfter E (pre++post).length m
      constructor
      · rintro ⟨lt,hit,least⟩
        refine ⟨by omega,hit,fun t lo endLt => ?_⟩
        by_cases eq : t = k
        · simpa [eq] using miss
        · exact least _ (by omega) endLt
      · rintro ⟨lt,hit,least⟩
        have ne : m ≠ k := fun eq => miss (eq ▸ hit)
        exact ⟨by omega,hit,fun _ lo en => least _ (by omega) en⟩

/-- 从脱核子片起的所有共同延拓：第一条实际回执恰是最早通过的边界，成员从 i（不是 b）起。 -/
theorem native_first (zz : Zigzag P) (pre post : List (Seg P))
    (hx : zz.toAltSeq.items = pre++post) {i s m : Nat} {z : Center P}
    (h : Broken zz.toAltSeq.items i s pre.length z) (past : List Nat) :
    firstCut (checkpoint pre [] i s z.zZone) post = some (i,m) ↔
      (confirmedWalk rule 0 zz.toAltSeq.items past i).head? = some m := by
  have hi := (firstSeedFrom_info h.seed).1
  have hb := (window?_le_len h.win).1
  rw [suffix_exact zz pre [] post (by simpa using hx) (by omega), first_receipt zz h past]
  simp only [List.append_nil]
  constructor
  · rintro ⟨_,hit,least⟩
    refine ⟨hit,fun t lt e => least _ ?_ lt e⟩
    have bounds := (deadline zz e).1
    omega
  · rintro ⟨hit,least⟩
    have bounds := (deadline zz hit).1
    exact ⟨by omega,hit,fun t _ lt => least t lt⟩
private theorem firstCut_left (st : Cursor P) (xs : List (Seg P)) {a j : Nat}
    (h : firstCut st xs = some (a,j)) : a = st.i := by
  induction xs generalizing st with
  | nil => contradiction
  | cons v vs ih =>
    generalize hd : probeWith (advance st v).longEnough (advance st v).testZone (advance st v).bank (advance st v).post = yes at *
    cases yes with
    | true =>
      simp only [firstCut,accept,reply,hd,↓reduceIte,Option.some.injEq,Prod.mk.injEq] at h
      exact h.1.symm
    | false =>
      cases hb : (!(advance st v).longEnough || (advance st v).bank.isNone || decide (10 ≤ (advance st v).post.length)) <;>
        simp only [firstCut,accept,reply,hd,hb,Bool.false_eq_true,↓reduceIte] at h
      · exact ih (advance st v) h
      · contradiction

theorem firstCut_native_eq (zz : Zigzag P) (pre post : List (Seg P))
    (hx : zz.toAltSeq.items = pre++post) {i s : Nat} {z : Center P}
    (h : Broken zz.toAltSeq.items i s pre.length z) (past : List Nat) :
    firstCut (checkpoint pre [] i s z.zZone) post =
      (confirmedWalk rule 0 zz.toAltSeq.items past i).head?.map (i,·) := by
  cases hr : (confirmedWalk rule 0 zz.toAltSeq.items past i).head? with
  | some j => exact (native_first zz pre post hx h past).mpr hr
  | none =>
    cases hc : firstCut (checkpoint pre [] i s z.zZone) post with
    | none => rfl
    | some p =>
      obtain ⟨a,j⟩ := p
      have eq : a = i := firstCut_left _ _ hc
      subst a
      have contra := (native_first zz pre post hx h past).mp hc
      rw [hr] at contra
      contradiction
end AfterBreak
