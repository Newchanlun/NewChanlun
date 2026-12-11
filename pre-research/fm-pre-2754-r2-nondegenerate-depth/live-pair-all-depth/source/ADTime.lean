import ADFlow
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower
open R2.CanonDeep R2.StreamDepth R2.Nested R2.ND R2.Delayed R2.Whole R2.WholeDeep R2.LivePair
namespace R2.AllDepth

/-- 任意行情的当前层输入就是其最新实收事件；没有收到时不造空快照。 -/
def current (x : Nat→ℚ) (q k : Nat) : Frame := (inputs x q k).getLast?.join

theorem currentBase (q : Nat) : current theTick q 0=some (row 0 (q-2) 1) := by
  change ((quoted theTick q).getLast?).join=_
  have last : (quoted theTick q).getLast?=some (some (tape q)) := by
    simp [quoted,List.range_succ,tape]
  rw [last];change some (tape q)=_
  match q with
  | 0 => rfl
  | 1 => rfl
  | m+2 => exact congrArg some (R2.LivePair.baseAt m)

theorem currentNext (q k : Nat) :
    current theTick q (k+1) =
      if count q (k+1)=0 then none else some (row (k+1) (count q (k+1)) (21^(k+1))) := by
  unfold current;rw [inputsExact]
  cases h : count q (k+1) with
  | zero => rfl
  | succ m => rw [framesSnoc];simp

theorem present {q k : Nat} (pos : 0<count q k) :
    current theTick q k=some (row k (count q k) (21^k)) := by
  cases k with
  | zero => exact currentBase _
  | succ k => simpa [Nat.ne_of_gt pos] using currentNext q k

theorem identify {q k : Nat} {s : S} (got : current theTick q k=some s) :
    s=row k (count q k) (21^k) := by
  cases k with
  | zero => exact Option.some.inj (got.symm.trans (currentBase q))
  | succ k =>
    rw [currentNext] at got
    split at got
    · contradiction
    · exact (Option.some.inj got).symm

/-- 第三层的第一块：下层由 30 变 31，最新提议由实物产生，原始三界 0、4410、9261。 -/
theorem thirdObject :
   let s:=row 2 31 441
   current theTick 13892 2=some (row 2 30 441) ∧
   current theTick 13893 2=some s ∧
   book theTick 13892 2=[] ∧ book theTick 13893 2=[(0,21)] ∧
   publishAt s 2 ((R2.Whole.marks rule 2 s.items).length-3)=some [2] ∧
   OnBooks s 2 0 ∧ s.raw[0]?=some 0 ∧ s.raw[10]?=some 4410 ∧ s.raw[21]?=some 9261 := by
  intro s
  refine ⟨present (q:=13892) (k:=2) (by decide),present (q:=13893) (k:=2) (by decide),
    (bookExact 13892 2).trans ?_,(bookExact 13893 2).trans ?_,latestWall 2 441 2 0 (by decide),
    realAt 2 441 2 0 31 (by decide) (by decide),?_,?_,?_⟩ <;> decide +kernel

/-- 只用于证明时刻；运行器 ADReader 不引用此函数。 -/
def deadline : Nat → Nat → Nat
  | 0,n => n+2
  | d+1,n => deadline d (21*n+10)

theorem threshold (d n q : Nat) (hn : 0<n) :
    n≤count q d ↔ deadline d n ≤ q := by
  induction d generalizing n with
  | zero => dsimp [count,deadline];omega
  | succ d ih =>
    rw [count,deadline,←ih (21*n+10) (by omega)]
    unfold quota;omega

theorem strictDeadline (d : Nat) {a b : Nat} (lt : a<b) : deadline d a<deadline d b := by
  induction d generalizing a b with
  | zero => simp [deadline,lt]
  | succ d ih => exact ih (by omega : 21*a+10<21*b+10)

theorem exactCount (d n : Nat) (hn : 0<n) : count (deadline d n) d=n := by
  have yes:=(threshold d n (deadline d n) hn).2 le_rfl
  have no : ¬n+1≤count (deadline d n) d := fun h=>
    (Nat.not_le_of_lt (strictDeadline d (Nat.lt_succ_self n))) ((threshold d _ _ (by omega)).1 h)
  omega

theorem doubleClock (d n : Nat) : 2*deadline d n=21^d*(2*n+1)+3 := by
  induction d generalizing n with
  | zero => simp [deadline];omega
  | succ d ih =>
    rw [deadline,ih,pow_succ];ring

theorem clockClosed (d n : Nat) : deadline d n=21^d*n+(21^d-1)/2+2 := by
  have eq:=doubleClock d n
  rw [Nat.mul_add,Nat.mul_one,show 21^d*(2*n)=2*(21^d*n) by ring] at eq
  have pos : 0<21^d := by positivity
  omega

/-- “曾可提议”允许任意接缝，而真实读数器只查最新接缝。 -/
def could (q k n : Nat) : Prop := ∃ r≤q, ∃ s z p,
    current theTick r k=some s ∧ publishAt s k z=some p ∧ 2*n∈p

theorem firstProposal (q k i : Nat) : could q k (i+1) ↔ deadline (k+1) (i+1)≤q := by
  constructor
  · rintro ⟨r,le,s,z,p,got,hit,mem⟩
    rw [identify got] at hit
    exact ((threshold k (21*(i+1)+10) r (by omega)).1 (gatedMin (by positivity) hit mem)).trans le
  · intro le
    let m:=21*(i+1)+10
    let r:=deadline k m
    have atR:count r k=m:=exactCount k m (by dsimp [m];omega)
    have real := present (q:=r) (k:=k) (by rw [atR];dsimp [m];omega)
    rw [atR] at real
    exact ⟨r,le,_,_,_,real,latestWall k (21^k) k i (by positivity),lastEven i⟩

theorem firstArchive (q k i : Nat) :
    i<(book theTick q k).length ↔ deadline (k+1) (i+1)≤q := by
  rw [bookExact]; simp only [R2.LivePair.ids,vl_len]
  exact threshold (k+1) (i+1) q (by omega)

end R2.AllDepth
