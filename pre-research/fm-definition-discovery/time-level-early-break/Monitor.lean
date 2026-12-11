import Budget
import ChanLab.Proved.Tower.MinConfirmDelay
namespace AfterBreak
open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Level ChanLab.Tower
variable {P : Type} [LinearOrder P]

def bump (d : Nat) (z : Center P) : Center P := {z with start := d+z.start}

theorem win_shift (pre post : List (Seg P)) (a m : Nat) :
    Center.window? (pre++post) (pre.length+a) (pre.length+m) =
      (Center.window? post a m).map (bump pre.length) := by
  have he : (pre++post).extract (pre.length+a) (pre.length+m) = post.extract a m := by
    simp [List.extract,List.drop_append,List.drop_eq_nil_of_le (show pre.length ≤ pre.length+a by omega),show pre.length + m - (pre.length+a) = m - a by omega]
  unfold Center.window?
  by_cases hi : m > post.length
  · simp [hi]
  · simp only [List.length_append,Nat.add_lt_add_iff_left,hi,↓reduceIte,he]
    cases post.extract a m with
    | nil => rfl
    | cons x t =>
      cases t with
      | nil => rfl
      | cons y t =>
        cases t with
        | nil => rfl
        | cons z t =>
          dsimp only
          split
          · split <;> rfl
          · rfl

theorem seed_shift (pre post : List (Seg P)) :
    firstSeedFrom (pre++post) pre.length = (firstSeedFrom post 0).map (pre.length+·) := by
  unfold firstSeedFrom
  simp [Function.comp_def,Nat.add_assoc,win_shift]

def expands (a b : CoreHull P) := match relPos a b with
  | .expansionUp | .expansionDown => true | _ => false

theorem expands_true (a b : CoreHull P) :
    expands a b = true ↔ relPos a b = .expansionUp ∨ relPos a b = .expansionDown := by
  cases h : relPos a b <;> simp [expands,h]

/-- 旧核只留下 CoreHull（固定核和同向 Z 段外缘），不持有旧中心的成员表。 -/
def probeWith (longEnough : Bool) (testZone : CoreHull P → Bool) (budget : Budget.State P)
    (post : List (Seg P)) : Bool :=
  longEnough && budget.isSome && (firstSeedFrom post 0).any fun n =>
    decide (post.length ≤ n+9) && (Center.window? post n post.length).any (fun next => testZone next.zZone)

abbrev probe (longEnough : Bool) (old : CoreHull P) := probeWith longEnough (expands old)

def bank (xs : List (Seg P)) := (xs.map Seg.range).foldl Budget.push (some [])
theorem bank_snoc (xs : List (Seg P)) (v : Seg P) :
    bank (xs++[v]) = Budget.push (bank xs) v.range := by simp [bank,List.foldl_append]

/-- 精确认证当前右开边界；只用脱核前的摘要及从脱核片开始的局部流。 -/
theorem probe_exact (pre post : List (Seg P)) {i s : Nat} (hi : i ≤ pre.length) (old : CoreHull P) :
    probe (decide (s+4 ≤ pre.length)) old
      ((post.map Seg.range).foldl Budget.push (bank (pre.drop i))) post = true ↔
    Eligible (pre++post) i s pre.length old (pre++post).length := by
  have hbd : ((post.map Seg.range).foldl Budget.push (bank (pre.drop i))).isSome =
      blockExtWithin 9 ((pre++post).extract i (pre++post).length) := by
    rw [List.extract_eq_take_drop,List.take_of_length_le (by simp),List.drop_append_of_le_length hi]
    rw [← Budget.budget_native]
    simp [bank,List.foldl_append]
  unfold probe probeWith Eligible
  rw [hbd,seed_shift]
  cases hs : firstSeedFrom post 0 with
  | none => simp
  | some n =>
    simp only [Option.map_some,Option.any_some,Bool.and_eq_true,decide_eq_true_eq,Option.some.injEq,List.length_append]
    constructor
    · rintro ⟨⟨ge,bd⟩,hl,yes⟩
      obtain ⟨next,hw,hex⟩ := (Option.any_eq_true _ _).mp yes
      exact ⟨ge,pre.length+n,bump pre.length next,rfl,by rw [win_shift,hw]; rfl,by omega,(expands_true _ _).mp hex,bd⟩
    · rintro ⟨ge,_,out,rfl,hw,hl,ex,bd⟩
      rw [win_shift] at hw
      obtain ⟨next,hn,rfl⟩ := Option.map_eq_some_iff.mp hw
      exact ⟨⟨ge,bd⟩,by omega,(Option.any_eq_true _ _).mpr ⟨next,hn,(expands_true _ _).mpr ex⟩⟩

/-- 逐片状态。post 从脱核片本身算起；首次确认或确定无望即停。 -/
structure Cursor (P : Type) [LinearOrder P] where
  i : Nat
  b : Nat
  longEnough : Bool
  testZone : CoreHull P → Bool
  bank : Budget.State P
  post : List (Seg P)

inductive Reply (P : Type) [LinearOrder P] where
  | wait (next : Cursor P)
  | publish (left right : Nat)
  | never

def advance (st : Cursor P) (v : Seg P) : Cursor P :=
  {st with post := st.post++[v], bank := Budget.push st.bank v.range}
def reply (st : Cursor P) : Reply P :=
  if probeWith st.longEnough st.testZone st.bank st.post then .publish st.i (st.b+st.post.length)
  else if !st.longEnough || st.bank.isNone || 10 ≤ st.post.length then .never else .wait st
def accept (st : Cursor P) (v : Seg P) := reply (advance st v)

/-- 证明用的历史读回。实际运行不带 pre；脱核片到来时，post 为空，先送入该片。 -/
def checkpoint (pre post : List (Seg P)) (i s : Nat) (old : CoreHull P) : Cursor P :=
  ⟨i,pre.length,decide (s+4 ≤ pre.length),expands old,
   (post.map Seg.range).foldl Budget.push (bank (pre.drop i)),post⟩

theorem advance_checkpoint (pre post : List (Seg P)) (i s : Nat) (old : CoreHull P) (v : Seg P) :
    advance (checkpoint pre post i s old) v = checkpoint pre (post++[v]) i s old := by
  simp [advance,checkpoint,List.foldl_append]

theorem publish_iff (pre post : List (Seg P)) {i s : Nat} (hi : i ≤ pre.length) (old : CoreHull P) :
    reply (checkpoint pre post i s old) = .publish i (pre++post).length ↔
    Eligible (pre++post) i s pre.length old (pre++post).length := by
  rw [← probe_exact _ _ hi]
  unfold reply checkpoint
  split
  · simp_all
  · split <;> simp_all

/-- 排除十片之后的任何新候选；这十片从首个脱核子片计，不是十个原拍。 -/
theorem deadline (zz : Zigzag P) {i s b m : Nat} {old : CoreHull P}
    (e : Eligible zz.toAltSeq.items i s b old m) : b+3 ≤ m ∧ m ≤ b+10 := by
  obtain ⟨_,n,next,hs,hw,hl,_,_⟩ := e
  have hn := zigzag_firstSeedFrom_le_succ zz hs
  have hm := (window?_info hw).2.2.1
  rcases hn with h|h <;> omega

/-- .never 后，从同一起点永久没有更晚的合格边界。已发与否由按时顺序读取保证。 -/
theorem never_later (pre post : List (Seg P)) {i s : Nat} (hi : i ≤ pre.length)
    (old : CoreHull P) (stop : reply (checkpoint pre post i s old) = .never)
    (more : List (Seg P)) (zz : Zigzag P) (hx : zz.toAltSeq.items = pre++post++more)
    {m : Nat} (later : (pre++post).length < m) :
    ¬ Eligible zz.toAltSeq.items i s pre.length old m := by
  intro e
  have bounds := deadline zz e
  obtain ⟨ge,_,next,_,hw,_,_,ok⟩ := e
  have mlen := (window?_info hw).2.2.2.1
  rw [hx] at ok mlen
  unfold reply checkpoint at stop
  dsimp only at stop
  split at stop
  · contradiction
  · split at stop
    · rename_i dead
      simp only [Bool.or_eq_true, Bool.not_eq_true',decide_eq_false_iff_not,Option.isNone_iff_eq_none,
        decide_eq_true_eq] at dead
      rcases dead with (short | bankBad) | late
      · contradiction
      · have b1 := Budget.budget_native (pre.drop i++post)
        simp only [List.map_append,List.foldl_append] at b1
        change ((post.map Seg.range).foldl Budget.push (bank (pre.drop i))).isSome = _ at b1
        rw [bankBad] at b1
        have pr : pre.drop i ++ post <+: ((pre++post)++more).extract i m := by
          have p := ChanLab.Tower.extract_prefix_of_le (List.prefix_append (pre++post) more) (i := i) later.le
          rw [List.extract_eq_take_drop,List.take_of_length_le (by simp),List.drop_append_of_le_length hi] at p
          exact p
        rw [ChanLab.Tower.blockExtWithin_false_of_prefix pr b1.symm] at ok
        contradiction
      · simp only [List.length_append] at later; omega
    · contradiction

end AfterBreak
