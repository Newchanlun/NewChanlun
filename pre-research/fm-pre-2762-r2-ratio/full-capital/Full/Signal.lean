import X46.Account
namespace Cap
set_option maxHeartbeats 3500000
open X46 Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Exec R2.TopCase

/-- 深度 0 原线段及其结束方式；与操作级别（深度 1）分开。 -/
structure Leg where
  up : Bool
  t0 : Nat
  t1 : Nat
  start : Int
  stop : Int
  hi : Int
  ended : Bool
  noGap : Bool
  deriving DecidableEq, Repr

/-- 既取实际 trace 的 endedBy，又逐号核它是同拍送入塔的同一底层段。 -/
def legs (s : Snapshot Int) : List (Option Leg) := s.segs.zipIdx.map fun (raw,i) => do
  let base ← s.base.items[i]?
  let z := raw.toSeg
  guard (base == z)
  return ⟨z.dir == .up,z.source.first,z.source.last,z.entry,z.exit,z.range.hi,
    raw.endedBy.isSome,raw.endedBy == some .noGap⟩

structure Fx where
  rd : Reading
  ls : List (Option Leg)
  cuts : List Nat

def fromSnap (s : Snapshot Int) : Fx :=
  let t := tryTower (cfg rS).rule (cfg rS).dir s.base s.cuts
  let cuts := match t with
    | none => []
    | some tower => match Chan.Defs.Signal.Decomposition.ofTowerStage? tower 1 (cert 0) with
      | none => []
      | some d => (List.range (d.steps.length+1)).filter (Chan.Defs.Signal.isThirdBuy d)
  ⟨(render t).1,legs s,cuts⟩
def read (s : M.State) := fromSnap (M.read s)

theorem trueRead (h : H) : (read (M.run h)).rd = readAt 0 h := by
  exact congrArg Prod.fst (at_prefix h)
theorem trueLower (h : H) : (read (M.run h)).ls = legs (batchSnapshot (cfg rS) h) := by
  change legs (M.eval h) = _
  rw [execMachine_refines (cfg rS) h]

structure Tag where
  index : Nat
  prev : Leg
  downStart : Nat
  downPrice : Int
  deriving Repr, DecidableEq

/-- 买在下行末段仍开放、前一上涨段已终结时，锁定上沿与这一次下行的起点。
若买时没有这样的几何，则本解释无 (a) 信号，仍保留新枢出口。 -/
def anchor (f : Fx) : Option Tag := do
  guard (2 ≤ f.ls.length)
  let i := f.ls.length - 1
  let prev ← (f.ls[i-1]?).join
  let down ← (f.ls[i]?).join
  guard (prev.up && prev.ended && !down.up && !down.ended && prev.t1 == down.t0 && prev.stop == down.start)
  return ⟨i,prev,down.t0,down.start⟩

def nextUp (f : Fx) (tag : Tag) : Option Leg := do
  let p ← (f.ls[tag.index-1]?).join
  let d ← (f.ls[tag.index]?).join
  let u ← (f.ls[tag.index+1]?).join
  guard (p == tag.prev && !d.up && d.ended && d.t0 == tag.downStart &&
     d.start == tag.downPrice && u.up && d.t1 == u.t0 && d.stop == u.start)
  return u

/-- 只在原下行及紧邻向上皆于当前快照真实终结时，比较整段最高值。 -/
def lowerFail (f : Fx) (tag : Option Tag) : Bool := (do
  let a ← tag
  let u ← nextUp f a
  return u.ended && u.hi ≤ a.prev.hi).getD false

/-- 原文还提背驰、盘背。若附加判定必须等指定的下一上涨段终结，
则在本例它可以同拍成立，却不可能提前；这不构造力度数值。 -/
theorem noEarlier {F : Type} (extra done known : F → Bool) (pre tail : List F) (hit : F)
    (need : ∀ f, extra f = true → done f = true)
    (waiting : ∀ f ∈ pre, done f = false) (notYet : ∀ f ∈ pre, known f = false)
    (now : known hit = true) :
    earliest (fun f => extra f || known f) (pre++hit::tail) = some hit := by
  rw [first_exit_union extra known pre tail hit notYet now]
  have : earliest extra pre = none := by
    apply List.find?_eq_none.mpr
    intro f hf e
    have he := need f e
    rw [waiting f hf] at he
    contradiction
  rw [this]
#print axioms noEarlier
end Cap
