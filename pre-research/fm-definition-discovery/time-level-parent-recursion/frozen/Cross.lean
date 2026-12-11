import Quotient
import ChanLab.Proved.Tower.Prefix
import Chan.Proofs.InterfaceLaws
import Chan.Proofs.CanonicalTowerExistence
import Mathlib.Algebra.Order.Field.Rat

namespace Cross
open Causal
open Chan.Defs.Alt Chan.Defs.Level ChanLab.Tower
abbrev Q := ℚ

/-- 三个输入字段都是已发布行投影，未成熟时也有；不伪造暖机的三窗信息。 -/
structure Piece where
  d : Causal.Dir
  a : Mark Q
  b : Mark Q
  deriving DecidableEq, Repr
def piece (r : Row Q) : Piece := ⟨r.d,r.c,r.x⟩

/-- 只映射真实端点和真实源拍。无时间/方向合法性时不生成 Seg。 -/
def toSeg? (p : Piece) : Option (Seg Q) :=
  let a := p.a.price; let b := p.b.price
  if h : p.a.tick < p.b.tick then
    if (match p.d with | .up => decide (a < b) | .down => decide (b < a)) then
      some (Seg.ofBounds (if p.d == .up then .up else .down)
        ⟨min a b,max a b,(min_le_left _ _).trans (le_max_left _ _)⟩ ⟨p.a.tick,p.b.tick,h.le⟩ a b
        ⟨min_le_left _ _,le_max_left _ _⟩ ⟨min_le_right _ _,le_max_right _ _⟩)
    else none
  else none

structure Tape where
  clock : Nat
  corners : Corners Q
  closed : List Piece

/-- 共同原始四拍 8,4,8,4：拍2确认0→1；拍3确认1→2；2→3尚未发布。 -/
def initial : Tape :=
  ⟨4, ⟨.down,⟨8,0⟩,⟨4,1⟩,⟨8,2⟩,⟨4,3⟩⟩,
    [⟨.down,⟨8,0⟩,⟨4,1⟩⟩,⟨.up,⟨4,1⟩,⟨8,2⟩⟩]⟩

def push (t : Tape) (q : Q) : Tape :=
  let (ev,s) := rawStep t.corners ⟨q,t.clock⟩
  ⟨t.clock+1,s,t.closed ++ (ev.map piece).toList⟩
def feed (t : Tape) (qs : List Q) := qs.foldl push t

/-- 从逐拍发行词而非当前端点快照派生桥的输入。 -/
theorem feed_is_stream (t : Tape) (qs : List Q) :
    (feed t qs).closed = t.closed ++ (rawObs t.clock t.corners qs).filterMap (Option.map piece) := by
  induction qs generalizing t with
  | nil => simp [feed,rawObs]
  | cons q qs ih =>
    change (feed (push t q) qs).closed = _
    rw [ih]; simp only [push,rawObs]
    cases h : rawStep t.corners ⟨q,t.clock⟩ with
    | mk ev s => cases ev <;> simp [List.append_assoc]

abbrev rule := carryNineRule CarryNineParams.default
def alt? (t : Tape) : Option (AltSeq Q) := do
  let xs ← t.closed.mapM toSeg?
  if h : xs.IsChain (fun a b => a.dir ≠ b.dir) then some ⟨xs,h⟩ else none

structure Block where
  i : Nat
  j : Nat
  up : Bool
  left : Nat
  right : Nat
  lo : Q
  hi : Q
  entry : Q
  exit : Q
  deriving DecidableEq, Repr

def block (ij : Nat × Nat) (s : Seg Q) : Block :=
  ⟨ij.1,ij.2,s.dir == .up,s.source.first,s.source.last,s.range.lo,s.range.hi,s.entry,s.exit⟩

/-- 原生已确认塔的一步。Stage.bottom 的 raw 是子片边界，不是逐笔时钟。 -/
def book (t : Tape) : Option (List Block) := do
  let xs ← alt? t
  let cs := confirmedRow rule 0 xs.items
  if cs.isEmpty then return []
  let (cuts,coarse) ← (Stage.bottom xs).ascend .firstSegment (0::cs)
  let pairs := cuts.zip cuts.tail
  if pairs.length != coarse.items.length then none else return pairs.zipWith block coarse.items

/-- 只报追加项；若旧行并非新行前缀则拒读，不能把改写误报作新增。 -/
def delta (old new : Tape) : Option (List Block) := do
  let before ← book old
  let after ← book new
  if before.isPrefixOf after then some (after.drop before.length) else none

theorem stable_cuts {xs ys : List (Seg Q)} (hp : xs <+: ys) :
    confirmedRow rule 0 xs <+: confirmedRow rule 0 ys :=
  confirmedRow_mono (Chan.Proofs.InterfaceLaws.carryNine_interfaceLaws _)
    Chan.Proofs.CanonicalTower.carry_det 0 hp

/-- 先完成共有九片块；其后唯一不同的原始报价在拍12。 -/
def tailQuotes (v : Q) : List Q := [8,4,8,4,8,4,8,1,v,2,5,2,5,2,5]
def rawQuotes (v : Q) := [8,4,8,4] ++ tailQuotes v
def history (v : Q) := feed initial (tailQuotes v)
def A := history 5
def B := history 3
def first : Block := ⟨0,9,false,0,9,4,8,8,4⟩
def aNext : Block := ⟨9,18,true,9,18,1,8,4,5⟩
def bNext : Block := ⟨9,19,true,9,19,1,8,4,2⟩

set_option maxRecDepth 120000
set_option maxHeartbeats 8000000
theorem tapes_admissible :
    ((rawQuotes 5 ++ [2,5]).all (fun p => decide (0 < p))) = true ∧
    ((rawQuotes 3 ++ [2,5]).all (fun p => decide (0 < p))) = true ∧
    (rawQuotes 5).set 12 3 = rawQuotes 3 := by decide +kernel

private instance decAlt (s : Corners Q) : Decidable (Alternates s) := by
  cases s with | mk d a b c x => cases d <;> unfold Alternates <;> infer_instance

theorem same_clock_state :
  A.clock = 19 ∧ B.clock = 19 ∧ A.closed.length = 17 ∧ B.closed.length = 17 ∧
  pack A.corners = ⟨.up,⟨2,17⟩,⟨5,18⟩,5,2⟩ ∧ pack A.corners = pack B.corners ∧
  Alternates A.corners ∧ Alternates B.corners := by
  decide +kernel

theorem all_lower (qs : List Q) : rawObs A.clock A.corners qs = rawObs B.clock B.corners qs := by
  obtain ⟨ha,hb,_,_,_,eq,aa,bb⟩ := same_clock_state
  rw [ha,hb]
  exact (raw_quotient _ _ _ aa bb).mpr eq qs

def hypothesisRead (v : Q) := Id.run do
  let t := history v
  let t1 := push t 2
  let t2 := push t1 5
  return (book t,delta t t1,delta t1 t2)
theorem upper_A : hypothesisRead 5 = (some [first],some [aNext],some []) := by decide +kernel
theorem upper_B : hypothesisRead 3 = (some [first],some [],some [bNext]) := by decide +kernel

/-- 堆在最后一个已确认切点之外的已发子片，共同粗化成什么？不把它计作已发上层块。 -/
def pending (t : Tape) : Option Block := do
  let s ← alt? t
  let i := 9 -- 此固定边界由 upper_A、upper_B 的共同旧账本给出。
  let j := s.items.length
  return block (i,j) (← BlockRule.coarsen s.items i j .firstSegment)

def seedRead (t : Tape) := do
  let s ← alt? t
  let i := 9 -- 此固定边界由 upper_A、upper_B 的共同旧账本给出。
  let n ← firstSeedFrom s.items i
  let z ← Chan.Defs.Center.window? s.items n (n+3)
  return (n,z.core.lo,z.core.hi)

def summary (t : Tape) := (t.clock,pack t.corners,book t,pending t,t.closed.length)

theorem equal_extra_summary :
    summary A = summary B ∧ pending A = some ⟨9,17,true,9,17,1,8,4,2⟩ ∧
    seedRead A = some (9,4,5) ∧ seedRead B = some (10,2,3) := by
  have hA : book A = some [first] := congrArg Prod.fst upper_A
  have hB : book B = some [first] := congrArg Prod.fst upper_B
  obtain ⟨n,m,l,r,_,ab,_,_⟩ := same_clock_state
  simp only [summary,n,m,l,r,ab,hA,hB]
  decide +kernel

theorem no_factor : ¬ ∃ f : _ → Option (List Block),
    f (summary A) = delta A (push A 2) ∧ f (summary B) = delta B (push B 2) := by
  rintro ⟨f,ha,hb⟩
  have h : delta A (push A 2) = delta B (push B 2) := ha.symm.trans ((congrArg f equal_extra_summary.1).trans hb)
  have ea : delta A (push A 2) = some [aNext] := congrArg (fun x => x.2.1) upper_A
  have eb : delta B (push B 2) = some [] := congrArg (fun x => x.2.1) upper_B
  rw [ea,eb] at h; contradiction

theorem identical_child_release :
    rawObs 19 A.corners [2] = [some ⟨.up,⟨2,17⟩,⟨5,18⟩,some (2,5)⟩] ∧
    rawObs 19 B.corners [2] = rawObs 19 A.corners [2] ∧
    delta A (push A 5) = some [] ∧ delta B (push B 5) = some [] := by decide +kernel

/-- 把已发转点再送进同一严格反向原语：每个新反向端点只能封前一片，并原样开启下一片。 -/
theorem vertex_replay (s : Corners Q) (z : Mark Q)
    (h : match s.d with | .up => z.price < s.x.price | .down => s.x.price < z.price) :
    (rawStep s z).1.map piece = some ⟨s.d,s.c,s.x⟩ ∧
    (rawStep s z).2.c = s.x ∧ (rawStep s z).2.x = z ∧
    (rawStep s z).2.d = (match s.d with | .up => .down | .down => .up) := by
  cases s with
  | mk d a b c x =>
    cases d <;> change _ < _ at h <;>
      simp_all [rawStep,piece,rawRow,ne_of_lt,ne_of_gt,not_lt_of_gt]

#eval (seedRead A,seedRead B,pending A == pending B)
#print axioms no_factor
#print axioms all_lower
#print axioms vertex_replay
#eval hypothesisRead 5
#eval hypothesisRead 3
end Cross
