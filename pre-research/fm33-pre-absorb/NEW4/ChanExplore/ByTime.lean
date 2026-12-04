import ChanExplore.Stability
import Mathlib.Data.List.Infix

namespace FM33.Stable
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
variable {P : Type _} [LinearOrder P]

/-- 时钟是已经看到的后缀笔数；三个入口门都满足后才可能读到确认。 -/
def segmentBreakIdx (cfg : SegRuleConfig) (d : Dir) (before after : List (Pen P)) :=
  after.inits.findSome? fun xs =>
    (segmentBreak cfg d before xs).map (fun r => (xs.length,r))

theorem idx_project (cfg : SegRuleConfig) (d : Dir) (before after : List (Pen P)) :
    (segmentBreakIdx cfg d before after).map Prod.snd = segmentBreak cfg d before after := by
  unfold segmentBreakIdx
  cases h : after.inits.findSome? _ with
  | none =>
    have hh := List.findSome?_eq_none_iff.mp h after ((List.mem_inits _ _).mpr List.prefix_rfl)
    symm; simpa using hh
  | some pair =>
    obtain ⟨xs,hx,hv⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨ys,rfl⟩ := (List.mem_inits _ _).mp hx
    cases hb : segmentBreak cfg d before xs with
    | none => simp [hb] at hv
    | some r =>
      simp [hb] at hv
      subst pair
      exact (FM33.segmentBreak_append _ _ _ _ ys _ hb).symm
#print axioms idx_project

/-- 同一时刻直接调用原选择器：其中 findSome? 已按块长排序，且先排除构段失败者。 -/
def atTime (cfg : SegRuleConfig) (i : Nat) (xs : List (Pen P)) :=
  (nextSegment cfg i xs).filter (fun s => s.endedBy.isSome)

def nextSegmentByTime (cfg : SegRuleConfig) (i : Nat) (xs : List (Pen P)) :=
  (xs.inits.findSome? (atTime cfg i)).orElse fun _ =>
    (nextSegment cfg i xs).filter (fun s => s.endedBy.isNone)

theorem next_time_persists (cfg : SegRuleConfig) (i : Nat) {xs ys : List (Pen P)}
    (hp : xs <+: ys) {s : Segment P} (hs : s.endedBy.isSome)
    (hx : nextSegmentByTime cfg i xs = some s) : nextSegmentByTime cfg i ys = some s := by
  obtain ⟨z,rfl⟩ := hp
  unfold nextSegmentByTime at hx ⊢
  have pref : xs.inits <+: (xs ++ z).inits := by simp
  cases h : xs.inits.findSome? (atTime cfg i) with
  | some r =>
    simp [h] at hx
    rw [pref.findSome?_eq_some h]; simp [hx]
  | none =>
    simp [h,Option.filter_eq_some_iff] at hx
    simp_all
#print axioms next_time_persists

def walkWith (next : Nat → List (Pen P) → Option (Segment P)) (i : Nat) (xs : List (Pen P)) :
    Nat → List (Segment P)
  | 0 => []
  | f+1 => match next i xs with
    | none => []
    | some s => if s.endedBy.isSome then
        s :: walkWith next (i+(3+s.more.length)) (xs.drop (3+s.more.length)) f else [s]

def segmentTraceByTime (cfg : SegRuleConfig) (pens : List (Pen P)) (start : Nat) :=
  let rest := pens.drop start
  walkWith (nextSegmentByTime cfg) start rest rest.length

def confirmed (ss : List (Segment P)) := ss.filter (fun s => s.endedBy.isSome)

theorem walk_prefix (next : Nat → List (Pen P) → Option (Segment P))
    (keep : ∀ i {xs ys : List (Pen P)}, xs <+: ys → ∀ {s : Segment P},
      s.endedBy.isSome → next i xs = some s → next i ys = some s)
    (i f g : Nat) {xs ys : List (Pen P)} (hp : xs <+: ys) (hfg : f ≤ g) :
    confirmed (walkWith next i xs f) <+: confirmed (walkWith next i ys g) := by
  induction f generalizing i g xs ys with
  | zero => simp [walkWith,confirmed]
  | succ f ih =>
    cases g with
    | zero => omega
    | succ g =>
      cases hx : next i xs with
      | none => simp [walkWith,hx,confirmed]
      | some s =>
        by_cases hs : s.endedBy.isSome = true
        · have hy := keep i hp hs hx
          simpa [walkWith,hx,hy,hs,confirmed] using
            ih (i+(3+s.more.length)) g (hp.drop (3+s.more.length)) (by omega)
        · simp [walkWith,hx,hs,confirmed]
#print axioms walk_prefix

theorem S1 (cfg : SegRuleConfig) (pens : List (Pen P)) (k start : Nat) :
    confirmed (segmentTraceByTime cfg (pens.take k) start) <+:
      confirmed (segmentTraceByTime cfg pens start) := by
  have hp := (List.take_prefix k pens).drop start
  exact walk_prefix _ (next_time_persists cfg) _ _ _ hp hp.length_le
#print axioms S1
end FM33.Stable
