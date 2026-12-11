import FeedbackCoordinates
import FeedbackClock
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower ChanLab.Tower ChanLab.Signal
open R2.Directional R2.StreamDepth
namespace R2.Feedback
variable {P : Type _} [LinearOrder P]

/-- 这是当前层已经到达但尚未发布的段位置范围；最后一个已发布端点在左，当前输入边界在右。 -/
def activeLocal (p : CenterPolicy) (k : Nat) (s : Stage P) : Nat × Nat :=
    ((localEnds p k s).getLastD 0,s.items.length)
def activeRaw (p : CenterPolicy) (k : Nat) (s : Stage P) : Nat × Nat :=
    let (a,b) := activeLocal p k s
    (indexAt s a,indexAt s b)

theorem active_exact (p : CenterPolicy) (k : Nat) (s : Stage P) :
    activeLocal p k s = ((confirmedRow (carryNineRule CarryNineParams.default) k s.items).getLastD 0,s.items.length) ∧
    activeRaw p k s = (indexAt s ((confirmedRow (carryNineRule CarryNineParams.default) k s.items).getLastD 0),
      indexAt s s.items.length) := by
  simp only [activeRaw,activeLocal,(shape p k s).2.2,true_and]

theorem feed_end (p : CenterPolicy) (k : Nat) {s u : Stage P} {n : Nat} (g : Good n s)
    (e : feed p k s=some u) :
    u.raw = project s (0 :: localEnds p k s) ∧
    u.raw.getLastD 0 = (activeRaw p k s).1 := by
  have sh := shape p k s
  cases eq : localEnds p k s with
  | nil => simp [feed,eq,project,Stage.ascend] at e
  | cons j js =>
    rw [eq] at sh
    obtain ⟨_,_,h,_,_⟩ := ascend_chain .firstSegment g sh.1 sh.2.1
    simp only [feed,eq,project,h,Option.map_some,Option.some.injEq] at e
    subst u
    refine ⟨rfl,?_⟩
    change ((0 :: j :: js).map (indexAt s)).getLastD 0 = indexAt s ((localEnds p k s).getLastD 0)
    rw [eq,List.map_cons,List.getLastD_cons,List.map_cons,List.getLastD_cons,List.getLastD_cons]
    cases js using List.reverseRecOn with
    | nil => rfl
    | append_singleton l x _ => simp

/-- 时间单位由外部时间戳指定。相同绝对端点在固定时间映射下给出相同区间与时长。 -/
def elapsed (τ : Nat → Nat) (m : Marked) :=
  (τ m.oldFirst,τ m.oldStop,τ m.oldStop - τ m.oldFirst,
    m.parts.map fun q => (τ q.first,τ q.stop,τ q.stop - τ q.first,
      q.centers.map (fun (a,b)=>(τ a,τ b,τ b - τ a)),q.tag))
theorem durations (p : CenterPolicy) (d : Nat) {a b : AltSeq P} {u : Stage P} (pre : a.items <+: b.items)
    (ran : travel p 0 (Stage.bottom a) d=some u) (τ : Nat → Nat) :
    ∃ v, travel p 0 (Stage.bottom b) d = some v ∧
      (absolute p d u).map (Option.map (elapsed τ)) <+: (absolute p d v).map (Option.map (elapsed τ)) := by
  obtain ⟨v,e,_,_,hp⟩ := retained p d pre ran
  exact ⟨v,e,map_prefix hp (fun _ _=>rfl)⟩

theorem tickHistory (p : CenterPolicy) (d : Nat) {h h' : List ℚ} (ext : h <+: h') {s : Stage ℚ}
    (read : travel p 0 (Stage.bottom (closedTicks h)) d = some s) :
    ∃ t, travel p 0 (Stage.bottom (closedTicks h')) d = some t ∧ s.items <+: t.items ∧
      s.raw <+: t.raw ∧ absolute p d s <+: absolute p d t :=
  retained p d (closedMono ext) read
#print axioms feed_end
#print axioms durations
#print axioms tickHistory
end R2.Feedback
