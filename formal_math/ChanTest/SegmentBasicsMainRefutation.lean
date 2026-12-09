module

public import ChanTest.SegmentBasicsWitnesses

@[expose] public section

namespace ChanTest.SegmentBasicsMainRefutation

open Chan.Defs.Base Chan.Proofs.PenBridge ChanTest.SegmentBasicsWitnesses

/-- 手给的 8 笔整数笔列，顶点 `[0, 2, 1, 4, 2, 4, 1, 4, 4]`，末笔 `4 → 4` 零长。 -/
def cand5b : List (Pen Int) := pensFromVertsInt .up [0, 2, 1, 4, 2, 4, 1, 4, 4]

/-- 在整数价格上，仅凭共端链与双向几何而不带严格正宽前提时，
主配置下「`segmentTrace .main pens start` 中任意第 `j` 段 `s` 被确认破坏（`s.endedBy.isSome = true`）当且仅当存在第 `j + 1` 段 `s2` 满足原笔切片首尾相接（`s.firstPen + 3 + s.more.length = s2.firstPen`）且方向相反（`s.a.dir ≠ s2.a.dir`）」不成立（证明中以手给笔列 `cand5b` 在起点 `0` 处给出反例）。 -/
theorem refute_fm33_segmentTrace_main_confirmed_iff_has_successor :
    ¬ (∀ (pens : List (Pen Int)) (start : Nat)
        (_ch : pens.IsChain penLinks) (_hg : ∀ d, penGeometry d pens)
        (j : Nat) (s : Segment Int)
        (_hs : (segmentTrace .main pens start)[j]? = some s),
        s.endedBy.isSome = true ↔
          ∃ s2 : Segment Int,
            (segmentTrace .main pens start)[j + 1]? = some s2 ∧
            s.firstPen + 3 + s.more.length = s2.firstPen ∧
            s.a.dir ≠ s2.a.dir) := by
  intro h
  have hch : cand5b.IsChain penLinks := by
    show cand5b.IsChain (fun p q => p.stop.pivot = q.start.pivot)
    decide +kernel
  have hhg : ∀ d, penGeometry d cand5b := by
    intro d
    unfold penGeometry penFits penNear penFar
    cases d <;> decide +kernel
  have hlen : (segmentTrace .main cand5b 0).length = 1 := by decide +kernel
  have hhead : ((segmentTrace .main cand5b 0).head?.map (·.endedBy.isSome)) = some true := by
    decide +kernel
  cases htr : segmentTrace .main cand5b 0 with
  | nil => simp [htr] at hlen
  | cons s rest =>
    rw [htr] at hlen hhead
    have hrest : rest = [] := by
      cases rest with
      | nil => rfl
      | cons _ _ => simp at hlen
    subst hrest
    simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hhead
    have hs : (segmentTrace .main cand5b 0)[0]? = some s := by simp [htr]
    have hiff := h cand5b 0 hch hhg 0 s hs
    obtain ⟨s2, hs2, _, _⟩ := hiff.mp hhead
    simp [htr] at hs2

end ChanTest.SegmentBasicsMainRefutation
end
