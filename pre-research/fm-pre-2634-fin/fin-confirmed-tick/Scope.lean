module
public import Terminal
namespace FrozenReach
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center Chan.Defs.Signal Chan.Defs.Dynamics
open ChanLab.Signal ChanLab.Tower Chan.Proofs.CanonicalTower
@[expose] public section
variable {P : Type} [LinearOrder P] {xs : List (Seg P)}

/-- 唯一占优行走在最后一个切点穷尽合法候选。past 保留真实反向前史。 -/
theorem endOfWalk {past : List Nat} {i : Nat} {js : List Nat} (w : Walk R 0 xs past i js) :
    ∃ hist, R.ends 0 xs hist ((i::js).getLast (by simp))=[] := by
  induction w with
  | stop done => exact ⟨_,done⟩
  | step _ _ ih => exact ih

/-- 认证器的中枢恰为逐完成块的中枢表接上最终未切尾部的贪心中枢。 -/
theorem decomposition {marks : List Nat} {l : StageLedger R 0 xs marks}
    (ok : certifyStage .maxExt R 0 0 xs marks=some l) :
    l.centers=l.completed.flatMap Finished.centers ++
      greedyCenters .maxExt xs (marks.getLast l.validMarks.1) xs.length := by
  unfold certifyStage at ok; split at ok
  · split at ok
    · split at ok
      · cases Option.some.inj ok; rfl
      · contradiction
    · contradiction
  · contradiction

theorem postCut {marks : List Nat} (l : StageLedger R 0 xs marks) (since : Nat)
    (recent : marks.getLast l.validMarks.1≤since) :
    (l.completed.flatMap Finished.centers).filter (fun z => decide (since≤z.start))=[] := by
  apply List.filter_eq_nil_iff.mpr
  intro z hz
  obtain ⟨b,hb,hz⟩ := List.mem_flatMap.mp hz
  have pair : (b.first,b.stop) ∈ marks.zip marks.tail := l.aligned ▸ List.mem_map_of_mem hb
  have q := zip_tail_le_getLast l.validMarks.1 l.validMarks.2.1 pair
  have stop := (b.inside z hz).2.1
  have sz : z.start < z.stop := by simp [Center.stop,Center.cover]
  simp; omega

/-- 任意默认规范零层：只要所有已完成段都有后一原拍，任意 since 的同域账至多一枢。 -/
theorem canonicalScope {ys : List (Seg ℚ)} {d : Decomposition ℚ} (n since : Nat)
    (ok : decompAtDepth0? .maxExt R 0 ys=some d)
    (seen : ∀ s ∈ ys, s.source.last+1<n) : (DivGeometry.sameScope d since n).length≤1 := by
  let row := walkRow R 0 ys [] 0
  let ms := 0::row
  have walk := walkRow_walk R 0 ys carry_det [] 0
  obtain ⟨hist,done⟩ := endOfWalk walk
  cases hl : certifyStage .maxExt R 0 0 ys ms with
  | none =>
    simp [decompAtDepth0?,ms,row,hl] at ok
  | some l =>
    have dg : d=⟨0,R,ys,ms,l,fun i => ys[i]?.map Seg.dir,fun _ _ => rfl⟩ := by
      unfold decompAtDepth0? at ok; dsimp only at ok
      dsimp only [ms,row] at hl
      rw [hl] at ok; exact (Option.some.inj ok).symm
    subst d
    let last := ms.getLast l.validMarks.1
    have small : (greedyCenters .maxExt ys last ys.length).length≤1 := terminalLedger done
    unfold DivGeometry.sameScope
    dsimp only
    split
    · simp
    · rename_i clear
      have latest : last ≤ since := by
        by_contra! after
        have mem := List.getLast_mem l.validMarks.1
        have endLe := l.validMarks.2.2 last mem
        have idx : last-1 < ys.length := by omega
        have cell := List.getElem?_eq_getElem idx
        have late := seen ys[last-1] (List.getElem_mem idx)
        have hit : ms.any (fun j => since<j && ys[j-1]?.any (fun s => s.source.last+1<n))=true := by
          apply List.any_eq_true.mpr
          exact ⟨last,mem,by simp [after,cell,late]⟩
        exact clear hit
      rw [decomposition hl,List.filter_append,postCut l since latest,List.nil_append]
      exact (List.length_filter_le ..).trans small

end
end FrozenReach
