from pathlib import Path
p=Path(__file__).with_name('Fm21Witnesses.lean')
s=p.read_text()
marker='def soleSegment'
block='''private def flat : Seg Nat :=
  Seg.ofBounds .up ⟨0,1,by decide⟩ ⟨0,1,by decide⟩ 0 1 (by decide) (by decide)

/-- 任给进位界，固定的自由延伸规则都在同值域的长段列上违反该界。 -/
theorem free_extension_no_uniform_bound (bound : Nat) : ¬ CarryBoundedProp freeExtension bound := by
  intro hb
  let xs := flat :: flat :: flat :: List.replicate (bound+1) flat
  have hl : xs.length = 3 + (bound+1) := by simp [xs]; omega
  have seed : CanSeedCenter xs 0 = true := rfl
  have hr : freeExtension.rank 0 xs [] 0 xs.length = some xs.length := by
    have h3 : 3 ≤ xs.length := by omega
    simp [freeExtension, h3, seed]
  have hm := ranked_mem freeExtension (by omega : 0 < xs.length) (Nat.le_refl _) hr
  have hall := List.all_eq_true.mp (hb 0 xs [] 0) (xs.length,xs.length) hm
  have hx : xs.extract 0 xs.length = xs := by simp [List.extract_eq_drop_take]
  have he := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hall).2 0
    (List.mem_range.mpr (by simpa [hx] using (show 0 < xs.length by omega)))
  have run : extRun xs 0 = xs.length := by
    simp [extRun, xs, flat, Center.seedBounds, Chan.Defs.Order.overlaps, List.takeWhile_replicate]
    omega
  simp [hx, run] at he
  omega

'''
s=s.replace(marker,block+marker)
p.write_text(s)
