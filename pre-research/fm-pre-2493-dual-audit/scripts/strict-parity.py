from pathlib import Path
t=Path('small/AuditSmallParity.lean').read_text().replace('ChanTest.Fm10bParity','AuditStrictParity').replace('.firstSegment','.dualTrack')
a=t.index('theorem CutRow.dir_first'); b=t.index('private theorem upperGet',a)
t=t[:a]+'''private theorem containsFirst (a : Bar P) (bs : List (Bar P)) :
    (hullInterval a bs).lo ≤ a.lo ∧ a.hi ≤ (hullInterval a bs).hi := by
  induction bs generalizing a with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons b bs ih =>
    let c : Bar P := ⟨min a.lo b.lo,max a.hi b.hi, le_trans (min_le_left _ _) (le_trans a.ordered (le_max_left _ _))⟩
    have h := ih c
    exact ⟨le_trans h.1 (min_le_left _ _),le_trans (le_max_left _ _) h.2⟩

def StrictFirst (r : CutRow xs m) : Prop := ∀ i, (r.first i).range.lo < (r.first i).range.hi

theorem CutRow.dir_first (r : CutRow xs m) (he : HullAtEnds r) (hn : StrictFirst r) (i : Fin m) :
    (r.upper i).dir = (r.first i).dir := by
  have hi := r.strict i i.isLt
  have hj := r.bounded (i+1) (by omega)
  obtain ⟨tail,ht⟩ := firstExtract (xs := xs) hi hj
  have hc := r.coarsened i
  rw [BlockRule.coarsen, ite_eq_left ⟨hi,hj⟩,ht] at hc
  have hbar := congrArg Seg.range (Option.some.inj hc)
  change hullInterval (r.first i).range (tail.map Seg.range) = (r.upper i).range at hbar
  have hb := containsFirst (r.first i).range (tail.map Seg.range)
  rw [hbar] at hb
  have hs := (he i).1
  have hlt := hn i
  cases hu : (r.upper i).dir <;> cases hf : (r.first i).dir <;> try rfl
  all_goals simp only [Seg.zigStart,hu,hf] at hs
  · exact False.elim ((not_le.mpr hlt) (hs ▸ hb.1))
  · exact False.elim ((not_le.mpr hlt) (hs ▸ hb.2))

'''+t[b:]
t=t.replace('theorem O1 (r : CutRow xs m) (ha : Alternating xs) :','theorem O1 (r : CutRow xs m) (ha : Alternating xs) (he : HullAtEnds r) (hn : StrictFirst r) :')
t=t.replace('rw [r.dir_first, r.dir_first,','rw [r.dir_first he hn, r.dir_first he hn,').replace('rw [r.dir_first, r.dir_first]','rw [r.dir_first he hn, r.dir_first he hn]')
t=t.replace('(ho : OddNonfinal r) (he : HullAtEnds r)', '(ho : OddNonfinal r) (he : HullAtEnds r) (hn : StrictFirst r)').replace('(O1 r ha).mpr','(O1 r ha he hn).mpr').replace('(O5 r ha hj ho he)','(O5 r ha hj ho he hn)')
t=t.replace('have hn := h i hi','have hpair := h i hi').replace(' at hn\n',' at hpair\n').replace('simp [hz] at hd\n      exact hn hd.symm','simp [hz] at hd\n      exact hpair hd.symm')
t=t.replace('have he : r.cut i +','have hindex : r.cut i +').replace('[CutRow.first, he]', '[CutRow.first, hindex]')
import re
t=re.sub(r'/--.*?-/\s*','',t,flags=re.S)
Path('research/AuditStrictParity.lean').write_text(t)
