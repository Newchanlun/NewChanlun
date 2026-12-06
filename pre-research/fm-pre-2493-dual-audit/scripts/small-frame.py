from pathlib import Path
import re
t=Path('research/Dual2493/PartB1DivFrame.lean').read_text()
a=t[t.index('section FrameIff'):t.index('/-- **B.1 定理二')]
a+='\nend CoarsenAndStageEndpoints\n'+t[t.index('section HistoryBoundAndDivFrame'):t.index('section AuditWitnesses')]
a=a.replace('.dualTrack','.firstSegment').replace('CoarseDirPolicy.firstSegment.dirOf (xs[i]\'hi) (xs[j - 1]\'hj1)','CoarseDirPolicy.firstSegment.dirOf (xs[i]\'hi)').replace('rw [hz, ha]','rw [ha]')
a=a.replace('  exact ⟨segToDirectedEndpoints xs[i.val], hi.1, hi.2.1, hi.2.2.1, hi.2.2.2⟩','''  let s := xs[i.val]
  have mm := (bounds_eq_some_iff hi.1).mp hi.2.1
  have en : s.entry ∈ samples h s.source := (mem_samples_iff hi.1 _).mpr
    ⟨s.source.first, le_rfl, s.source.ordered, hi.2.2.1⟩
  have ex : s.exit ∈ samples h s.source := (mem_samples_iff hi.1 _).mpr
    ⟨s.source.last, s.source.ordered, le_rfl, hi.2.2.2⟩
  have hd : match s.priceDir with | .up => s.entry ≤ s.exit | .down => s.exit ≤ s.entry := by
    unfold Seg.priceDir
    by_cases h1 : s.entry < s.exit
    · simp [h1, le_of_lt h1]
    · by_cases h2 : s.exit < s.entry
      · simp [h1,h2,le_of_lt h2]
      · have he : s.entry = s.exit := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
        cases s.dir <;> simp [he]
  let p : DirectedEndpoints s := ⟨s.entry,s.exit,⟨mm.1.2 _ en,mm.2.2 _ en⟩,
      ⟨mm.1.2 _ ex,mm.2.2 _ ex⟩,⟨rfl,rfl⟩,hd⟩
  exact ⟨p, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2⟩''')
a=re.sub(r'/--.*?-/','',a,flags=re.S)
a=a.replace('coarsen_dualTrack_endpoints','coarsen_first_endpoints')
Path('small/AuditSmallFrame.lean').write_text("""import Chan.Defs.Dynamics.Divergence
namespace AuditSmallFrame
open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Center
open Chan.Defs.Level Chan.Defs.Signal Chan.Defs.Dynamics DivGeometry
universe u
"""+a+'\n#print axioms tower_allStages_divFrame_exists\nend AuditSmallFrame\n')
