import Family
open QSC QCert Chan.Defs.Base Chan.Defs.Path ChanLab.Base ChanLab.Fin.Xidx
open Multi.Fast
namespace Multi.Permit
set_option maxRecDepth 150000
set_option maxHeartbeats 0
attribute [local irreducible] piv
theorem realWord {v : Tape} (h : Domain v) : Logged.log = word v ∧ some piv = keys v :=
  (Prog.verify_iff _ _ _ _).mp h.2.2
theorem signedPens {v : Tape} (h : Domain v) :
    (pens (times.map v)).map nativeRow = (links piv).map QCert.row := by
  have run := (realWord h).2.symm
  have rp : Prog.run (orc v) (penQ Cases.pol oldPenRule times) = some (links piv) := by
    simp only [penQ,Prog.run_bind,Prog.run_pure]
    change (keys v).map links = _
    rw [run]; rfl
  have ok := rows_correct (pen_correct (SectorTree.pointBar v) Cases.pol oldPenRule .preferEarlier times rp)
  have bars : (times.map v).map point = times.map (SectorTree.pointBar v) := by rw [List.map_map]; rfl
  rw [pens,bars]; exact ok.symm
def basePens := parsePens oldPenRule (klineNormalize Cases.pol (times.map (SectorTree.pointBar iA)))
private theorem countA : basePens.length = 56 := by decide +kernel
theorem linkCount : (links piv).length=56 := by
  have e := congrArg List.length (signedPens case1Gate.1)
  simp only [List.length_map] at e
  have bars : (times.map p₁).map point = (times.map (SectorTree.pointBar iA)).map (mapBarEmb emb) := by
    simp only [List.map_map]
    apply List.map_congr_left; intro i _
    change point (p₁ i) = _
    rw [←mixA i]; rfl
  rw [←e,pens,bars,parsePens_klineNormalize_mapEmb,List.length_map]
  exact countA
theorem penCount {v : Tape} (h : Domain v) : (pens (times.map v)).length=56 := by
  have p := congrArg List.length (signedPens h)
  simpa only [List.length_map,linkCount] using p
end Multi.Permit
