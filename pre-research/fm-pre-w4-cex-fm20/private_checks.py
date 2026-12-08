from pathlib import Path
d=Path(__file__).resolve().parent
pub={'Chan.Proofs.InterfaceLaws':'''mapSeg_seedBounds dualSeg_seedBounds centerMapEmb_start centerMapEmb_core centerMapEmb_cover centerMapEmb_stop dual_start dual_core dual_cover dual_stop window?_mapEmb window?_dual zSegs_mapEmb zSegs_dual zZone_mapEmb zZone_dual thirdShapeAt_mapEmb thirdShapeAt_dual firstShapeIndex?_mapEmb firstShapeIndex?_dual thirdAt_mapEmb thirdAt_dual departureIndex?_mapEmb departureIndex?_dual canSeedCenter_of_window3 departureIndex?_up_at_stop departureIndex?_down_at_stop departureIndex?_orElse_comm mapBarEmb_overlaps dualBar_overlaps''','Chan.Proofs.CleanSplit':'canSeedCenter_mapEmb canSeedCenter_dual','Chan.Audit.Separation.CenterChoice':'geom_spec geom_loc firstShapeCases F0_spec first_implies_geom B1 B2 coreBounds_of_mem geom_back away_disjoint S3_F0','Chan.Proofs.CanonicalTower':'win_fields','Chan.Proofs.AltBasics':'altSeq_dir_eq_iff_parity zigzag_thirdEvent_iff dualSeg_dualSeg seg_mapEmb_dualSeg','Chan.Proofs.SymmetryBasics':'embDual embUndual','Array':'getEvenElems'}
pri={'Fm10bExpandBranch':'window_start_stop thirdAt_bounds','DirectionReadersStructure':'dualCenter_extendsWith','SecondPointCandidatesMirror':'dualCenter_extendsWith','RhythmBlindDraft':'shapeOf thirdAtDisjoint','SameLevelSearchLead':'window3_isSome_iff_canSeed','CanonicalTowerBase':'window_start'}
txt=['module','import Chan.Audit.Separation.CenterChoice','import Chan.Proofs.AltBasics','import Chan.Proofs.CleanSplitBase']
for m in pri:txt.append('import all Chan.Proofs.'+m)
for m,ns in pub.items():
 for n in ns.split():txt.append('#check '+m+'.'+n)
for m,ns in pri.items():
 for n in ns.split():
  pre='Chan.Proofs.'+m
  ns2=pre.replace('CanonicalTowerBase','CanonicalTower')
  txt.append('#check '+ns2+'.'+n)
(d/'Names.lean').write_text('\n'.join(txt)+'\n')
