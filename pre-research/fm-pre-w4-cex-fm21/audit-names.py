from pathlib import Path
import re
root=Path('repo/formal_math')
targets={'Chan/Defs/Alt/CutChain.lean':'nested MultiAddress','Chan/Proofs/CanonicalTowerBase.lean':'validDecomp_emptyTower emptyTower_checks emptyTower_unique sameCuts_of_localCanonical levelTower_eq_of_sameCuts localCanonical_exists_unique canonicalUniqueSpec_of_det_minThree min3_of_laws Run run_unique','Chan/Proofs/CutChainBasics.lean':'nested_trans nestedCuts_laminar upper_block_union_of_lower blocksOf_unique_cover multiAddress_length multiAddress_some_iff multiAddress_none_iff multiAddress_upper_some_imp_lower threeFold_blocks_pow_le threeFold_depth_bound','Chan/Proofs/DirectionReadersStructure.lean':'tower_seam_alternates tower_open_close_iff_odd','Chan/Proofs/RealEndpoints.lean':'tower_allStages_base_endpoints tower_allStages_trueJoined','Chan/Proofs/CanonicalTowerExistence.lean':'localCanonical_carry_param_unique localCanonical_nocap_unique localCanonical_sameLevel_unique localCanonical_sameLevel_zero_unique','Chan/Proofs/CanonicalTowerHistory.lean':'legacy_missing_sameLevel0_nocap empty_localCanonical_sameLevel0_bS badTop_no_legacy','Chan/Audit/Separation/Fm84TiedCuts.lean':'tiedFirstCuts existsWithoutCanonicalUnique','ChanTest/Fm10bParity.lean':'O1','Chan/Audit/Math/Fm84EmptyTower.lean':'emptyTowerCannotSupplyFirstCut','Chan/Proofs/InterfaceLaws.lean':'LawStable LawSeeded','Chan/Proofs/SameLevelSearchLead.lean':'sameLevelSearchLead_zero_nonempty_iff'}
for f,names in targets.items():
 lines=(root/f).read_text().splitlines()
 for name in names.split():
  for i,s in enumerate(lines):
   if re.match(r'(?:theorem|def|abbrev|inductive) '+name+r'\b',s) or name=='nested' and s.startswith('  nested :'):
    print(f'{f}:{i+1}',s)
    for t in lines[i+1:i+1+12]:
     if ':= by' in s or s.endswith('where') or t.startswith(('/--','theorem','def')) or not t.strip(): break
     print(t)
     if ':=' in t:break
    break
