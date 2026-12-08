# 结论对账核对底稿（W4 批 2：#2649、#2650、#2651）

核对基线：PR #2655 头提交 `8eb020aa93b61554864f1bf0107e0cd1fa9e449e` 与主干 `origin/main`（`formal_math/` 下除 PR #2655 新增的 7 个文件外，其余主干文件与 `origin/main` 一致）。以下按票列出对应草稿中出现的每一个全限定声明名、所在文件路径与行号以及声明关键字。

## #2649（FM-21，draft-2649.md）

共 62 个全限定名：

- `Chan.Proofs.CanonicalTower.validDecomp_emptyTower`：`formal_math/Chan/Proofs/CanonicalTowerBase.lean:555`，`theorem`
- `Chan.Defs.Level.ValidDecomp`：`formal_math/Chan/Defs/Level/Canonical.lean:15`，`def`
- `Chan.Proofs.CanonicalTower.emptyTower_checks`：`formal_math/Chan/Proofs/CanonicalTowerBase.lean:560`，`theorem`
- `Chan.Defs.Level.IsLocalCanonical`：`formal_math/Chan/Defs/Level/Canonical.lean:33`，`def`
- `Chan.Proofs.LevelTowerBasics.realized_stage_seam`：`formal_math/Chan/Proofs/LevelTowerBasics.lean:1002`，`theorem`
- `Chan.Proofs.DirectionReadersStructure.tower_seam_alternates`：`formal_math/Chan/Proofs/DirectionReadersStructure.lean:1086`，`theorem`
- `Chan.Proofs.LevelTowerBasics.realized_stage_alternates_iff_odd_nonlast`：`formal_math/Chan/Proofs/LevelTowerBasics.lean:808`，`theorem`
- `Chan.Defs.Alt.NestedCuts.nested`：`formal_math/Chan/Defs/Alt/CutChain.lean:26`，`structure field`
- `Chan.Proofs.CutChainBasics.nested_trans`：`formal_math/Chan/Proofs/CutChainBasics.lean:473`，`theorem`
- `Chan.Proofs.CutChainBasics.nestedCuts_laminar`：`formal_math/Chan/Proofs/CutChainBasics.lean:481`，`theorem`
- `Chan.Proofs.CutChainBasics.upper_block_union_of_lower`：`formal_math/Chan/Proofs/CutChainBasics.lean:502`，`theorem`
- `Chan.Defs.Alt.MultiAddress`：`formal_math/Chan/Defs/Alt/CutChain.lean:37`，`def`
- `Chan.Proofs.CutChainBasics.multiAddress_length`：`formal_math/Chan/Proofs/CutChainBasics.lean:512`，`theorem`
- `Chan.Proofs.CutChainBasics.multiAddress_some_iff`：`formal_math/Chan/Proofs/CutChainBasics.lean:518`，`theorem`
- `Chan.Proofs.CutChainBasics.multiAddress_none_iff`：`formal_math/Chan/Proofs/CutChainBasics.lean:552`，`theorem`
- `Chan.Proofs.CutChainBasics.blocksOf_unique_cover`：`formal_math/Chan/Proofs/CutChainBasics.lean:425`，`theorem`
- `Chan.Proofs.CutChainBasics.multiAddress_upper_some_imp_lower`：`formal_math/Chan/Proofs/CutChainBasics.lean:602`，`theorem`
- `Chan.Proofs.LevelTowerBasics.valid_tower_threefold_and_base_width`：`formal_math/Chan/Proofs/LevelTowerBasics.lean:868`，`theorem`
- `Chan.Proofs.CanonicalTower.MinThree`：`formal_math/Chan/Proofs/CanonicalTowerBase.lean:434`，`def`
- `Chan.Proofs.CanonicalTower.min3_of_laws`：`formal_math/Chan/Proofs/CanonicalTowerBase.lean:225`，`theorem`
- `Chan.Proofs.CutChainBasics.threeFold_blocks_pow_le`：`formal_math/Chan/Proofs/CutChainBasics.lean:645`，`theorem`
- `Chan.Proofs.CutChainBasics.threeFold_depth_bound`：`formal_math/Chan/Proofs/CutChainBasics.lean:656`，`theorem`
- `Chan.Proofs.CanonicalTower.sameCuts_of_localCanonical`：`formal_math/Chan/Proofs/CanonicalTowerBase.lean:423`，`theorem`
- `Chan.Defs.Level.DeterministicRule`：`formal_math/Chan/Defs/Level/Rule.lean:201`，`def`
- `Chan.Proofs.CanonicalTower.levelTower_eq_of_sameCuts`：`formal_math/Chan/Proofs/CanonicalTowerBase.lean:522`，`theorem`
- `ChanTest.LevelTowerWitnesses.reported_prices_top_checks`：`formal_math/ChanTest/LevelTowerWitnesses.lean:23`，`theorem`
- `Chan.Proofs.CanonicalTower.History.IsLegacyAllStartsCanonical`：`formal_math/Chan/Proofs/CanonicalTowerHistory.lean:39`，`def`
- `Chan.Proofs.CanonicalTower.History.badTop_no_legacy`：`formal_math/Chan/Proofs/CanonicalTowerHistory.lean:251`，`theorem`
- `Chan.Proofs.CanonicalTower.emptyTower_unique`：`formal_math/Chan/Proofs/CanonicalTowerBase.lean:566`，`theorem`
- `Chan.Proofs.CanonicalTower.History.legacy_missing_sameLevel0_nocap`：`formal_math/Chan/Proofs/CanonicalTowerHistory.lean:288`，`theorem`
- `Chan.Proofs.LevelTowerBasics.empty_canonical_iff_all_valid_empty`：`formal_math/Chan/Proofs/LevelTowerBasics.lean:1098`，`theorem`
- `Chan.Proofs.CanonicalTower.localCanonical_exists_unique`：`formal_math/Chan/Proofs/CanonicalTowerBase.lean:471`，`theorem`
- `Chan.Proofs.CanonicalTower.canonicalUniqueSpec_of_det_minThree`：`formal_math/Chan/Proofs/CanonicalTowerBase.lean:487`，`theorem`
- `Chan.Proofs.CanonicalTower.localCanonical_carry_param_unique`：`formal_math/Chan/Proofs/CanonicalTowerExistence.lean:222`，`theorem`
- `Chan.Proofs.CanonicalTower.localCanonical_nocap_unique`：`formal_math/Chan/Proofs/CanonicalTowerExistence.lean:232`，`theorem`
- `Chan.Proofs.CanonicalTower.localCanonical_sameLevel_unique`：`formal_math/Chan/Proofs/CanonicalTowerExistence.lean:237`，`theorem`
- `Chan.Proofs.CanonicalTower.localCanonical_sameLevel_zero_unique`：`formal_math/Chan/Proofs/CanonicalTowerExistence.lean:243`，`theorem`
- `ChanTest.LevelTowerWitnesses.deterministic_without_local_existence`：`formal_math/ChanTest/LevelTowerWitnesses.lean:268`，`theorem`
- `Chan.Defs.Level.LocalCanonicalDecomp`：`formal_math/Chan/Defs/Level/Canonical.lean:102`，`abbrev`
- `Chan.Defs.Path.Confirmed`：`formal_math/Chan/Defs/Path/History.lean:33`，`def`
- `Chan.Proofs.LevelTowerBasics.confirmed_present_cut_descends`：`formal_math/Chan/Proofs/LevelTowerBasics.lean:1050`，`theorem`
- `Chan.Proofs.LevelTowerBasics.cutPresent`：`formal_math/Chan/Proofs/LevelTowerBasics.lean:38`，`def`
- `Chan.Defs.Level.BlockRule.confirmed`：`formal_math/Chan/Defs/Level/Rule.lean:39`，`structure field`
- `ChanTest.LevelTowerWitnesses.confirmation_flag_not_inherited`：`formal_math/ChanTest/LevelTowerWitnesses.lean:83`，`theorem`
- `Chan.Defs.Level.InterfaceLaws`：`formal_math/Chan/Defs/Level/Rule.lean:141`，`def`
- `ChanTest.LevelTowerWitnesses.confirmed_flag_upper_before_lower`：`formal_math/ChanTest/LevelTowerWitnesses.lean:360`，`theorem`
- `Chan.Proofs.LevelTowerBasics.parent_has_unique_rightmost_descendant`：`formal_math/Chan/Proofs/LevelTowerBasics.lean:1066`，`theorem`
- `Chan.Defs.Alt.NestedCuts`：`formal_math/Chan/Defs/Alt/CutChain.lean:24`，`structure`
- `ChanTest.LevelTowerWitnesses.rightmost_completed_blocks_disjoint`：`formal_math/ChanTest/LevelTowerWitnesses.lean:101`，`theorem`
- `Chan.Defs.Dynamics.NestedDivChain`：`formal_math/Chan/Defs/Dynamics/Divergence.lean:466`，`def`
- `Chan.Proofs.LevelTowerBasics.stage_segment_eq_direct_coarsen`：`formal_math/Chan/Proofs/LevelTowerBasics.lean:949`，`theorem`
- `Chan.Proofs.RealEndpoints.tower_allStages_base_endpoints`：`formal_math/Chan/Proofs/RealEndpoints.lean:407`，`theorem`
- `Chan.Proofs.RealEndpoints.tower_allStages_trueJoined`：`formal_math/Chan/Proofs/RealEndpoints.lean:444`，`theorem`
- `ChanTest.LevelTowerWitnesses.distinct_full_legal_trees`：`formal_math/ChanTest/LevelTowerWitnesses.lean:145`，`theorem`
- `ChanTest.LevelTowerWitnesses.free_extension_no_uniform_bound`：`formal_math/ChanTest/LevelTowerWitnesses.lean:157`，`theorem`
- `Chan.Defs.Level.CarryBoundedProp`：`formal_math/Chan/Defs/Level/Rule.lean:177`，`def`
- `ChanTest.LevelTowerWitnesses.fixed_singleton_unbounded`：`formal_math/ChanTest/LevelTowerWitnesses.lean:211`，`theorem`
- `Chan.Proofs.LevelTowerBasics.local_canonical_restart_cuts_iff`：`formal_math/Chan/Proofs/LevelTowerBasics.lean:980`，`theorem`
- `Chan.Proofs.LevelTowerBasics.DepthShiftRank`：`formal_math/Chan/Proofs/LevelTowerBasics.lean:25`，`def`
- `Chan.Proofs.LevelTowerBasics.DepthShiftAgreement`：`formal_math/Chan/Proofs/LevelTowerBasics.lean:31`，`def`
- `ChanTest.LevelTowerWitnesses.samelevel_unshifted_restart_changes_cuts`：`formal_math/ChanTest/LevelTowerWitnesses.lean:287`，`theorem`
- `ChanTest.LevelTowerWitnesses.nocap_restart_keeps_suffix_on_joined24`：`formal_math/ChanTest/LevelTowerWitnesses.lean:307`，`theorem`

## #2650（FM-31，draft-2650.md）

共 35 个全限定名：

- `Chan.Defs.Base.classifyTriple`：`formal_math/Chan/Defs/Base/Fractal.lean:20`，`def`
- `Chan.Proofs.FractalBasics.fm31_classifyTriple_eq_some_iff_shape`：`formal_math/Chan/Proofs/FractalBasics.lean:530`，`theorem`
- `Chan.Proofs.FractalBasics.tripleShape`：`formal_math/Chan/Proofs/FractalBasics.lean:18`，`abbrev`
- `Chan.Proofs.FractalBasics.fm31_classifyTriple_adjacent_unique_shape`：`formal_math/Chan/Proofs/FractalBasics.lean:558`，`theorem`
- `ChanTest.FractalBasicsWitnesses.fm31_four_shapes_pairwise_examples`：`formal_math/ChanTest/FractalBasicsWitnesses.lean:26`，`theorem`
- `ChanTest.FractalBasicsWitnesses.fm31_adjacent_not_pairwise`：`formal_math/ChanTest/FractalBasicsWitnesses.lean:34`，`theorem`
- `Chan.Proofs.FractalBasics.fm31_localFractal_extreme_in_range`：`formal_math/Chan/Proofs/FractalBasics.lean:594`，`theorem`
- `Chan.Defs.Base.LocalFractal`：`formal_math/Chan/Defs/Base/Fractal.lean:35`，`structure`
- `Chan.Proofs.FractalBasics.fm31_localFractal_extreme_eq_endpoint`：`formal_math/Chan/Proofs/FractalBasics.lean:575`，`theorem`
- `ChanTest.FractalBasicsWitnesses.fm31_loose_fractal_extreme_examples`：`formal_math/ChanTest/FractalBasicsWitnesses.lean:46`，`theorem`
- `Chan.Proofs.FractalBasics.fm31_merged_center_causal_one`：`formal_math/Chan/Proofs/FractalBasics.lean:621`，`theorem`
- `Chan.Proofs.FractalBasics.fm31_merged_hasCenter_causal_one`：`formal_math/Chan/Proofs/FractalBasics.lean:641`，`theorem`
- `Chan.Proofs.FractalBasics.fm31_merged_kind_causal_one`：`formal_math/Chan/Proofs/FractalBasics.lean:647`，`theorem`
- `Chan.Proofs.FractalBasics.fm31_merged_extreme_causal_one`：`formal_math/Chan/Proofs/FractalBasics.lean:653`，`theorem`
- `Chan.Proofs.FractalBasics.fm31_merged_countUpTo_causal_one`：`formal_math/Chan/Proofs/FractalBasics.lean:660`，`theorem`
- `Chan.Defs.Path.DelayedCausal`：`formal_math/Chan/Defs/Path/History.lean:49`，`def`
- `Chan.Proofs.FractalBasics.fm31_merged_scan_append_prefix`：`formal_math/Chan/Proofs/FractalBasics.lean:602`，`theorem`
- `Chan.Proofs.FractalBasics.fm31_merged_output_append`：`formal_math/Chan/Proofs/FractalBasics.lean:609`，`theorem`
- `ChanTest.FractalBasicsWitnesses.fm31_merged_center_zero_counterexample`：`formal_math/ChanTest/FractalBasicsWitnesses.lean:56`，`theorem`
- `ChanTest.FractalBasicsWitnesses.fm31_merged_full_count_zero_counterexample`：`formal_math/ChanTest/FractalBasicsWitnesses.lean:68`，`theorem`
- `ChanTest.FractalBasicsWitnesses.fm31_merged_append_prefix_example`：`formal_math/ChanTest/FractalBasicsWitnesses.lean:108`，`theorem`
- `Chan.Proofs.FractalBasics.fm31_raw_settled_hasCenter_causal_one`：`formal_math/Chan/Proofs/FractalBasics.lean:726`，`theorem`
- `Chan.Proofs.FractalBasics.fm31_raw_settled_kind_causal_one`：`formal_math/Chan/Proofs/FractalBasics.lean:743`，`theorem`
- `Chan.Proofs.FractalBasics.fm31_raw_settled_extreme_causal_one`：`formal_math/Chan/Proofs/FractalBasics.lean:760`，`theorem`
- `Chan.Proofs.FractalBasics.fm31_raw_settled_countUpToEnd_causal_one`：`formal_math/Chan/Proofs/FractalBasics.lean:777`，`theorem`
- `Chan.Proofs.FractalBasics.fm31_raw_settled_fractal_at_rightEnd_causal_one`：`formal_math/Chan/Proofs/FractalBasics.lean:690`，`theorem`
- `Chan.Proofs.FractalBasics.fm31_raw_settled_scan_append_prefix`：`formal_math/Chan/Proofs/FractalBasics.lean:680`，`theorem`
- `ChanTest.FractalBasicsWitnesses.fm31_raw_center_count_zero_counterexample`：`formal_math/ChanTest/FractalBasicsWitnesses.lean:84`，`theorem`
- `ChanTest.FractalBasicsWitnesses.fm31_raw_rightEnd_zero_counterexample`：`formal_math/ChanTest/FractalBasicsWitnesses.lean:99`，`theorem`
- `ChanTest.FractalBasicsWitnesses.fm31_raw_settled_prefix_dropLast_example`：`formal_math/ChanTest/FractalBasicsWitnesses.lean:148`，`theorem`
- `ChanTest.FractalBasicsWitnesses.fm31_raw_settled_dropLast_before_scan_example`：`formal_math/ChanTest/FractalBasicsWitnesses.lean:160`，`theorem`
- `Chan.Proofs.FractalBasics.fm31_raw_output_unbounded`：`formal_math/Chan/Proofs/FractalBasics.lean:794`，`theorem`
- `Chan.Proofs.FractalBasics.fm31RawOutputAt`：`formal_math/Chan/Proofs/FractalBasics.lean:71`，`def`
- `ChanTest.FractalBasicsWitnesses.fm31_raw_output_span_rewrite_example`：`formal_math/ChanTest/FractalBasicsWitnesses.lean:123`，`theorem`
- `ChanTest.FractalBasicsWitnesses.fm31_raw_output_rewrites_while_projections_stay`：`formal_math/ChanTest/FractalBasicsWitnesses.lean:172`，`theorem`

## #2651（FM-40c，draft-2651.md）

共 84 个全限定名：

- `Chan.Proofs.ForceSpecBasics.pricePotential`：`formal_math/Chan/Proofs/ForceSpecBasics.lean:19`，`def`
- `Chan.Proofs.ForceSpecBasics.scheduledSpeedPotential`：`formal_math/Chan/Proofs/ForceSpecBasics.lean:22`，`def`
- `Chan.Proofs.ForceSpecBasics.clippedPotential`：`formal_math/Chan/Proofs/ForceSpecBasics.lean:39`，`def`
- `Chan.Defs.Dynamics.ReadingShiftInvariant`：`formal_math/Chan/Defs/Dynamics/ForceSpec.lean:83`，`def`
- `Chan.Defs.Dynamics.PositiveAffineEquiv`：`formal_math/Chan/Defs/Dynamics/ForceSpec.lean:90`，`def`
- `Chan.Defs.Dynamics.ReadingMirrorSymmetric`：`formal_math/Chan/Defs/Dynamics/ForceSpec.lean:97`，`def`
- `Chan.Proofs.ForceSpecBasics.price_shift_nonrest`：`formal_math/Chan/Proofs/ForceSpecBasics.lean:188`，`theorem`
- `Chan.Proofs.ForceSpecBasics.price_posAffine_nonrest`：`formal_math/Chan/Proofs/ForceSpecBasics.lean:237`，`theorem`
- `Chan.Proofs.ForceSpecBasics.price_mirror`：`formal_math/Chan/Proofs/ForceSpecBasics.lean:246`，`theorem`
- `ChanTest.ForceSpecWitnesses.price_rest_singleton_shift_values`：`formal_math/ChanTest/ForceSpecWitnesses.lean:27`，`theorem`
- `ChanTest.ForceSpecWitnesses.price_endpointDiff_fromRest_not_shift`：`formal_math/ChanTest/ForceSpecWitnesses.lean:33`，`theorem`
- `ChanTest.ForceSpecWitnesses.price_endpointDiff_fromRest_not_posAffine`：`formal_math/ChanTest/ForceSpecWitnesses.lean:37`，`theorem`
- `ChanTest.ForceSpecWitnesses.price_posVar_fromRest_not_shift`：`formal_math/ChanTest/ForceSpecWitnesses.lean:41`，`theorem`
- `ChanTest.ForceSpecWitnesses.price_posVar_fromRest_not_posAffine`：`formal_math/ChanTest/ForceSpecWitnesses.lean:45`，`theorem`
- `ChanTest.ForceSpecWitnesses.nonrest_affine_premises`：`formal_math/ChanTest/ForceSpecWitnesses.lean:127`，`theorem`
- `Chan.Proofs.ForceSpecBasics.scheduledSpeed_shift`：`formal_math/Chan/Proofs/ForceSpecBasics.lean:281`，`theorem`
- `Chan.Proofs.ForceSpecBasics.scheduledSpeed_posAffine`：`formal_math/Chan/Proofs/ForceSpecBasics.lean:347`，`theorem`
- `Chan.Proofs.ForceSpecBasics.scheduledSpeed_mirror`：`formal_math/Chan/Proofs/ForceSpecBasics.lean:357`，`theorem`
- `ChanTest.ForceSpecWitnesses.scheduled_speed_matches_three_structural_origins`：`formal_math/ChanTest/ForceSpecWitnesses.lean:139`，`theorem`
- `ChanTest.ForceSpecWitnesses.clip_endpointDiff_interiorOnly_not_shift`：`formal_math/ChanTest/ForceSpecWitnesses.lean:49`，`theorem`
- `ChanTest.ForceSpecWitnesses.clip_endpointDiff_interiorOnly_not_posAffine`：`formal_math/ChanTest/ForceSpecWitnesses.lean:53`，`theorem`
- `ChanTest.ForceSpecWitnesses.clip_endpointDiff_interiorOnly_not_mirror`：`formal_math/ChanTest/ForceSpecWitnesses.lean:57`，`theorem`
- `ChanTest.ForceSpecWitnesses.clip_endpointDiff_withPredecessor_not_shift`：`formal_math/ChanTest/ForceSpecWitnesses.lean:62`，`theorem`
- `ChanTest.ForceSpecWitnesses.clip_endpointDiff_withPredecessor_not_posAffine`：`formal_math/ChanTest/ForceSpecWitnesses.lean:66`，`theorem`
- `ChanTest.ForceSpecWitnesses.clip_endpointDiff_withPredecessor_not_mirror`：`formal_math/ChanTest/ForceSpecWitnesses.lean:70`，`theorem`
- `ChanTest.ForceSpecWitnesses.clip_endpointDiff_fromRest_not_shift`：`formal_math/ChanTest/ForceSpecWitnesses.lean:75`，`theorem`
- `ChanTest.ForceSpecWitnesses.clip_endpointDiff_fromRest_not_posAffine`：`formal_math/ChanTest/ForceSpecWitnesses.lean:79`，`theorem`
- `ChanTest.ForceSpecWitnesses.clip_endpointDiff_fromRest_not_mirror`：`formal_math/ChanTest/ForceSpecWitnesses.lean:83`，`theorem`
- `ChanTest.ForceSpecWitnesses.clip_posVar_interiorOnly_not_shift`：`formal_math/ChanTest/ForceSpecWitnesses.lean:88`，`theorem`
- `ChanTest.ForceSpecWitnesses.clip_posVar_interiorOnly_not_posAffine`：`formal_math/ChanTest/ForceSpecWitnesses.lean:92`，`theorem`
- `ChanTest.ForceSpecWitnesses.clip_posVar_interiorOnly_not_mirror`：`formal_math/ChanTest/ForceSpecWitnesses.lean:96`，`theorem`
- `ChanTest.ForceSpecWitnesses.clip_posVar_withPredecessor_not_shift`：`formal_math/ChanTest/ForceSpecWitnesses.lean:101`，`theorem`
- `ChanTest.ForceSpecWitnesses.clip_posVar_withPredecessor_not_posAffine`：`formal_math/ChanTest/ForceSpecWitnesses.lean:105`，`theorem`
- `ChanTest.ForceSpecWitnesses.clip_posVar_withPredecessor_not_mirror`：`formal_math/ChanTest/ForceSpecWitnesses.lean:109`，`theorem`
- `ChanTest.ForceSpecWitnesses.clip_posVar_fromRest_not_shift`：`formal_math/ChanTest/ForceSpecWitnesses.lean:114`，`theorem`
- `ChanTest.ForceSpecWitnesses.clip_posVar_fromRest_not_posAffine`：`formal_math/ChanTest/ForceSpecWitnesses.lean:118`，`theorem`
- `ChanTest.ForceSpecWitnesses.clip_posVar_fromRest_not_mirror`：`formal_math/ChanTest/ForceSpecWitnesses.lean:122`，`theorem`
- `Chan.Proofs.ForceSpecBasics.forceWeaker_strict_implies_nonStrict`：`formal_math/Chan/Proofs/ForceSpecBasics.lean:373`，`theorem`
- `Chan.Defs.Dynamics.forceWeaker`：`formal_math/Chan/Defs/Dynamics/ForceSpec.lean:110`，`def`
- `ChanTest.ForceSpecWitnesses.strict_premise_and_nonStrict`：`formal_math/ChanTest/ForceSpecWitnesses.lean:161`，`theorem`
- `ChanTest.ForceSpecWitnesses.nonStrict_not_strict`：`formal_math/ChanTest/ForceSpecWitnesses.lean:167`，`theorem`
- `ChanTest.ForceSpecWitnesses.hinge_strictMono`：`formal_math/ChanTest/ForceSpecWitnesses.lean:174`，`theorem`
- `ChanTest.ForceSpecWitnesses.nonaffine_flips_strict_passes`：`formal_math/ChanTest/ForceSpecWitnesses.lean:179`，`theorem`
- `Chan.Defs.Dynamics.DivGeometry.passes`：`formal_math/Chan/Defs/Dynamics/Divergence.lean:200`，`def`
- `ChanTest.ForceSpecOnlineWitness.hinge_increasing`：`formal_math/ChanTest/ForceSpecOnlineWitness.lean:20`，`theorem`
- `ChanTest.ForceSpecOnlineWitness.observed_entry_can_flip_online`：`formal_math/ChanTest/ForceSpecOnlineWitness.lean:55`，`theorem`
- `Chan.Defs.Dynamics.ConsolDivEntry`：`formal_math/Chan/Defs/Dynamics/Divergence.lean:291`，`def`
- `Chan.Defs.Dynamics.DivOnline`：`formal_math/Chan/Defs/Dynamics/Divergence.lean:306`，`def`
- `Chan.Proofs.ForceSpecBasics.makesNewExtreme_strictMono`：`formal_math/Chan/Proofs/ForceSpecBasics.lean:423`，`theorem`
- `Chan.Defs.Dynamics.MakesNewExtreme`：`formal_math/Chan/Defs/Dynamics/Divergence.lean:37`，`def`
- `Chan.Proofs.ForceSpecBasics.progresses_strictMono`：`formal_math/Chan/Proofs/ForceSpecBasics.lean:437`，`theorem`
- `Chan.Defs.Dynamics.DivGeometry.progresses`：`formal_math/Chan/Defs/Dynamics/Divergence.lean:86`，`def`
- `Chan.Proofs.ForceSpecBasics.bounds_strictMono`：`formal_math/Chan/Proofs/ForceSpecBasics.lean:451`，`theorem`
- `Chan.Defs.Dynamics.DivGeometry.bounds?`：`formal_math/Chan/Defs/Dynamics/Divergence.lean:22`，`def`
- `Chan.Proofs.ForceSpecBasics.touches_mapEmb`：`formal_math/Chan/Proofs/ForceSpecBasics.lean:456`，`theorem`
- `Chan.Defs.Dynamics.DivGeometry.touches`：`formal_math/Chan/Defs/Dynamics/Divergence.lean:137`，`def`
- `Chan.Proofs.ForceSpecBasics.trendSide_mapEmb`：`formal_math/Chan/Proofs/ForceSpecBasics.lean:463`，`theorem`
- `Chan.Defs.Dynamics.DivGeometry.trendSide`：`formal_math/Chan/Defs/Dynamics/Divergence.lean:101`，`def`
- `Chan.Proofs.ForceSpecBasics.matchesWindow_mapEmb`：`formal_math/Chan/Proofs/ForceSpecBasics.lean:489`，`theorem`
- `Chan.Defs.Dynamics.DivGeometry.matchesWindow`：`formal_math/Chan/Defs/Dynamics/Divergence.lean:193`，`def`
- `ChanTest.ForceSpecWitnesses.shape_center_and_anchor_observed`：`formal_math/ChanTest/ForceSpecWitnesses.lean:274`，`theorem`
- `Chan.Proofs.RealEndpoints.priceDir?_mapEmb`：`formal_math/Chan/Proofs/RealEndpoints.lean:106`，`theorem`
- `Chan.Proofs.CenterBasics.extendsWith_mapEmb`：`formal_math/Chan/Proofs/CenterBasics.lean:726`，`theorem`
- `Chan.Proofs.CenterBasics.leavesUp_mapEmb`：`formal_math/Chan/Proofs/CenterBasics.lean:731`，`theorem`
- `Chan.Proofs.CenterBasics.leavesDown_mapEmb`：`formal_math/Chan/Proofs/CenterBasics.lean:735`，`theorem`
- `ChanTest.ForceSpecWitnesses.eighteen_recipes_separate_on_defined_readings`：`formal_math/ChanTest/ForceSpecWitnesses.lean:215`，`theorem`
- `Chan.Proofs.ForceSpecBasics.unitSpeedPotential`：`formal_math/Chan/Proofs/ForceSpecBasics.lean:35`，`def`
- `ChanTest.StructImpulseWitnesses.readings_jump_across_merge`：`formal_math/ChanTest/StructImpulseWitnesses.lean:89`，`theorem`
- `ChanTest.StructImpulseWitnesses.dip_formula_closed`：`formal_math/ChanTest/StructImpulseWitnesses.lean:225`，`theorem`
- `ChanTest.StructImpulseWitnesses.uniform_gap_closed`：`formal_math/ChanTest/StructImpulseWitnesses.lean:229`，`theorem`
- `Chan.Proofs.ForceSpecBasics.dipWindow`：`formal_math/Chan/Proofs/ForceSpecBasics.lean:56`，`def`
- `Chan.Proofs.ForceSpecBasics.mergedDipWindow`：`formal_math/Chan/Proofs/ForceSpecBasics.lean:64`，`def`
- `Chan.Proofs.ForceSpecBasics.dip_readings_all`：`formal_math/Chan/Proofs/ForceSpecBasics.lean:514`，`theorem`
- `Chan.Proofs.ForceSpecBasics.dip_positiveVariation_gap`：`formal_math/Chan/Proofs/ForceSpecBasics.lean:544`，`theorem`
- `Chan.Proofs.ForceSpecBasics.dip_jump_in_every_neighborhood`：`formal_math/Chan/Proofs/ForceSpecBasics.lean:553`，`theorem`
- `ChanTest.ForceSpecWitnesses.dip_terminal_can_equal`：`formal_math/ChanTest/ForceSpecWitnesses.lean:221`，`theorem`
- `ChanTest.ForceSpecWitnesses.dip_neighborhood_premise`：`formal_math/ChanTest/ForceSpecWitnesses.lean:227`，`theorem`
- `Chan.Proofs.StructImpulseBasics.impulseZero_posVar_linear_on_common_branch`：`formal_math/Chan/Proofs/StructImpulseBasics.lean:933`，`theorem`
- `Chan.Proofs.ForceSpecBasics.CommonSpeedBranch`：`formal_math/Chan/Proofs/ForceSpecBasics.lean:46`，`def`
- `Chan.Proofs.ForceSpecBasics.impulseIn_posVar_linear_on_common_branch`：`formal_math/Chan/Proofs/ForceSpecBasics.lean:579`，`theorem`
- `Chan.Proofs.ForceSpecBasics.impulsePre_posVar_linear_on_common_branch`：`formal_math/Chan/Proofs/ForceSpecBasics.lean:613`，`theorem`
- `ChanTest.ForceSpecWitnesses.common_branch_premises_and_readings`：`formal_math/ChanTest/ForceSpecWitnesses.lean:243`，`theorem`
- `ChanTest.ForceSpecWitnesses.impulseIn_needs_common_branch`：`formal_math/ChanTest/ForceSpecWitnesses.lean:301`，`theorem`
- `ChanTest.ForceSpecWitnesses.impulsePre_needs_initial_branch`：`formal_math/ChanTest/ForceSpecWitnesses.lean:313`，`theorem`

## 拿不准

1. #2649 第 6 项结论类别与附录前导段猜想：票面第 6 项提到附录猜想「规则在任一切点都能吸收前导段」，本票未就该猜想另立新定理，而是以主干现式锚零语义下的存在性充分条件与空塔等价定理收尾，并把「是否引入允许跳过前导段的塔语义」登记为开放问题。草稿将第 6a、6b 项均标为「定理，附反例」并在「留给后续」列出开放问题；若按票面原猜想是否成文判断，第 6b 项或第 6 项整体也可归为「部分完成」。
2. #2649 第 8 项结论类别：票面要求列出对全部合法分解成立的候选结论并逐条给证明或反例。本 PR 新增 `stage_segment_eq_direct_coarsen`，连同第 2、4 项定理与主干端价对齐、层状族定理给出正面不变量；「同基底两座合法塔在切点、行数、地址、交替性上可不同」未单列独立反例命题（其中两棵满树切点不等由第 9a 项 `distinct_full_legal_trees` 见证）。草稿按已入库正面定理标「定理」；若要求对每条候选反命题均有专立见证，则可归为「部分完成」。
3. #2649 第 10b 项结论类别：票面规定三个规则实例（`CarryNine`、`SameLevel`、`NoCap`）是否层深一致的分类在本票做不出的转 FM-22、FM-23。本 PR 仅入库两条具体输入见证（`samelevel_unshifted_restart_changes_cuts` 与 `nocap_restart_keeps_suffix_on_joined24`），三类规则族满足或经目标平移满足 `DepthShiftRank` / `DepthShiftAgreement` 的全称分类定理未入库。草稿标「部分完成」并注明转出；若仅看已入库形态，也有标「反例（内核见证）」或将全称分类另列「未决」的写法。
4. #2650 第 3c 项结论类别：`fm31_raw_output_unbounded` 是带 `[Nontrivial P]` 前提的全称否定定理，配两条具体原始历史上的改写见证（`fm31_raw_output_span_rewrite_example` 与 `fm31_raw_output_rewrites_while_projections_stay`）。草稿标「定理，附反例」；若把否定性全称定理与佐证判例合视作一般定理，也可标「定理」。
5. #2651 第 1 项与第 5 项的覆盖边界：第 1 项 54 格判定表只覆盖三类势（恒等势、外给固定时刻表结构速度势、裁剪势）组成的 18 个配方，不枚举整个 `ForceRecipe` 类型，且结构速度势以固定时刻表为前提；草稿在项内写清范围后标「定理，附反例」，若按全类型或换价重分段要求则属「部分完成」。第 5 项已有 18 配方两两分离的内核见证（`eighteen_recipes_separate_on_defined_readings`），但跨代理（EMA、MACD 等）的等价与不等价表未定陈述，故标「部分完成」；若仅看「等价」部分尚空缺，也可将跨代理子项单独拆出标「未决」。
6. PR #2655 独审与合入占位符：起草时查 PR #2655（头 `8eb020aa93b61554864f1bf0107e0cd1fa9e449e`）仅见第一轮 `BLOCK` 评论，尚无 `PASS` 或 `PASS+NOTES` 独审评论且 PR 尚未合入，故三份草稿中的 `{{SQUASH_2655}}` 与 `{{REVIEW_2655}}` 均保留原占位符。
