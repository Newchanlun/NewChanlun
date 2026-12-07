import Chan.Proofs.DirectionReadersDefs
import Chan.Proofs.DirectionReadersStructure
import Chan.Proofs.DirectionReadersReachability
import Chan.Proofs.DirectionReadersCoupling
import ChanTest.Fm2555StructureWitnesses
import ChanTest.Fm2555OscReachabilityWitnesses
import ChanTest.Fm2555TrendReachabilityWitnesses
import ChanTest.Fm2555CasesWitnesses
import ChanTest.Fm2555CouplingWitnesses
import ChanTest.Fm2555MatrixAndExtraWitnesses
import ChanTest.Fm2555BridgeFramesWitnesses
import ChanTest.Fm2555JoinedFrameWitnesses
import ChanTest.Fm10bParity
import ChanTest.Closeout2320Witnesses
import ChanTest.Closeout2322Witnesses
section S_Chan_Proofs_DirectionReadersCoupling
open Chan.Proofs.DirectionReadersCoupling
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center
open Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.DirectionReadersDefs Chan.Proofs.DirectionReadersStructure
#check @firstPoint_buy_sell_disjoint -- from Chan.Proofs.DirectionReadersCoupling
#check @firstPoint_leave_close_guarantees_rebound -- from Chan.Proofs.DirectionReadersCoupling
#check @firstPoint_leave_open_blocks_rebound_on_even -- from Chan.Proofs.DirectionReadersCoupling
#check @firstPoint_oscillation_disjoint -- from Chan.Proofs.DirectionReadersCoupling
#check @oscillation_buy_sell_disjoint -- from Chan.Proofs.DirectionReadersCoupling
#check @oscillation_close_guarantees_confirmation -- from Chan.Proofs.DirectionReadersCoupling
#check @oscillation_open_blocks_confirmation_on_even -- from Chan.Proofs.DirectionReadersCoupling
#check @tower_even_next_open_eq -- from Chan.Proofs.DirectionReadersCoupling
end S_Chan_Proofs_DirectionReadersCoupling
section S_Chan_Proofs_DirectionReadersDefs
open Chan.Proofs.DirectionReadersDefs
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal Chan.Defs.Limits Chan.Hypotheses
#check @Seg.entry -- from Chan.Proofs.DirectionReadersDefs
#check @Seg.exit -- from Chan.Proofs.DirectionReadersDefs
#check @confirmedOscBuyWith_main_eq -- from Chan.Proofs.DirectionReadersDefs
#check @confirmedOscSellWith_main_eq -- from Chan.Proofs.DirectionReadersDefs
#check @firstPointWith_main_eq -- from Chan.Proofs.DirectionReadersDefs
#check @livenessHypWith_main_iff -- from Chan.Proofs.DirectionReadersDefs
#check @oscillationPointWith_main_eq -- from Chan.Proofs.DirectionReadersDefs
#check @readClose -- from Chan.Proofs.DirectionReadersDefs
#check @readOpen -- from Chan.Proofs.DirectionReadersDefs
end S_Chan_Proofs_DirectionReadersDefs
section S_Chan_Proofs_DirectionReadersReachability
open Chan.Proofs.DirectionReadersReachability
open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Center
open Chan.Defs.Level Chan.Defs.Signal Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws
open Chan.Proofs.SameLevelSearchLead Chan.Proofs.DirectionReadersDefs Chan.Proofs.DirectionReadersStructure
#check @Decomposition -- from Chan.Proofs.DirectionReadersReachability
#check @Seg.dir -- from Chan.Proofs.DirectionReadersReachability
#check @StageLedger.completed -- from Chan.Proofs.DirectionReadersReachability
#check @firstPointWith -- from Chan.Proofs.DirectionReadersReachability
#check @noCapRule -- from Chan.Proofs.DirectionReadersReachability
#check @noCap_firstPoint_false -- from Chan.Proofs.DirectionReadersReachability
#check @sameLevel0_firstPoint_false -- from Chan.Proofs.DirectionReadersReachability
#check @sameLevel0_open_eq_close -- from Chan.Proofs.DirectionReadersReachability
#check @sameLevelSearchLead0_firstPoint_false -- from Chan.Proofs.DirectionReadersReachability
#check @sameLevelSearchLead1_firstPoint_false -- from Chan.Proofs.DirectionReadersReachability
#check @searchLead_zigzag_len4_price_eq_close -- from Chan.Proofs.DirectionReadersReachability
end S_Chan_Proofs_DirectionReadersReachability
section S_Chan_Proofs_DirectionReadersStructure
open Chan.Proofs.DirectionReadersStructure
open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Base
open Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.RealEndpoints Chan.Proofs.InterfaceLaws Chan.Proofs.DirectionReadersDefs
#check @Dir.flip -- from Chan.Proofs.DirectionReadersStructure
#check @Segment.forward -- from Chan.Proofs.DirectionReadersStructure
#check @depth0_all_seven_agree_of_aligned -- from Chan.Proofs.DirectionReadersStructure
#check @depth0_close_eq_open -- from Chan.Proofs.DirectionReadersStructure
#check @depth0_openClose_eq_open -- from Chan.Proofs.DirectionReadersStructure
#check @dir_flip_flip -- from Chan.Proofs.DirectionReadersStructure
#check @firstPointNoConnDir_mirror -- from Chan.Proofs.DirectionReadersStructure
#check @firstPointWith_mirror -- from Chan.Proofs.DirectionReadersStructure
#check @min_base_len_open_ne_close_block -- from Chan.Proofs.DirectionReadersStructure
#check @min_base_len_oscillation_open_ne_close -- from Chan.Proofs.DirectionReadersStructure
#check @oscillationPointWith -- from Chan.Proofs.DirectionReadersStructure
#check @oscillationPointWith_mirror -- from Chan.Proofs.DirectionReadersStructure
#check @readAllThree_mirror -- from Chan.Proofs.DirectionReadersStructure
#check @readClosePrice_mirror -- from Chan.Proofs.DirectionReadersStructure
#check @readClose_mirror -- from Chan.Proofs.DirectionReadersStructure
#check @readOpenClose_mirror -- from Chan.Proofs.DirectionReadersStructure
#check @readOpenPrice_mirror -- from Chan.Proofs.DirectionReadersStructure
#check @readOpen_mirror -- from Chan.Proofs.DirectionReadersStructure
#check @readPrice_mirror -- from Chan.Proofs.DirectionReadersStructure
#check @seg_priceDir?_eq_open_iff -- from Chan.Proofs.DirectionReadersStructure
#check @segment_toSeg_priceDir? -- from Chan.Proofs.DirectionReadersStructure
#check @tower_all_seven_agree_on_odd_aligned -- from Chan.Proofs.DirectionReadersStructure
#check @tower_open_close_iff_odd -- from Chan.Proofs.DirectionReadersStructure
#check @tower_seam_alternates -- from Chan.Proofs.DirectionReadersStructure
end S_Chan_Proofs_DirectionReadersStructure
section S_ChanTest_Fm2555BridgeFramesWitnesses
open ChanTest.Fm2555BridgeFramesWitnesses
open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Dynamics Chan.Defs.Alt Chan.Defs.Center
open Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.DirectionReadersDefs
open ChanTest.Fm2555StructureWitnesses ChanTest.Fm2555OscReachabilityWitnesses
open ChanTest.Fm2555TrendReachabilityWitnesses ChanTest.Fm2555CouplingWitnesses
#check @DivFrame -- from ChanTest.Fm2555BridgeFramesWitnesses
#check @IsCanonical -- from ChanTest.Fm2555BridgeFramesWitnesses
#check @ValidDecomp -- from ChanTest.Fm2555BridgeFramesWitnesses
#check @divJudge -- from ChanTest.Fm2555BridgeFramesWitnesses
#check @firstPoint -- from ChanTest.Fm2555BridgeFramesWitnesses
end S_ChanTest_Fm2555BridgeFramesWitnesses
section S_ChanTest_Fm2555CasesWitnesses
open ChanTest.Fm2555CasesWitnesses
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.DirectionReadersDefs ChanTest.Fm2555StructureWitnesses
#check @carryNineRule -- from ChanTest.Fm2555CasesWitnesses
#check @case033_d1_all_agree -- from ChanTest.Fm2555CasesWitnesses
#check @case054_d0_all_agree -- from ChanTest.Fm2555CasesWitnesses
#check @case054_d1_all_agree -- from ChanTest.Fm2555CasesWitnesses
#check @path033_d1 -- from ChanTest.Fm2555CasesWitnesses
#check @tower033_cn -- from ChanTest.Fm2555CasesWitnesses
end S_ChanTest_Fm2555CasesWitnesses
section S_ChanTest_Fm2555CouplingWitnesses
open ChanTest.Fm2555CouplingWitnesses
open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Center
open Chan.Defs.Level Chan.Defs.Signal Chan.Defs.Dynamics
open Chan.Proofs.DirectionReadersDefs ChanTest.Fm2555StructureWitnesses
open ChanTest.Fm2555OscReachabilityWitnesses
#check @DivFrame -- from ChanTest.Fm2555CouplingWitnesses
#check @IsCanonical -- from ChanTest.Fm2555CouplingWitnesses
#check @ValidDecomp -- from ChanTest.Fm2555CouplingWitnesses
#check @conn_open_price_vs_close_witness -- from ChanTest.Fm2555CouplingWitnesses
#check @dLeavePolQ -- from ChanTest.Fm2555CouplingWitnesses
#check @divJudge -- from ChanTest.Fm2555CouplingWitnesses
#check @firstPointWith -- from ChanTest.Fm2555CouplingWitnesses
#check @firstPoint_open -- from ChanTest.Fm2555CouplingWitnesses
#check @hPol -- from ChanTest.Fm2555CouplingWitnesses
#check @leave_open_vs_divJudge_polarity_witness -- from ChanTest.Fm2555CouplingWitnesses
#check @osc_open_blocks_confirmed_witness -- from ChanTest.Fm2555CouplingWitnesses
#check @readOpen -- from ChanTest.Fm2555CouplingWitnesses
#check @tLeavePolQ -- from ChanTest.Fm2555CouplingWitnesses
#check @tOscBlock -- from ChanTest.Fm2555CouplingWitnesses
#check @tOscConfirm -- from ChanTest.Fm2555CouplingWitnesses
end S_ChanTest_Fm2555CouplingWitnesses
section S_ChanTest_Fm2555JoinedFrameWitnesses
open ChanTest.Fm2555JoinedFrameWitnesses
open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Dynamics Chan.Defs.Alt Chan.Defs.Center
open Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.DirectionReadersDefs
open ChanTest.Fm2555StructureWitnesses ChanTest.Fm2555OscReachabilityWitnesses
#check @DivFrame -- from ChanTest.Fm2555JoinedFrameWitnesses
#check @IsCanonical -- from ChanTest.Fm2555JoinedFrameWitnesses
#check @ValidDecomp -- from ChanTest.Fm2555JoinedFrameWitnesses
#check @carryNineRule -- from ChanTest.Fm2555JoinedFrameWitnesses
#check @divJudge -- from ChanTest.Fm2555JoinedFrameWitnesses
#check @firstPoint -- from ChanTest.Fm2555JoinedFrameWitnesses
#check @prices -- from ChanTest.Fm2555JoinedFrameWitnesses
end S_ChanTest_Fm2555JoinedFrameWitnesses
section S_ChanTest_Fm2555MatrixAndExtraWitnesses
open ChanTest.Fm2555MatrixAndExtraWitnesses
open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Center
open Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.DirectionReadersDefs
open ChanTest.Fm2555StructureWitnesses ChanTest.Fm2555OscReachabilityWitnesses
open ChanTest.Fm2555TrendReachabilityWitnesses ChanTest.Fm2555CasesWitnesses
open ChanTest.Fm2555CouplingWitnesses
#check @dLeavePolQ -- from ChanTest.Fm2555MatrixAndExtraWitnesses
#check @dOscBlock -- from ChanTest.Fm2555MatrixAndExtraWitnesses
#check @readOpenPrice -- from ChanTest.Fm2555MatrixAndExtraWitnesses
#check @tower033_cn -- from ChanTest.Fm2555MatrixAndExtraWitnesses
end S_ChanTest_Fm2555MatrixAndExtraWitnesses
section S_ChanTest_Fm2555OscReachabilityWitnesses
open ChanTest.Fm2555OscReachabilityWitnesses
open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Center
open Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.DirectionReadersDefs ChanTest.Fm2555StructureWitnesses
#check @baseCB -- from ChanTest.Fm2555OscReachabilityWitnesses
#check @carryNineRule -- from ChanTest.Fm2555OscReachabilityWitnesses
#check @carryNine_all8_and_cleanSplit_osc_reachable -- from ChanTest.Fm2555OscReachabilityWitnesses
#check @cleanSplitRule -- from ChanTest.Fm2555OscReachabilityWitnesses
#check @noCapRule -- from ChanTest.Fm2555OscReachabilityWitnesses
#check @noCap_osc_13segs -- from ChanTest.Fm2555OscReachabilityWitnesses
#check @sameLevel0_osc_flat_9segs -- from ChanTest.Fm2555OscReachabilityWitnesses
#check @sameLevelSearchLead0_osc_10segs -- from ChanTest.Fm2555OscReachabilityWitnesses
end S_ChanTest_Fm2555OscReachabilityWitnesses
section S_ChanTest_Fm2555StructureWitnesses
open ChanTest.Fm2555StructureWitnesses
open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Center
open Chan.Defs.Level Chan.Defs.Signal Chan.Proofs.CanonicalTower
open Chan.Proofs.DirectionReadersDefs Chan.Proofs.DirectionReadersStructure
#check @IsCanonical -- from ChanTest.Fm2555StructureWitnesses
#check @LivenessHyp_allThree -- from ChanTest.Fm2555StructureWitnesses
#check @LivenessHyp_open -- from ChanTest.Fm2555StructureWitnesses
#check @ValidDecomp -- from ChanTest.Fm2555StructureWitnesses
#check @carryNineRule -- from ChanTest.Fm2555StructureWitnesses
#check @d0FlatDecomp -- from ChanTest.Fm2555StructureWitnesses
#check @depth0_flat_price_ne_open -- from ChanTest.Fm2555StructureWitnesses
#check @firstPointConn -- from ChanTest.Fm2555StructureWitnesses
#check @firstPoint_allThree -- from ChanTest.Fm2555StructureWitnesses
#check @firstPoint_open -- from ChanTest.Fm2555StructureWitnesses
#check @flatSeg -- from ChanTest.Fm2555StructureWitnesses
#check @odd3_zigzag_flat_price_ne_open -- from ChanTest.Fm2555StructureWitnesses
#check @odd5_zigzag_lead_price_opp_open -- from ChanTest.Fm2555StructureWitnesses
#check @oscillationPoint_allThree -- from ChanTest.Fm2555StructureWitnesses
#check @oscillationPoint_price -- from ChanTest.Fm2555StructureWitnesses
#check @readClose -- from ChanTest.Fm2555StructureWitnesses
#check @readOpen -- from ChanTest.Fm2555StructureWitnesses
#check @readPriceBiasUp -- from ChanTest.Fm2555StructureWitnesses
#check @readPriceBiasUp_not_mirror -- from ChanTest.Fm2555StructureWitnesses
#check @shortest4_all_three_distinct -- from ChanTest.Fm2555StructureWitnesses
#check @shortest4_open_eq_price_ne_close -- from ChanTest.Fm2555StructureWitnesses
end S_ChanTest_Fm2555StructureWitnesses
section S_ChanTest_Fm2555TrendReachabilityWitnesses
open ChanTest.Fm2555TrendReachabilityWitnesses
open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Center
open Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.DirectionReadersDefs ChanTest.Fm2555StructureWitnesses ChanTest.Fm2555OscReachabilityWitnesses
#check @AltSeq -- from ChanTest.Fm2555TrendReachabilityWitnesses
#check @IsCanonical -- from ChanTest.Fm2555TrendReachabilityWitnesses
#check @ValidDecomp -- from ChanTest.Fm2555TrendReachabilityWitnesses
#check @carryNineRule -- from ChanTest.Fm2555TrendReachabilityWitnesses
#check @carryNine_default_and_cleanSplit_firstPoint_33segs -- from ChanTest.Fm2555TrendReachabilityWitnesses
#check @carryNine_requireEntry_all4_firstPoint_41segs -- from ChanTest.Fm2555TrendReachabilityWitnesses
#check @cleanSplitRule -- from ChanTest.Fm2555TrendReachabilityWitnesses
#check @seeded37Base -- from ChanTest.Fm2555TrendReachabilityWitnesses
end S_ChanTest_Fm2555TrendReachabilityWitnesses
