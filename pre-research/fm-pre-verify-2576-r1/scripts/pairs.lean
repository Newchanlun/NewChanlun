import Chan.Proofs.DirectionReadersCoupling
import Chan.Proofs.DirectionReadersDefs
import Chan.Proofs.DirectionReadersReachability
import Chan.Proofs.DirectionReadersStructure
import ChanTest.Fm2555MatrixAndExtraWitnesses
import ChanTest.Fm2555BridgeFramesWitnesses
import ChanTest.Fm2555StructureWitnesses
import ChanTest.Fm2555TrendReachabilityWitnesses
import ChanTest.Fm2555JoinedFrameWitnesses
import ChanTest.Fm2555CouplingWitnesses
import ChanTest.Fm2555CasesWitnesses
import ChanTest.Fm2555OscReachabilityWitnesses
import Research2555.Defs
import Research2555.Cases
import Research2555.Structure
import Research2555.Reachability
import Research2555.Consistency
import Agreement
import Bounds
import BridgeFrames
import Delegate
import Domain
import Extra
import Joined
import JoinedFrame
import Mirror9
import More
import Next
import Probe
import Seeded
import build.BaselineReachability
import build.BaselineReachableTrend
import ChanTest.Closeout2320Witnesses
import Lean
open Lean Meta Elab Command
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
def relocate (e : Expr) := e.replace fun
  | .const n ls => if n == ``Research2555.Structure.ReaderMirrorEquiv then some (.const ``Chan.Proofs.DirectionReadersStructure.ReaderMirrorEquiv ls)
    else if n == ``Research2555.Structure.IsDualDecomp then some (.const ``Chan.Proofs.DirectionReadersStructure.IsDualDecomp ls)
    else none
  | _ => none
elab "#pair " a:ident b:ident : command => liftTermElabM do
  let ai ← getConstInfo a.getId
  let bi ← getConstInfo b.getId
  unless ai.levelParams.length == bi.levelParams.length do throwError "宇宙参数数目不同"
  let ls := ai.levelParams.map Level.param
  let x := mkConst a.getId ls
  let y := mkConst b.getId ls
  let tx ← inferType x
  let ty ← inferType y
  let ok ← withTransparency .all <| isDefEq (relocate tx) ty
  unless ok do throwError "不同：{a}，{b}"
  if a.getId.getString! == "frame_t" || a.getId.getString! == "frame_f" then
    unless ← withTransparency .all (isDefEq x y) do throwError "帧值不同：{a}，{b}"
  logInfo m!"相同：{a}，{b}"
#pair Research2555.firstPointWith_main_eq Chan.Proofs.DirectionReadersDefs.firstPointWith_main_eq
#pair Research2555.oscillationPointWith_main_eq Chan.Proofs.DirectionReadersDefs.oscillationPointWith_main_eq
#pair Research2555.confirmedOscBuyWith_main_eq Chan.Proofs.DirectionReadersDefs.confirmedOscBuyWith_main_eq
#pair Research2555.confirmedOscSellWith_main_eq Chan.Proofs.DirectionReadersDefs.confirmedOscSellWith_main_eq
#pair Research2555.livenessHypWith_main_iff Chan.Proofs.DirectionReadersDefs.livenessHypWith_main_iff
#pair Research2555.Structure.dir_flip_flip Chan.Proofs.DirectionReadersStructure.dir_flip_flip
#pair Research2555.Structure.dir_flip_inj Chan.Proofs.DirectionReadersStructure.dir_flip_inj
#pair Research2555.Structure.readOpen_mirror Chan.Proofs.DirectionReadersStructure.readOpen_mirror
#pair Research2555.Structure.readClose_mirror Chan.Proofs.DirectionReadersStructure.readClose_mirror
#pair Research2555.Structure.readPrice_mirror Chan.Proofs.DirectionReadersStructure.readPrice_mirror
#pair Research2555.Structure.readOpenClose_mirror Chan.Proofs.DirectionReadersStructure.readOpenClose_mirror
#pair Research2555.Structure.readOpenPrice_mirror Chan.Proofs.DirectionReadersStructure.readOpenPrice_mirror
#pair Research2555.Structure.readClosePrice_mirror Chan.Proofs.DirectionReadersStructure.readClosePrice_mirror
#pair Research2555.Structure.readAllThree_mirror Chan.Proofs.DirectionReadersStructure.readAllThree_mirror
#pair Research2555.Structure.oscillationPointWith_mirror Chan.Proofs.DirectionReadersStructure.oscillationPointWith_mirror
#pair Research2555.Structure.firstPointWith_mirror Chan.Proofs.DirectionReadersStructure.firstPointWith_mirror
#pair Research2555.Structure.firstPointNoConnDir_mirror Chan.Proofs.DirectionReadersStructure.firstPointNoConnDir_mirror
#pair Research2555.Structure.readPriceBiasUp_not_mirror ChanTest.Fm2555StructureWitnesses.readPriceBiasUp_not_mirror
#pair Research2555.Structure.depth0_close_eq_open Chan.Proofs.DirectionReadersStructure.depth0_close_eq_open
#pair Research2555.Structure.depth0_openClose_eq_open Chan.Proofs.DirectionReadersStructure.depth0_openClose_eq_open
#pair Research2555.Structure.seg_priceDir?_eq_open_iff Chan.Proofs.DirectionReadersStructure.seg_priceDir?_eq_open_iff
#pair Research2555.Structure.segment_toSeg_priceDir? Chan.Proofs.DirectionReadersStructure.segment_toSeg_priceDir?
#pair Research2555.Structure.depth0_all_seven_agree_of_aligned Chan.Proofs.DirectionReadersStructure.depth0_all_seven_agree_of_aligned
#pair Research2555.Structure.depth0_flat_price_ne_open ChanTest.Fm2555StructureWitnesses.depth0_flat_price_ne_open
#pair Research2555.Structure.tower_open_close_iff_odd Chan.Proofs.DirectionReadersStructure.tower_open_close_iff_odd
#pair Research2555.Structure.tower_seam_alternates Chan.Proofs.DirectionReadersStructure.tower_seam_alternates
#pair Research2555.Structure.tower_all_seven_agree_on_odd_aligned Chan.Proofs.DirectionReadersStructure.tower_all_seven_agree_on_odd_aligned
#pair Research2555.Structure.odd3_zigzag_flat_price_ne_open ChanTest.Fm2555StructureWitnesses.odd3_zigzag_flat_price_ne_open
#pair Research2555.Structure.odd5_zigzag_lead_price_opp_open ChanTest.Fm2555StructureWitnesses.odd5_zigzag_lead_price_opp_open
#pair Research2555.Structure.shortest4_all_three_distinct ChanTest.Fm2555StructureWitnesses.shortest4_all_three_distinct
#pair Research2555.Structure.shortest4_open_eq_price_ne_close ChanTest.Fm2555StructureWitnesses.shortest4_open_eq_price_ne_close
#pair Research2555.Structure.min_base_len_open_ne_close_block Chan.Proofs.DirectionReadersStructure.min_base_len_open_ne_close_block
#pair Research2555.Structure.min_base_len_oscillation_open_ne_close Chan.Proofs.DirectionReadersStructure.min_base_len_oscillation_open_ne_close
#pair Research2555.Reachability.sameLevel0_firstPoint_false Chan.Proofs.DirectionReadersReachability.sameLevel0_firstPoint_false
#pair Research2555.Reachability.sameLevelSearchLead0_firstPoint_false Chan.Proofs.DirectionReadersReachability.sameLevelSearchLead0_firstPoint_false
#pair Research2555.Reachability.sameLevelSearchLead1_firstPoint_false Chan.Proofs.DirectionReadersReachability.sameLevelSearchLead1_firstPoint_false
#pair Research2555.Reachability.sameLevel0_open_eq_close Chan.Proofs.DirectionReadersReachability.sameLevel0_open_eq_close
#pair Research2555.Reachability.noCap_firstPoint_false Chan.Proofs.DirectionReadersReachability.noCap_firstPoint_false
#pair Research2555.Reachability.searchLead_zigzag_len4_price_eq_close Chan.Proofs.DirectionReadersReachability.searchLead_zigzag_len4_price_eq_close
#pair Research2555.Reachability.sameLevel0_osc_flat_9segs ChanTest.Fm2555OscReachabilityWitnesses.sameLevel0_osc_flat_9segs
#pair Research2555.Reachability.noCap_osc_13segs ChanTest.Fm2555OscReachabilityWitnesses.noCap_osc_13segs
#pair Research2555.Reachability.sameLevelSearchLead0_osc_10segs ChanTest.Fm2555OscReachabilityWitnesses.sameLevelSearchLead0_osc_10segs
#pair Research2555.Reachability.carryNine_all8_and_cleanSplit_osc_reachable ChanTest.Fm2555OscReachabilityWitnesses.carryNine_all8_and_cleanSplit_osc_reachable
#pair Research2555.Reachability.carryNine_default_and_cleanSplit_firstPoint_33segs ChanTest.Fm2555TrendReachabilityWitnesses.carryNine_default_and_cleanSplit_firstPoint_33segs
#pair Research2555.Reachability.carryNine_requireEntry_all4_firstPoint_41segs ChanTest.Fm2555TrendReachabilityWitnesses.carryNine_requireEntry_all4_firstPoint_41segs
#pair Research2555.Consistency.firstPoint_oscillation_disjoint Chan.Proofs.DirectionReadersCoupling.firstPoint_oscillation_disjoint
#pair Research2555.Consistency.oscillation_buy_sell_disjoint Chan.Proofs.DirectionReadersCoupling.oscillation_buy_sell_disjoint
#pair Research2555.Consistency.firstPoint_buy_sell_disjoint Chan.Proofs.DirectionReadersCoupling.firstPoint_buy_sell_disjoint
#pair Research2555.Consistency.tower_even_next_open_eq Chan.Proofs.DirectionReadersCoupling.tower_even_next_open_eq
#pair Research2555.Consistency.oscillation_open_blocks_confirmation_on_even Chan.Proofs.DirectionReadersCoupling.oscillation_open_blocks_confirmation_on_even
#pair Research2555.Consistency.oscillation_close_guarantees_confirmation Chan.Proofs.DirectionReadersCoupling.oscillation_close_guarantees_confirmation
#pair Research2555.Consistency.firstPoint_leave_open_blocks_rebound_on_even Chan.Proofs.DirectionReadersCoupling.firstPoint_leave_open_blocks_rebound_on_even
#pair Research2555.Consistency.firstPoint_leave_close_guarantees_rebound Chan.Proofs.DirectionReadersCoupling.firstPoint_leave_close_guarantees_rebound
#pair Research2555.Consistency.osc_open_blocks_confirmed_witness ChanTest.Fm2555CouplingWitnesses.osc_open_blocks_confirmed_witness
#pair Research2555.Consistency.conn_open_price_vs_close_witness ChanTest.Fm2555CouplingWitnesses.conn_open_price_vs_close_witness
#pair Research2555.Consistency.leave_open_vs_divJudge_polarity_witness ChanTest.Fm2555CouplingWitnesses.leave_open_vs_divJudge_polarity_witness
#pair Research2555.Cases.case054_d0_all_agree ChanTest.Fm2555CasesWitnesses.case054_d0_all_agree
#pair Research2555.Cases.case054_d1_all_agree ChanTest.Fm2555CasesWitnesses.case054_d1_all_agree
#pair Research2555.Cases.case033_d1_all_agree ChanTest.Fm2555CasesWitnesses.case033_d1_all_agree
#pair Audit2555.Agreement.exactRow Chan.Proofs.DirectionReadersStructure.agreement_exactRow
#pair Audit2555.Bounds.three Chan.Proofs.DirectionReadersStructure.min_base_len_block_three
#pair Audit2555.Bounds.oscBounds Chan.Proofs.DirectionReadersStructure.oscillationPointWith_cut_bounds
#pair Audit2555.Bounds.nine Chan.Proofs.DirectionReadersStructure.min_base_len_oscillation_nine
#pair Audit2555.BridgeFrames.P33.history ChanTest.Fm2555BridgeFramesWitnesses.P33.history
#pair Audit2555.BridgeFrames.P33.frame_t ChanTest.Fm2555BridgeFramesWitnesses.P33.frame_t
#pair Audit2555.BridgeFrames.P33.verified_t ChanTest.Fm2555BridgeFramesWitnesses.P33.verified_t
#pair Audit2555.BridgeFrames.P49.history ChanTest.Fm2555BridgeFramesWitnesses.P49.history
#pair Audit2555.BridgeFrames.P49.frame_t ChanTest.Fm2555BridgeFramesWitnesses.P49.frame_t
#pair Audit2555.BridgeFrames.P49.verified_t ChanTest.Fm2555BridgeFramesWitnesses.P49.verified_t
#pair Audit2555.Delegate.concrete ChanTest.Fm2555OscReachabilityWitnesses.sameLevelSearchLead1_delegate_osc_11segs
#pair Audit2555.Domain.c9ImpliesC8 Chan.Proofs.DirectionReadersDefs.c9_implies_c8
#pair Audit2555.Domain.c9EqC8 Chan.Proofs.DirectionReadersDefs.c9_eq_c8
#pair Audit2555.Extra.negativeCases ChanTest.Fm2555MatrixAndExtraWitnesses.extra_negativeCases
#pair Audit2555.Extra.sellAbsent ChanTest.Fm2555MatrixAndExtraWitnesses.extra_sellAbsent
#pair Audit2555.Extra.table ChanTest.Fm2555MatrixAndExtraWitnesses.extra_combinationTable
#pair Audit2555.Extra.f2Deep ChanTest.Fm2555MatrixAndExtraWitnesses.extra_f2Deep
#pair Audit2555.Extra.independentHistory ChanTest.Fm2555MatrixAndExtraWitnesses.extra_independentHistory
#pair Audit2555.Joined.history ChanTest.Fm2555TrendReachabilityWitnesses.seeded_joined_79segs_history
#pair Audit2555.Joined.witness_t ChanTest.Fm2555TrendReachabilityWitnesses.seeded_mayIncludeFirst_t_joined_79segs
#pair Audit2555.Joined.witness_f ChanTest.Fm2555TrendReachabilityWitnesses.seeded_mayIncludeFirst_f_joined_79segs
#pair Audit2555.JoinedFrame.history ChanTest.Fm2555JoinedFrameWitnesses.history
#pair Audit2555.JoinedFrame.frame_t ChanTest.Fm2555JoinedFrameWitnesses.frame_t
#pair Audit2555.JoinedFrame.verified_t ChanTest.Fm2555JoinedFrameWitnesses.verified_t
#pair Audit2555.JoinedFrame.frame_f ChanTest.Fm2555JoinedFrameWitnesses.frame_f
#pair Audit2555.JoinedFrame.verified_f ChanTest.Fm2555JoinedFrameWitnesses.verified_f
#pair Audit2555.Mirror9.c9Mirror Chan.Proofs.DirectionReadersStructure.c9_mirror
#pair Audit2555.More.biasNotMirror ChanTest.Fm2555StructureWitnesses.readPriceBiasUp_not_mirrorEquiv
#pair Audit2555.More.netMirror Chan.Proofs.DirectionReadersStructure.net_mirror
#pair Audit2555.Next.restore ChanTest.Fm2555CouplingWitnesses.osc_next_restore_23segs
#pair Audit2555.grids ChanTest.Fm2555MatrixAndExtraWitnesses.probe_osc_grids
#pair Audit2555.twoWindows ChanTest.Fm2555MatrixAndExtraWitnesses.probe_conn_twoWindows
#pair Audit2555.Seeded.witness_t ChanTest.Fm2555TrendReachabilityWitnesses.seeded_mayIncludeFirst_t_firstPoint_37segs
#pair Audit2555.Seeded.witness_f ChanTest.Fm2555TrendReachabilityWitnesses.seeded_mayIncludeFirst_f_firstPoint_37segs
#pair Audit2320.reachableOscillation ChanTest.Closeout2320Witnesses.oscillationBuy_flip_reachable
#pair Audit2320Trend.flipReachable ChanTest.Closeout2320Witnesses.trendFirstBuy_flip_reachable
#pair Audit2320Trend.canon ChanTest.Closeout2320Witnesses.trendTower_canonical_valid

open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Signal
example (d : Decomposition Int) (dd : Decomposition (OrderDual Int)) :
  Research2555.Structure.IsDualDecomp d dd ↔ Chan.Proofs.DirectionReadersStructure.IsDualDecomp d dd :=
  ⟨fun h => ⟨h.1,h.2,h.3,h.4,h.5,h.6,h.7⟩, fun h => ⟨h.1,h.2,h.3,h.4,h.5,h.6,h.7⟩⟩
example {P : Type u} [LinearOrder P] (d : Decomposition P) (dd : Decomposition (OrderDual P)) :
  Research2555.Structure.IsDualDecomp d dd ↔ Chan.Proofs.DirectionReadersStructure.IsDualDecomp d dd :=
  ⟨fun h => ⟨h.1,h.2,h.3,h.4,h.5,h.6,h.7⟩, fun h => ⟨h.1,h.2,h.3,h.4,h.5,h.6,h.7⟩⟩
example {P : Type u} [LinearOrder P] (r : Research2555.DirReader P) (rd : Research2555.DirReader (OrderDual P)) :
  Research2555.Structure.ReaderMirrorEquiv r rd ↔ Chan.Proofs.DirectionReadersStructure.ReaderMirrorEquiv r rd :=
  ⟨fun h d dd hh => h d dd ⟨hh.1,hh.2,hh.3,hh.4,hh.5,hh.6,hh.7⟩,
   fun h d dd hh => h d dd ⟨hh.1,hh.2,hh.3,hh.4,hh.5,hh.6,hh.7⟩⟩
example : IsCanonical Audit2320.tower = true ∧ ValidDecomp Audit2320.tower = true := ChanTest.Closeout2320Witnesses.oscillationTower_canonical_valid
