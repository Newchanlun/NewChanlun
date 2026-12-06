import Lean
import ChanExplore.PenBridgeSegLand
open Lean
set_option pp.fullNames true
set_option pp.universes true
#check @ChanExplore.PenBridgeCore.parsePens_isChain_links
#check @ChanExplore.PenBridgeCore.parsePens_isChain_dir_links
#check @ChanExplore.PenBridgeCore.penPivots_isChain_validPenPair
#check @ChanExplore.PenBridgeCore.parsePens_advances
#check @ChanExplore.PenBridgeCore.parsePens_bidirectional_fits
#check @ChanExplore.PenBridgeCore.connectPivots_advances_and_length
#check @ChanExplore.PenBridgeCore.segmentBase_eq_nil_of_le
#check @ChanExplore.PenBridgeSegLand.parsePens_isChain_fm33_links
#check @ChanExplore.PenBridgeSegLand.parsePens_fm33_geometry
#check @ChanExplore.PenBridgeSegLand.parsePens_klineNormalize_fm33_geometry
#check @ChanExplore.PenBridgeSegLand.pipeline_main_rawValid_and_extrema
#check @ChanExplore.PenBridgeSegLand.pipeline_main_wellformed_and_m4_exact
#check @ChanExplore.PenBridgeSegLand.pipeline_main_deterministic
#check @ChanExplore.PenBridgeSegLand.pipeline_main_confirmed_stable_pen_prefix
#check @ChanExplore.PenBridgeSegLand.pipeline_main_confirmed_stable_kline_of_pen_prefix
#eval show MetaM Unit from do
  let e ← getEnv
  for n in [`Chan.Defs.Base.parsePens, `Chan.Defs.Base.penPivots, `Chan.Defs.Base.connectPivots, `Chan.Defs.Base.klineNormalize, `Chan.Defs.Base.segmentBase, `Chan.Defs.Base.PenRule, `Chan.Defs.Base.PenTiePolicy, `Chan.Defs.Base.ValidPenPair, `FM33.links, `FM33.geometry] do
    let some j := e.getModuleIdxFor? n | throwError "缺常量 {n}"
    IO.println s!"归属 {n} {e.header.moduleNames[j.toNat]!}"
