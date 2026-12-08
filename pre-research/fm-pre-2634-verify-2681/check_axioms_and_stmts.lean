import ChanLab.Proved.Tower.Prefix
import ChanLab.Proved.Tower.PrefixCases

-- 1. 核对全部 42 条新增台账声明的公理依赖
#print axioms ChanLab.Tower.ascend_chain
#print axioms ChanLab.Tower.ascend_prefix
#print axioms ChanLab.Tower.bottom_map_raw
#print axioms ChanLab.Tower.bottom_raw_prefix
#print axioms ChanLab.Tower.canonicalCuts_head
#print axioms ChanLab.Tower.canonicalCuts_head_confirmed_prefix
#print axioms ChanLab.Tower.canonicalCuts_stable_nocap
#print axioms ChanLab.Tower.canonicalCuts_stable_of_total
#print axioms ChanLab.Tower.canonicalCuts_stable_same0
#print axioms ChanLab.Tower.carry_unconfirmed_cut_rewritten
#print axioms ChanLab.Tower.carry_unconfirmed_tower_rewritten
#print axioms ChanLab.Tower.coarsen_mapM_exists
#print axioms ChanLab.Tower.coarsen_of_prefix
#print axioms ChanLab.Tower.confirmedCutsGo_eq_canonicalCutsGo
#print axioms ChanLab.Tower.confirmedCutsGo_stable
#print axioms ChanLab.Tower.confirmedCuts_head
#print axioms ChanLab.Tower.confirmedCuts_prefix_canonicalCuts
#print axioms ChanLab.Tower.confirmedCuts_stable
#print axioms ChanLab.Tower.confirmedCuts_stable_carry
#print axioms ChanLab.Tower.confirmedRow_eq_walkRow_nocap
#print axioms ChanLab.Tower.confirmedRow_eq_walkRow_same0
#print axioms ChanLab.Tower.confirmedRow_mono
#print axioms ChanLab.Tower.confirmedRow_prefix_walkRow
#print axioms ChanLab.Tower.confirmedRow_stable_carry
#print axioms ChanLab.Tower.confirmedRow_stable_nocap
#print axioms ChanLab.Tower.confirmedRow_stable_same0
#print axioms ChanLab.Tower.confirmedWalk_cases
#print axioms ChanLab.Tower.confirmedWalk_eq_walkRow
#print axioms ChanLab.Tower.confirmedWalk_geometry
#print axioms ChanLab.Tower.confirmedWalk_prefix_walkRow
#print axioms ChanLab.Tower.confirmedWalk_stable
#print axioms ChanLab.Tower.confirmed_upper_prefix
#print axioms ChanLab.Tower.getElem?_of_prefix
#print axioms ChanLab.Tower.good_bottom
#print axioms ChanLab.Tower.mapM_prefix
#print axioms ChanLab.Tower.map_prefix
#print axioms ChanLab.Tower.nocap_total
#print axioms ChanLab.Tower.same0_total
#print axioms ChanLab.Tower.walkRow_cons
#print axioms ChanLab.Tower.walkRow_geometry
#print axioms ChanLab.Tower.winners_stable
#print axioms ChanLab.Tower.zip_prefix

-- 2. 打印 10 条核心定理的完整内核签名（含显式全限定名称检查）
set_option pp.all true in
#check @ChanLab.Tower.confirmedRow_prefix_walkRow
set_option pp.all true in
#check @ChanLab.Tower.confirmedRow_mono
set_option pp.all true in
#check @ChanLab.Tower.confirmedCuts_stable
set_option pp.all true in
#check @ChanLab.Tower.canonicalCuts_stable_of_total
#check @ChanLab.Tower.confirmedRow_stable_carry
#check @ChanLab.Tower.confirmedCuts_stable_carry
#check @ChanLab.Tower.canonicalCuts_stable_nocap
#check @ChanLab.Tower.canonicalCuts_stable_same0
#check @ChanLab.Tower.carry_unconfirmed_cut_rewritten
#check @ChanLab.Tower.carry_unconfirmed_tower_rewritten

-- 3. 独立 #eval 核对反面见证两条折线
open Chan.Defs.Level ChanLab.Tower in
#eval do
  let r := carryNineRule CarryNineParams.default
  let s := rewriteShortSeq
  let l := rewriteLongSeq
  IO.println s!"short.len={s.items.length} long.len={l.items.length} isPrefix={s.items.isPrefixOf l.items}"
  IO.println s!"short walkRow={walkRow r 0 s.items [] 0} confirmedRow={confirmedRow r 0 s.items}"
  IO.println s!"long  walkRow={walkRow r 0 l.items [] 0} confirmedRow={confirmedRow r 0 l.items}"
  IO.println s!"short canonicalCuts={canonicalCuts r .firstSegment s} confirmedCuts={confirmedCuts r .firstSegment s}"
  IO.println s!"long  canonicalCuts={canonicalCuts r .firstSegment l} confirmedCuts={confirmedCuts r .firstSegment l}"
