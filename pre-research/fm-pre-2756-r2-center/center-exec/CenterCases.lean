import CenterPort
import Frozen60Input
import Witness
import ChanTest.CenterBasicsWitnesses
import ChanTest.CarryNineWitnesses
namespace R2.CenterExecCases
open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Center Chan.Defs.Level Chan.Exec
open Chan.Proofs.CanonicalTower ChanTest.Fm60bKernelCases
open ChanTest.CenterBasicsWitnesses ChanTest.CarryNineWitnesses Chan.Audit.Separation.Fm60bLegacyTally
set_option maxRecDepth 6000
/-- 冻结 E04.thirdSell4077_N 的第三个读数：第 4 段离开，第 5 段回试，读到第 6 段才可报告。 -/
theorem e04Exec:
 windowThird? b057p6.items 1 5 .down 4=some true ∧
 ((window? b057p6.items 1 5).map (fun z=>z.departureIndex? .down b057p6.items))=some (some 4) ∧
 windowThird? (b057p6.items.take 5) 1 5 .down 4=some false ∧
 windowThird? b057p6.items 1 5 .up 4=some false ∧
 legacyTally b057p6.items=(2,0,0) ∧ eventTally b057p6.items=(1,0,0):=by
 obtain ⟨_,_,_,_,_,counts⟩:=R2.Event60.E04_two_seeds_one_event
 refine ⟨?_,by decide +kernel,by decide +kernel,by decide +kernel,counts⟩
 rw [windowThird_spec];decide +kernel
/-- 种子后两个候选都能形成几何形状时仍择早；三段窗内第 2 个下标不越过 gate 3。 -/
theorem thresholdAndFirst:
 (CenterAcc.ofWindow? xsSeedOnly 0 3).map (fun a=>(a.shapeAt .up xsSeedOnly 2,
     a.thirdAtGate 2 .up xsSeedOnly 2,a.thirdAt .up xsSeedOnly 2,a.thirdAt .up xsSeedOnly 3))=some (true,true,false,false) ∧
 (CenterAcc.ofWindow? xsTwoShapes 0 4).map (fun a=>(a.shapeAt .up xsTwoShapes 3,
     a.shapeAt .up xsTwoShapes 4,a.thirdAt .up xsTwoShapes 3,a.thirdAt .up xsTwoShapes 4))=some (true,true,true,false):=by decide +kernel
/-- 第一个几何候选尚在成核三段内时，不能让门后第二个候选接管。
    对照另一个居于 stop 的合法向上跳空，确保第二个位置并非一概为假。 -/
theorem noReplacementAtGate:
 let early:=xsSeedOnly++[sg .down 21 24 (by decide) 4]
 let gap:=polyNat [1,4,2,3]++[sg .up 5 8 (by decide) 3,sg .down 6 8 (by decide) 4]
 (CenterAcc.ofWindow? early 0 3).map (fun a=>(a.shapeAt .up early 2,a.shapeAt .up early 3,
    a.thirdAt .up early 2,a.thirdAt .up early 3))=some (true,true,false,false) ∧
 (CenterAcc.ofWindow? gap 0 3).map (fun a=>(a.shapeAt .up gap 2,a.shapeAt .up gap 3,
    a.thirdAt .up gap 3))=some (false,true,true) ∧ windowThird? (polyNat [0,1,2,3]) 0 3 .up 3=none:=by decide +kernel
/-- 收盘价（上向回试的尾端）恰为核下沿仍触核；回试只改低一档才触发三卖。
附带三个不同失败入口：不足三段、越界、不相交延伸。 -/
theorem touchAndBounds:
 (xs054[5]?.map (fun s=>s.exit))=some 12 ∧ (xs054'[5]?.map (fun s=>s.exit))=some 11 ∧
 windowThird? xs054 0 5 .down 4=some false ∧ windowThird? xs054' 0 5 .down 4=some true ∧
 (CenterAcc.ofWindow? xs054 0 6).isSome=true ∧ (CenterAcc.ofWindow? xs054' 0 6).isSome=false ∧
 windowThird? xs054 1 3 .down 4=none ∧ windowThird? xs054 0 9 .down 4=none ∧ windowThird? xs054 0 8 .down 6=none:=by decide +kernel
/-- 回试收在 11 仍不足以触发：其最高价若仍碰到核下沿 12，正式判定为假。 -/
theorem onlyCloseNotEnough:
 let back:Seg Nat:=Seg.ofBounds .up ⟨6,12,by decide⟩ ⟨5,5,by decide⟩ 6 11 (by decide) (by decide)
 windowThird? (xs054.set 5 back) 0 5 .down 4=some false ∧ back.exit=11:=by decide +kernel
/-- 不能把已经缓存的窗口用于另一份历史。人为改写覆盖段，但保留离开段、回试段和价格门几何。 -/
theorem changedCover:
 let xs:=b057p6.items
 let other:=xs.set 1 (xs[0]'(by decide +kernel))
 (Center.window? xs 1 5).map (fun z=>((CenterAcc.ofCenter z).thirdAt .down other 4,
    execThirdAt z .down other 4,z.thirdAt .down other 4))=some (true,false,false):=by decide +kernel
/-- 附录八的真实扩张分支与改用全包络会误判的负控；不是模拟一个不受主线消费的独立标志。 -/
theorem appendix8:
 ((CenterAcc.ofWindow? pullback7Segs 0 4).bind fun a=>(CenterAcc.ofWindow? pullback7Segs 4 7).map
    (fun b=>(a.thirdAt .down pullback7Segs 3,relPos a.zZone b.zZone)))=some (true,.expansionDown) ∧
 earlyTimingPullback pullback7Segs 0 7=true ∧ carryScore CarryNineParams.default pullback7Segs [] 0 7=some 2 ∧
 ((CenterAcc.ofWindow? standardUp7Segs 0 4).bind fun a=>(CenterAcc.ofWindow? standardUp7Segs 4 7).map
    (fun b=>relPos a.zZone b.zZone))=some .separatedUp ∧
 ((Center.window? standardUp7Segs 0 4).bind fun a=>(Center.window? standardUp7Segs 4 7).map
    (fun b=>relPos a.zone b.zone))=some .expansionUp ∧ earlyTimingPullback standardUp7Segs 0 7=false:=by
 obtain ⟨pos,score,_⟩:=pullback_witness_third_and_zZone
 exact ⟨by decide +kernel,pos,score,by decide +kernel,by decide +kernel,by decide +kernel⟩
#print axioms e04Exec
#print axioms thresholdAndFirst
#print axioms noReplacementAtGate
#print axioms onlyCloseNotEnough
#print axioms touchAndBounds
#print axioms changedCover
#print axioms appendix8
end R2.CenterExecCases
