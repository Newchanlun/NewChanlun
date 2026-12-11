import NDDepth
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level
open R2.CanonDeep R2.Nested R2.Directional R2.WholeDeep R2.Whole
namespace R2.ND.Consumer
/-- 接收者可直接取真实左右窗口和账：二子都反映实际净向，父启止没有补切，四个枢并非另选。 -/
theorem unpackTrio {xs:List (Seg ℚ)} {a b c:Nat} {k:TrendKind} (u:Trio xs a b c k):
 u.l.first=a ∧ u.l.stop=b ∧ u.r.first=b ∧ u.r.stop=c ∧ u.g.first=a ∧ u.g.stop=c ∧
 u.g.centers=u.l.centers++u.r.centers ∧ classifyTrend u.g=some k :=by
 have ls:=u.ls;have rs:=u.rs
 unfold sameTrend at ls rs;rw [u.ltgt] at ls;rw [u.rtgt] at rs
 obtain ⟨la,lb,_⟩:=R2.Interval.search_sound ls
 obtain ⟨rb,rc,_⟩:=R2.Interval.search_sound rs
 obtain ⟨ga,gc,gl,_⟩:=fixed_hit u.pg
 exact ⟨la,lb,rb,rc,ga,gc,gl,u.gk⟩
theorem d3 :
 stageAt (tape 9263) 3=some ⟨[seg (100,(36191/64:ℚ)) 0 9261],[0,9261]⟩ ∧
 SignedRow 0 441 (geo 3 0) ∧ SignedRow 1 21 (geo 3 1) ∧ SignedRow 2 1 (geo 3 2) ∧
 stageAt (tape 9263) 1=some (geo 3 1) ∧ stageAt (tape 9263) 2=some (geo 3 2) :=by
 have top:100+amplitude 3=(36191/64:ℚ):=by norm_num [amplitude]
 have p:=(allNestedSameTicks.2 3).1
 rw [top] at p
 exact ⟨p,(rowAt 3 0 (by decide)).1,(rowAt 3 1 (by decide)).1,(rowAt 3 2 (by decide)).1,stageExact 3 1 (by decide),stageExact 3 2 (by decide)⟩
/-- 取中层第二个实际父：两个下跌子吞成下跌父；相应 raw 子界为 441、651、882。 -/
theorem middleDown :
 let s:=geo 3 1
 ∃ (bank ps:List (Finished s.items)) (u:Trio s.items 21 31 42 .downtrend),
  result 1 s=some (evens 0 21,ps) ∧ bank[2]?=some u.l ∧ bank[3]?=some u.r ∧ ps[1]?=some u.g ∧
  s.raw[21]?=some 441 ∧ s.raw[31]?=some 651 ∧ s.raw[42]?=some 882 ∧
  u.g.centers=u.l.centers++u.r.centers ∧ target s.items 21 42=some .downtrend:=by
 intro s
 obtain ⟨bank,ps,_,actual,_,_,_,every⟩:=d3.2.2.1.ledger
 obtain ⟨u,l,r,g,_⟩:=every 1 (by decide)
 exact ⟨bank,ps,u,actual,l,r,g,by decide +kernel,by decide +kernel,by decide +kernel,(fixed_hit u.pg).2.2.1,u.gtgt⟩
#print axioms R2.ND.allNestedSameTicks
#print axioms unpackTrio
#print axioms d3
#print axioms middleDown
end R2.ND.Consumer
