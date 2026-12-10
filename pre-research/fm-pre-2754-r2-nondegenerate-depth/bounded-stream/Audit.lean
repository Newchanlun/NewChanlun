import Bounded
open Chan.Defs Chan.Defs.Limits Chan.Defs.Level Chan.Proofs.CanonicalTower
open R2.CanonDeep R2.StreamDepth Scratch.WF1M9RevLive
namespace R2.BoundedStream
/-- 原来趋于无穷的里程碑，现在全在同一上界下方。 -/
theorem milestones (d:Nat) : p (9^d)=3-1/(1+(5/2:ℚ)^d) := by
 unfold p;rw [UniversalStream.topPrice,chart,ite_eq_left (by positivity)]
/-- 压缩后的真实前缀在首发之前，每座局部规范塔都还没有这个身份。 -/
theorem absentEarly (k j n:Nat) (hn:n<clock k (j+1))
 (t:LocalCanonicalDecomp rule .firstSegment (mb n)) :
 ¬InCanonRow t.val.cuts (idAt k j) := by
 intro h
 have bd:=pairBound t h
 change j*width k+width k≤_ at bd
 rw [count] at bd
 have pos:=UniversalStream.width_pos k
 simp [clock,Nat.mul_add,Nat.mul_comm (width k) j] at hn
 omega
#print axioms absentEarly
#print axioms milestones
#eval [p 0,p 1,p 9,p 81]
end R2.BoundedStream
