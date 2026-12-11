import FeedbackTiles
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Order Chan.Defs.Limits
open Chan.Proofs.InterfaceLaws Chan.Proofs.CanonicalTower ChanLab.Tower ChanLab.Signal
open R2.Directional R2.CanonDeep R2.StreamDepth R2.UniversalStream
namespace R2.Feedback
variable {P : Type _} [LinearOrder P]

theorem travel_snoc (p : CenterPolicy) (k : Nat) (s : Stage P) (d : Nat) :
    travel p k s (d+1) = (travel p k s d).bind (feed p (k+d)) := by
  induction d generalizing k s with
  | zero => simp [travel]
  | succ d ih =>
    simp only [travel,Option.bind_assoc]
    apply congrArg
    funext t
    change travel p (k+1) t (d+1) = _
    simpa [Nat.add_assoc,Nat.add_comm, Nat.add_left_comm] using ih (k+1) t

theorem journey (pol : CenterPolicy) (k h level n step : Nat) (hn : 0<n) (hp : 0<step) :
    travel pol level (st (edge h) (width k*n) step) k =
      some (st (edge (h+k)) (9*n) (9^k*step)) := by
  induction k generalizing level h step with
  | zero => simp [width,travel]
  | succ k ih =>
    rw [width_next,Nat.mul_assoc]
    have hw : 0<width k*n := Nat.mul_pos (width_pos _) hn
    rw [travel,self h,tileFeed pol _ (strict _ _) hw hp,Option.bind_some]
    rw [ih (h+1) (level+1) (9*step) (by omega)]
    rw [show h+(k+1)=(h+1)+k by omega,pow_succ,Nat.mul_assoc]

/-- 同一无限行情；先真的递归执行 k 次，再读取实际到达的阶段，并再升一次；
    显示阶段（包括每个价段所有字段、来源和原始边界）与规范构造相等。 -/
theorem infiniteMarket (pol : CenterPolicy) (k N : Nat) (hn : 0<N) :
    let start := Stage.bottom (base (clock k N))
    let level := st (edge k) (9*N) (9^k)
    let upper := st (edge (k+1)) N (width k)
    travel pol 0 start k = some level ∧
    travel pol 0 start (k+1) = some upper ∧
    0 :: localEnds pol k level = marks N 9 ∧
    project level (0 :: localEnds pol k level) = marks N (width k) ∧
    (confirmedCuts rule .firstSegment (base (clock k N)))[k]? = some (marks N (width k)) ∧
    ∀ j<N, ∃ g : Finished (level.items.take (9*j+9)),
      readBlock pol level.items (9*j) (9*j+9) = some ⟨.directed,[g]⟩ ∧
      g.first=9*j ∧ g.stop=9*j+9 ∧
      level.raw[g.first]?=some (idAt k j).first ∧ level.raw[g.stop]?=some (idAt k j).stop ∧
      target level.items g.first g.stop=some (if j%2=0 then .uptrend else .downtrend) ∧
      classifyTrend g=some (if j%2=0 then .uptrend else .downtrend) := by
  intro start level upper
  have eh : travel pol 0 start k = some level := by
    dsimp only [start,level];rw [bottomAt];simpa using journey pol k 0 0 N 1 hn (by decide)
  have widthEq : width k=9*9^k := by simp [width,pow_succ,Nat.mul_comm]
  have eq : level = st (fine (edge (k+1))) (9*N) (9^k) := by dsimp only [level];rw [self k]
  have hp : 0<9^k := by positivity
  have f := tileFeed pol _ (strict (k+1) N) hn hp k
  have loc : 0 :: localEnds pol k level = marks N 9 := eq ▸ cellsKeepAll pol _ (strict (k+1) N) hp k
  have as := ascendRow (edge (k+1)) hn hp (strict _ N)
  have raw := (ascend_info _ _ _ _ as).2
  refine ⟨eh,?_,loc,?_,confirmedAt k N hn,?_⟩
  · rw [travel_snoc,eh,Option.bind_some,Nat.zero_add,eq,f]; simp only [upper,widthEq]
  · rw [loc,eq,widthEq]; exact raw.symm
  · intro j hj
    obtain ⟨g,got,ga,gb,gRa,gRb,kind⟩ := (sameMarket pol k N hn).2.2 j hj
    refine ⟨g,got,ga,gb,gRa,gRb,?_,kind⟩
    rw [ga,gb,eq]
    unfold target
    have co := coarsenCell (strict (k+1) N j hj)
      (xs:=(st (fine (edge (k+1))) (9*N) (9^k)).items) (by simp [st,items];omega)
      (slice9 (edge (k+1)) hj (9^k))
    rw [co];exact (netSeg _ (strict _ N j hj) _ _).trans (congrArg some (alternatingKind _ j))

#print axioms journey
#print axioms infiniteMarket
end R2.Feedback
