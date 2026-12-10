import ChanTest.SignalWitnesses

/-! # #2758 10a：同一个由规则实判、已确认的完成块，两种块内枢账使同切点三卖相反。
没有另接前缀或后缀；末个回抽段为观察 cut=10 的最后一个输入。 -/
namespace SignalCompleted
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open Chan.Audit.Separation.Fm82ThirdPoints

set_option maxHeartbeats 400000

def ps : List ℚ := [16,12,15,8,14,7,14,7,13,6,9]
def xs : List (Seg ℚ) := legs ps
def nines : BlockRule.{0} := carryNineRule CarryNineParams.default

/-- 同一次比较两侧共用 r；另在另一规则下整对重做。 -/
def rule (nine : Bool) : BlockRule.{0} := if nine then nines else noCapRule

def zA : Center ℚ := (Center.window? xs 0 9).get (by decide +kernel)
def zB : Center ℚ := (Center.window? xs 2 9).get (by decide +kernel)
def center (alt : Bool) := if alt then zB else zA

def block (alt : Bool) : Finished xs where
  first := 0
  stop := 9
  bounded := by decide +kernel
  centers := [center alt]
  inside := by cases alt <;> decide +kernel
  ordered := by cases alt <;> decide +kernel
  accounted := by cases alt <;> decide +kernel

def view (nine alt : Bool) : Decomposition ℚ where
  depth := 1
  rule := rule nine
  steps := xs
  marks := [0, 9]
  ledger :=
    { validMarks := by decide +kernel
      price := fun i => DirectedEndpoints.fromSeg xs[i.val]
      legal := by cases nine <;> decide +kernel
      completed := [block alt]
      aligned := rfl
      centers := [center alt]
      chronological := (block alt).ordered
      actual := by cases alt <;> decide +kernel
      respectsCuts := by cases alt <;> decide +kernel
      accounts := by
        intro b hb
        have he := List.mem_singleton.mp hb
        subst b
        cases alt <;> decide +kernel
      origin := 0
      originBounded := by decide +kernel }
  closingDir? := fun i => xs[i]?.map Seg.dir
  closingAtBase := fun h => by cases h

/-- 精确的规则读数：观察前缀内，该块为唯一期末候选，两套规则均已确认。
九段默认在第九段已完成时即给 rank 2；无上限规则等第十段回抽完成才给 rank 0。 -/
theorem cuts_are_real :
    xs.length = 10 ∧
    nines.ends 1 xs [] 0 = [(9,2)] ∧
    noCapRule.ends 1 xs [] 0 = [(9,0)] ∧
    nines.confirmed 1 (xs.take 8) [] 0 9 = false ∧
    nines.rank 1 (xs.take 9) [] 0 9 = some 2 ∧
    nines.confirmed 1 (xs.take 9) [] 0 9 = true ∧
    nines.confirmed 1 xs [] 0 9 = true ∧
    noCapRule.rank 1 (xs.take 9) [] 0 9 = none ∧
    noCapRule.confirmed 1 (xs.take 9) [] 0 9 = false ∧
    noCapRule.rank 1 xs [] 0 9 = some 0 ∧ noCapRule.confirmed 1 xs [] 0 9 = true := by
  decide +kernel

/-- 对任一所列规则，两账的段列、规则、深度、观察起点、切点、收笔和每段实际端点相同。 -/
theorem same_input (nine : Bool) :
    (view nine false).steps = (view nine true).steps ∧
    (view nine false).rule = (view nine true).rule ∧
    (view nine false).depth = 1 ∧ (view nine true).depth = 1 ∧
    (view nine false).origin = 0 ∧ (view nine true).origin = 0 ∧
    (view nine false).marks = [0,9] ∧ (view nine true).marks = [0,9] ∧
    (view nine false).closingDir? = (view nine true).closingDir? ∧
    (List.range 10).map (view nine false).prices? = (List.range 10).map (view nine true).prices? := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  cases nine <;> decide +kernel

/-- 两边均恰有一个完成盘整块，其块内唯一枢就是末切点实际读取的枢。 -/
theorem centers_from_completed (nine alt : Bool) :
    (view nine alt).ledger.completed = [block alt] ∧
    ((block alt).first, (block alt).stop) = (0,9) ∧
    (block alt).centers = [center alt] ∧
    classifyTrend (block alt) = some .consolidation ∧
    (view nine alt).ledger.centers = (block alt).centers ∧
    (view nine alt).recent 0 8 = some (center alt) ∧
    (view nine alt).recent 0 10 = some (center alt) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_,?_⟩ <;> cases alt <;> rfl

theorem same_cut_opposite (nine : Bool) :
    (zA.start,zA.stop,zA.core.lo,zA.core.hi) = (0,9,12,15) ∧
    (zB.start,zB.stop,zB.core.lo,zB.core.hi) = (2,9,8,14) ∧
    (view nine false).prices? 8 = some (13,6) ∧
    (view nine false).prices? 9 = some (6,9) ∧
    zA.thirdAt .down xs 8 = true ∧ zB.thirdAt .down xs 8 = false ∧
    thirdGeometry (view nine false) .down 10 = true ∧
    thirdGeometry (view nine true) .down 10 = false ∧
    phaseAt (view nine false) 8 = some .oscillation ∧
    phaseAt (view nine true) 8 = some .oscillation ∧
    phaseAt (view nine false) 10 = some .departure ∧
    phaseAt (view nine true) 10 = some .oscillation ∧
    isThirdSell (view nine false) 10 = true ∧
    isThirdSell (view nine true) 10 = false := by
  cases nine <;> decide +kernel

end SignalCompleted
#print axioms SignalCompleted.cuts_are_real
#print axioms SignalCompleted.same_input
#print axioms SignalCompleted.centers_from_completed
#print axioms SignalCompleted.same_cut_opposite
