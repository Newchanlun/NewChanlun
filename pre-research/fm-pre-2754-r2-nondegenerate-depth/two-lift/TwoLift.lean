import Chan.Proofs.CanonicalTowerExistence
import Chan.Proofs.TrendTypeBasics
import Chan.Proofs.CenterBasics
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Order Chan.Defs.Center
open Chan.Proofs.CanonicalTower Chan.Proofs.TrendTypeBasics Chan.Proofs.CenterBasics
namespace R2.TwoLift

/-- 同一九段替换单元。向下子段取其镜像；方向和价格不另行指定。 -/
def motif : List Nat := [0,3,1,3,2,8,6,8,7,10]
def interp (a b t : Nat) : Nat := if a ≤ b then 10*a + (b-a)*t else 10*a - (a-b)*t
def inflate (ps : List Nat) : List Nat :=
  (ps.take 1).map (10*·) ++ (ps.zip ps.tail).flatMap fun ab =>
    motif.tail.map (interp ab.1 ab.2)
def priceWord := inflate motif
abbrev xx := prices priceWord
def zz : Zigzag Nat := ⟨⟨xx, by decide +kernel⟩,by decide +kernel⟩
def base := Stage.bottom zz.val
def raw0 := (List.range 10).map (9*·)
def raw1 := [0,81]
def firstStep := base.ascend .firstSegment raw0
def level1 := (firstStep.get (by decide +kernel)).2
def lastStep := level1.ascend .firstSegment raw1
def level2 := (lastStep.get (by decide +kernel)).2

/-- 原始坐标与本层坐标分别核验，第二次 ascend 的输入直接是第一次的输出。 -/
theorem twoSteps :
    firstStep = some (raw0,level1) ∧ lastStep = some ([0,9],level2) ∧
    realize .firstSegment base [raw0,raw1] = some ([(base,raw0),(level1,[0,9])],level2) := by
  refine ⟨rfl,rfl,rfl⟩

theorem strictBase : ∀ s ∈ xx, s.entry ≠ s.exit ∧ s.entry=s.zigStart ∧ s.exit=s.zigEnd := by decide +kernel
theorem measuredProjection :
    xx.length = 81 ∧ level1.items.length = 9 ∧ level2.items.length = 1 ∧
    level1.raw = raw0 ∧ level2.raw = raw1 ∧
    level1.items.map (fun s => (s.entry,s.exit,s.range.lo,s.range.hi,s.source.first,s.source.last)) =
    [(0,30,0,30,0,9),(30,10,10,30,9,18),(10,30,10,30,18,27),
     (30,20,20,30,27,36),(20,80,20,80,36,45),(80,60,60,80,45,54),
     (60,80,60,80,54,63),(80,70,70,80,63,72),(70,100,70,100,72,81)] ∧
    level2.items.map (fun s => (s.entry,s.exit,s.range.lo,s.range.hi,s.source.first,s.source.last)) =
    [(0,100,0,100,0,81)] := by exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem windowStop {P : Type} [LinearOrder P] {xs : List (Seg P)} {i j : Nat} {c : Center P}
    (h : Center.window? xs i j = some c) : c.start = i ∧ c.stop = j ∧ xs.extract i j = c.cover := by
  obtain ⟨h0,h1,h2⟩ := win_fields h
  obtain ⟨hs,_⟩ := window?_cover h
  have hl := congrArg List.length h0
  simp only [List.extract,List.length_take,List.length_drop] at hl
  exact ⟨hs,by unfold Center.stop; omega,h0⟩

/-- 层无关的区间证书：三段窗位于相对 [0,3)、[5,8)，共同盖住全部可成核的三段窗。
只依据主线 window?、Finished、classifyTrend，证书选取不使用输入层号。 -/
def tile? {P : Type} [LinearOrder P] (xs : List (Seg P)) (i : Nat) : Option (Finished xs) :=
  if len : i+9 ≤ xs.length then
    match ha : Center.window? xs i (i+3), hb : Center.window? xs (i+5) (i+8) with
    | some a, some b =>
      have ⟨ha0,ha1,ha2⟩ := windowStop ha
      have ⟨hb0,hb1,hb2⟩ := windowStop hb
      some {
        first := i
        stop := i+9
        bounded := ⟨by omega,len⟩
        centers := [a,b]
        inside := by
          intro c hc
          rcases (show c=a ∨ c=b by simpa using hc) with rfl | rfl <;>
            simp [ha0,ha1,ha2,hb0,hb1,hb2]
        ordered := by simp [ha1,hb0,hb1]
        accounted := by
          intro k _ h1 h2 _
          simp [ha0,ha1,hb0,hb1]
          omega }
    | _, _ => none
  else none

def read {P : Type} [LinearOrder P] {xs : List (Seg P)} (b : Finished xs) :=
  (b.first,b.stop,classifyTrend b)

def baseOffsets := (List.range 9).map (9*·)
def bottomPackets := baseOffsets.mapM (tile? base.items)
def upperPackets := [0].mapM (tile? level1.items)
def bottomBlocks : List (Finished base.items) := bottomPackets.get (by decide +kernel)
def upperBlocks : List (Finished level1.items) := upperPackets.get (by decide +kernel)

/-- 既有投影的完成块分类，而非每层各换一条规则。 -/
theorem exactKinds :
    bottomBlocks.map read =
    [(0,9,some .uptrend),(9,18,some .downtrend),(18,27,some .uptrend),
     (27,36,some .downtrend),(36,45,some .uptrend),(45,54,some .downtrend),
     (54,63,some .uptrend),(63,72,some .downtrend),(72,81,some .uptrend)] ∧
    upperBlocks.map read = [(0,9,some .uptrend)] := by decide +kernel

def centersOf {P : Type} [LinearOrder P] {xs : List (Seg P)} (b : Finished xs) :=
  b.centers.map (fun z => (z.start,z.stop,z.zZone.hull.lo,z.zZone.hull.hi))
theorem nestedActualCenters :
    bottomBlocks[0]?.map centersOf = some [(0,3,0,9),(5,8,18,24)] ∧
    upperBlocks[0]?.map centersOf = some [(0,3,0,30),(5,8,60,80)] := by decide +kernel

/-- 直接接现有 IsClassifiedChain：每一层各自从 0 铺到末端，没有跳过连接块；
切点与同一个 Stage.ascend 的连续端点逐项相同。 -/
theorem rowWitness :
    IsClassifiedChain base.items bottomBlocks ∧ IsClassifiedChain level1.items upperBlocks ∧
    bottomBlocks.map (fun b => (b.first,b.stop)) = raw0.zip raw0.tail ∧
    upperBlocks.map (fun b => (b.first,b.stop)) = [(0,9)] := by
  unfold IsClassifiedChain
  decide +kernel

/-- 各个已分类完成走势的涨跌方向，也是升层后真实段的方向和严格净价方向。 -/
def netTrend (s : Seg Nat) : Option TrendKind :=
  if s.entry < s.exit then some .uptrend else if s.exit < s.entry then some .downtrend else none
def segmentTrend (s : Seg Nat) : Option TrendKind :=
  some (match s.dir with | .up => .uptrend | .down => .downtrend)
theorem typedDirectionsSurvive :
    bottomBlocks.map classifyTrend = level1.items.map netTrend ∧
    bottomBlocks.map classifyTrend = level1.items.map segmentTrend ∧
    upperBlocks.map classifyTrend = level2.items.map netTrend ∧
    upperBlocks.map classifyTrend = level2.items.map segmentTrend := by decide +kernel

#print axioms twoSteps
#print axioms strictBase
#print axioms measuredProjection
#print axioms exactKinds
#print axioms nestedActualCenters
#print axioms rowWitness
#print axioms typedDirectionsSurvive
end R2.TwoLift
