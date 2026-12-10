module
public import TowerExit.Block
public import Chan.Audit.Separation.Fm82ThirdPoints
public import Chan.Defs.Signal.RhythmTimeline
public import Chan.Defs.Level.Canonical
/-! 正深度、非空完成趋势的两侧例。测试规则固定下层三段、上层十段；
不是在默认九段规范规则上断言这份分解会被选取。 -/
@[expose] public section
namespace R2.TowerExit.Gate
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.RealEndpoints Chan.Audit.Separation.Fm82ThirdPoints

def path : List Int := [26,32,26,32,27,32,27,31,27,31,24,31,24,28,24,28,18,28,18,
  22,18,22,16,22,16,21,16,21,10,21,11,15,11,15]
def history (m : Bool) : List Int := if m then path.map (50 - ·) else path
def base (m : Bool) : AltSeq Int := ⟨legs (history m), by cases m <;> decide +kernel⟩
def eligible {P : Type} [LinearOrder P] (depth : Nat) (xs : List (Seg P)) (i j : Nat) : Bool :=
  decide (j ≤ xs.length) && (if depth=0 then j==i+3 && (Center.window? xs i j).isSome
      else depth==1 && j==i+10)
def rule : BlockRule.{0} where
  rank k xs _ i j := if eligible k xs i j then some 0 else none
  confirmed k xs _ i j := eligible k xs i j
def row0 (m : Bool) : CutChain (base m).items.length :=
  ⟨[0,3,6,9,12,15,18,21,24,27,30,33], by cases m <;> decide, by decide, by cases m <;> decide⟩
def row1 (m : Bool) : CutChain (base m).items.length :=
  ⟨[0,30], by cases m <;> decide, by decide, by cases m <;> decide⟩
def tower (m : Bool) : LevelTower rule .firstSegment (base m) :=
  ⟨⟨[row0 m,row1 m],by cases m <;> decide +kernel⟩, by cases m <;> decide +kernel,by cases m <;> decide +kernel⟩
def xs (m : Bool) := (((Stage.bottom (base m)).ascend .firstSegment (row0 m).marks).get
  (by cases m <;> decide +kernel)).2.items
def a (m : Bool) := (Center.window? (xs m) 0 4).get (by cases m <;> decide +kernel)
def z (m : Bool) := (Center.window? (xs m) 6 10).get (by cases m <;> decide +kernel)
def block (m : Bool) : Finished (xs m) where
  first := 0
  stop := 10
  bounded := by cases m <;> decide +kernel
  centers := [a m,z m]
  inside := by cases m <;> decide +kernel
  ordered := by cases m <;> decide +kernel
  accounted := by cases m <;> decide +kernel
def led (m : Bool) : StageLedger rule 1 (xs m) [0,10] where
  validMarks := by cases m <;> decide
  price i := DirectedEndpoints.fromSeg (xs m)[i.val]
  legal := by cases m <;> decide +kernel
  completed := [block m]
  aligned := rfl
  centers := [a m,z m]
  chronological := (block m).ordered
  actual := by cases m <;> decide +kernel
  respectsCuts := by cases m <;> decide +kernel
  accounts := by intro b hb; obtain rfl := List.mem_singleton.mp hb; cases m <;> decide +kernel
  origin := 0
  originBounded := Nat.zero_le _
def cert (m : Bool) (ys : List (Seg Int)) (marks : List Nat) : Option (StageLedger rule 1 ys marks) :=
  if h : ys = xs m then if hm : marks = [0,10] then some (h ▸ hm ▸ led m) else none else none
def obs (m : Bool) := Decomposition.ofTowerStage? (tower m) 1 (cert m)
def d (m : Bool) := (obs m).get (by cases m <;> decide +kernel)
def re (m : Bool) := ((d m).reorigin? 10).get (by cases m <;> decide +kernel)
def side (m : Bool) : Dir := if m then .up else .down
def allWeak : StrengthJudge Int := fun _ _ _ _ => true

/-- 最后一段出口不是方向极值；三类信号、趋势、真实出核、连接段、收笔与力度均非空。
重新观察当地趋势块末尾时，一类点仍失败：末枢止于 cut，并没有独立 c 段。 -/
theorem s2_blocks (m : Bool) :
    TrueJoined (base m).items ∧ ValidDecomp (tower m) = true ∧ (obs m).isSome = true ∧
    rule.confirmed 1 (xs m) [] 0 10 = true ∧
    ((d m).ledger.completed.map (fun b => (b.first,b.stop,classifyTrend b))) =
      [(0,10, some (if m then TrendKind.uptrend else TrendKind.downtrend))] ∧
    (d m).recent (d m).origin 11 = some (z m) ∧
    formalThird (d m) (side m) 11 = true ∧
    (d m).prices? 9 = some ((if m then 29 else 21),(if m then 39 else 11)) ∧
    (d m).steps[9]?.map (fun s => (s.range.lo,s.range.hi)) =
        some (if m then (29,40) else (10,21)) ∧
    firstExit (z m) (side m) (if m then 39 else 11) = true ∧
    (re m).origin = 10 ∧ phaseAt (re m) 10 = some .transition ∧
    (a m).stop < (z m).start ∧ (a m).stop ≤ 5 ∧ 5 < (z m).start ∧
    (re m).steps[5]?.map Seg.dir = some (side m) ∧
    (re m).closingDir? 9 = some (side m) ∧ allWeak (re m) (z m) 5 9 = true ∧
    (z m).stop = 10 ∧ firstPoint (re m) allWeak (side m).flip 10 = false := by
  cases m <;> change List.IsChain _ _ ∧ _ <;> decide +kernel

/-- 改变力度判据无法补上缺失的独立离开段。 -/
theorem no_strength_fixes_s2 (m : Bool) (judge : StrengthJudge Int) :
    firstPoint (re m) judge (side m).flip 10 = false := by
  cases m <;> rfl

end R2.TowerExit.Gate
#print axioms R2.TowerExit.Gate.s2_blocks
#print axioms R2.TowerExit.Gate.no_strength_fixes_s2
