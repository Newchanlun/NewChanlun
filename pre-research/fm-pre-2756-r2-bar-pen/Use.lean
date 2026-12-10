import PenProof
import Chan.Defs.Base.Instance
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Path
namespace R2.BarPen
open Chan.Exec
universe u
variable {P:Type u} [LinearOrder P]
theorem prefixes (policy:InitIncludePolicy) (p:PenExecParams) (h:List (Bar P)) (n:Nat):
 (fractalMachine policy).eval (h.take n)=scanLocalFractals (klineNormalize policy (h.take n)) ∧
 (penMachine policy p).eval (h.take n)=parsePens p.rule (klineNormalize policy (h.take n)) p.tie :=
 ⟨fractalMachine_refines policy _,penMachine_refines policy p _⟩
/-- 现有线段批量读数消费真实笔；此推论不提供线段的增量更新。 -/
theorem downstream (policy:InitIncludePolicy) (p:PenExecParams) (cfg:SegRuleConfig) (start:Nat) (h:List (Bar P)):
 segmentTrace cfg ((penMachine policy p).eval h) start=
 segmentTrace cfg (parsePens p.rule (klineNormalize policy h) p.tie) start:=by rw [penMachine_refines policy p h]
/-- 对实际 segmentBase 的精确名单；该批量消费者固定采用 preferEarlier。 -/
theorem actualSegmentBase (policy:InitIncludePolicy) (r:PenRule) (start:Nat) (cfg:SegRuleConfig) (h:List (Bar P)):
 parseSegments cfg ((penMachine policy ⟨r,.preferEarlier⟩).eval h) start=
   ((segmentBase policy r start cfg).build h).seq := by
 rw [penMachine_refines policy ⟨r,.preferEarlier⟩ h];rfl
def point (x:Int):Bar Int:=⟨x,x,le_rfl⟩
def policyBars:List (Bar Int):=⟨2,4,by decide⟩::([3,1,2,3,4,5,4]:List Int).map point
def tieBars:=([1,0,1,2,3,4,3,4,3]:List Int).map point
def early:PenExecParams:=⟨oldPenRule,.preferEarlier⟩
def late:PenExecParams:=⟨oldPenRule,.preferLater⟩
def view (policy:InitIncludePolicy) (p:PenExecParams) (l:List (Bar Int)):=
 ((penMachine policy p).eval l).map fun pen=>(pen.start.pivot.first,pen.stop.pivot.first)
def norm (p:InitIncludePolicy):= ((klineMachine p).eval policyBars).map fun k=>(k.range.lo,k.range.hi)
#eval (norm ⟨.up⟩,norm ⟨.down⟩,view ⟨.up⟩ early policyBars,view ⟨.down⟩ early policyBars)
#eval (view ⟨.up⟩ early tieBars,view ⟨.up⟩ late tieBars)
-- W5 修订稿的 interp/collapseValsS（本算例用自然数价格，随后原值嵌入 Int）。
def interp : List Nat → List Nat
  | a :: b :: rest =>
    let leg := if a ≤ b then (List.range (b - a)).map (fun t => a + t)
      else (List.range (a - b)).map (fun t => a - t)
    leg ++ interp (b :: rest)
  | [a] => [a]
  | [] => []

/-- 放大 `s` 倍的撤销族价格列（转折价 1、5、9、13、17 乘 `s`，尖峰 `17s + 1`，新低 0，回抽 1），
与反例先行 `WF1E61CexC.collapseValsS` 逐字相同；`s = 1` 与起草件 `collapseVals` 逐项相同。 -/
def collapseValsS (s m : Nat) : List Nat :=
  interp ([5 * s, s] ++ (List.range m).flatMap (fun _ => [9, 5, 13, 9, 17, 9, 13, 5, 9, 1].map (· * s)) ++
    [17 * s]) ++ [17 * s + 1, 0, 1]
def bars:List (Bar Int):=(collapseValsS 1 1).map (fun n=>point n)
def counts (l:List (Bar Int)):=
 let p:=(penMachine ⟨.up⟩ early).eval l
 (p.length,(segmentTrace .main p 0).length,(parseSegments .main p 0).items.length)
#eval (bars.length,counts bars.dropLast,counts bars)
theorem settledPersists (s:FractalState P) (b:Bar P):
 s.settledRev.reverse <+: (s.step b).settledRev.reverse := by
 rw [fChange];simp
def wing (h:List Int):=
 ((fractalMachine ⟨.up⟩).eval (h.map point)).map fun f=>(f.first,f.right.source.last)
theorem wingChanges : wing [1,3,2]=[(0,2)] ∧ wing [1,3,2,2]=[(0,3)] := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2200000 in
theorem lastBarWipe : bars.length=88 ∧ counts bars.dropLast=(11,2,2) ∧ counts bars=(0,0,0) := by
 decide +kernel
theorem tieChanges : view ⟨.up⟩ early tieBars=[(0,4)] ∧ view ⟨.up⟩ late tieBars=[(0,6)] := by decide +kernel
theorem policyChanges :
 ((penMachine ⟨.up⟩ early).eval policyBars)≠((penMachine ⟨.down⟩ early).eval policyBars) ∧
 (norm ⟨.up⟩).head?=some (3,4) ∧ (norm ⟨.down⟩).head?=some (2,3) := by constructor <;> decide +kernel
#print axioms lastBarWipe
#print axioms prefixes
#print axioms downstream
#print axioms actualSegmentBase
end R2.BarPen
