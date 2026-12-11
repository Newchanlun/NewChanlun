module
public import BaseRead
import Mathlib.Tactic
namespace SessionResult
open SessionRead NewClockTree
open Chan.Defs Chan.Defs.Base Chan.Defs.Level Chan.Defs.Dynamics
@[expose] public section

-- 显示值只作归约证书；原始输入始终为 stockGrid 及模型参数。
def first : List ℚ := [15000,16000,15900,15100,15200,15800,14800,12800,
                        11600,12400,12300,11500,11700,12100,12001]
def N := first ++ [10000]
def L := first ++ [10002]
theorem atom (w : Leaf) (h : 15 ≤ w.val) : timed 17 w=N ∧ timed 18 w=L := by
  have e : w=15 ∨ w=16 ∨ w=17 ∨ w=18 := by
    simp only [Fin.ext_iff]; omega
  rcases e with rfl|rfl|rfl|rfl <;> decide +kernel

theorem atomMass : amount 15=1/32768 ∧ amount 16=1/65536 := by decide +kernel

def places : List Zone :=
  [⟨0,3,(15200,15800),(15000,16000)⟩,⟨4,7,(11700,12100),(11600,12400)⟩]
def nativeWindow : FinClockFrame.WindowTrace :=
  ⟨(6,7),(14,15),some (8,13),some (11700,12100)⟩
def pos : Trace := ⟨some 14,[0],places,places,some nativeWindow⟩
def cut : Trace := ⟨some 14,[0,3],places,[],none⟩

theorem traces :
    trace standard N .confirmed = some pos ∧ trace standard L .confirmed = some pos ∧
    trace entry N = some pos ∧ trace entry L = some pos ∧
    trace standard N = some cut ∧ trace standard L = some cut := by decide +kernel

-- 相同的不仅是投影；分报价的整张已完成分解（含段价与认证账）相等。
theorem exactStage (p : CarryNineParams) (cl : Clock) : stage? p N cl = stage? p L cl := by
  exact congrArg (fromSegs p cl) (by decide +kernel : completed N=completed L)

theorem opposite :
    force N=(some 2000,some 2001,true) ∧ force L=(some 2000,some 1999,true) ∧
    label N=(false,false,false) ∧ label L=(true,false,true) ∧
    label N standard .confirmed .nonStrict=(false,false,false) ∧
    label L standard .confirmed .nonStrict=(true,false,true) ∧
    label N entry .canonical=(false,false,false) ∧ label L entry .canonical=(true,false,true) ∧
    label N standard .canonical=(false,false,false) ∧ label L standard .canonical=(false,false,false) := by
  decide +kernel

def tWindow (h : List ℚ) := (frame? standard h .confirmed).any fun f =>
  (DivGeometry.trendWindow? f 0 .down).isSome
theorem firstWindow : (∀ i : Fin 16, tWindow (N.take i.val)=false ∧
    tWindow (L.take i.val)=false) ∧ tWindow N=true ∧ tWindow L=true := by decide +kernel

theorem online (w : Leaf) (hw : 15 ≤ w.val) :
    let n := timed 17 w
    let l := timed 18 w
    stage? standard n .confirmed=stage? standard l .confirmed ∧
    trace standard n .confirmed = some pos ∧ trace standard l .confirmed = some pos ∧
    label n=(false,false,false) ∧ label l=(true,false,true) := by
  dsimp only; rw [(atom _ hw).1,(atom _ hw).2]
  exact ⟨exactStage ..,traces.1,traces.2.1,opposite.2.2.1,opposite.2.2.2.1⟩

theorem next (w : Leaf) (hw : 15 ≤ w.val) :
    follow (timed 17 w) [quote (call width 17 16 w)]=(false,false) ∧
    follow (timed 18 w) [quote (call width 18 16 w)]=(decide (16 ≤ w.val),decide (16 ≤ w.val)) := by
  rw [(atom w hw).1,(atom w hw).2]
  have e : w=15 ∨ w=16 ∨ w=17 ∨ w=18 := by simp only [Fin.ext_iff]; omega
  rcases e with rfl|rfl|rfl|rfl <;> decide +kernel

theorem beforeNext : follow N []=(false,false) ∧ follow L []=(false,false) := by decide +kernel

theorem rawResult :
    let n := (raw width 17 18).take 16
    let l := (raw width 18 18).take 16
    force n=(some 20,some (5001/250),true) ∧
    force l=(some (2047997/102400),some (39993/2000),true) ∧
    label n=(false,false,false) ∧ label l=(true,false,true) := by decide +kernel

theorem noKink : (tape 120 17 18).take 16=N ∧ (tape 120 18 18).take 16=N := by decide +kernel

theorem oldClock :
    let ps := fun h => (FinClockFrame.pivots h).map LocalFractal.extremeAt
    ps N=[1,3,5,8,9,11,13] ∧ ps L=ps N ∧
    (FinClockFrame.frame? N).isNone ∧ (FinClockFrame.frame? L).isNone := by decide +kernel

end
end SessionResult
