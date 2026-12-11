import Chan.Defs.Base.Instance
import Chan.Proofs.SymmetryBasics
import ChanLab.Proved.Signal.StructIso
import Mathlib.Data.Rat.Defs
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Level
open Chan.Defs.Center Chan.Defs.Signal ChanLab.Signal
namespace Xr3
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
def box (p : ℚ × ℚ) : Bar ℚ := ⟨min p.1 p.2,max p.1 p.2,min_le_max⟩
def point (p : ℚ) : Bar ℚ := ⟨p,p,le_rfl⟩
def gp : PenRule := ⟨3,2,false⟩
def gap : List (ℚ×ℚ) := [(100,102),(8,10),(9,12),(10,14),(12,20),(11,15)]
def inc : List (ℚ×ℚ) := [(14,16),(10,12),(11,13),(12,15),(23/2,14),(11,100),(25/2,17),(13,19),(14,21),(27/2,18)]
def taper : List (ℚ×ℚ) := [(18,20),(16,18),(14,16),(12,14),(10,12),(8,10),(17/2,13),(89/10,15),(9,17),(181/20,19),(227/25,21),(89/10,18)]
def seedHigh : List (ℚ×ℚ) := [(299,301),(297,299),(295,297),(293,295)] ++ taper.drop 4
def marks (r : PenRule) (ps : List (ℚ×ℚ)) :=
  (parsePens r (klineNormalize ⟨.up⟩ (ps.map box))).map fun p => (p.dir,p.source.first,p.source.last)
theorem gapRead : marks gp gap = [(.up,1,4)] ∧
  [oldPenRule,newPenRule,sixBarPenRule].all (fun r => (marks r gap).isEmpty) = true := by decide +kernel
theorem incRead : [oldPenRule,newPenRule,sixBarPenRule].all
    (fun r => marks r inc == [(.up,1,8)]) = true := by decide +kernel
theorem tailRead : [oldPenRule,newPenRule,sixBarPenRule].all (fun r =>
   marks r taper == [(.up,5,10)] && marks r seedHigh == [(.up,5,10)]) = true := by decide +kernel
def base (xs : List ℚ) := ((segmentBase ⟨.up⟩ oldPenRule 0 .main).build (xs.map point)).seq.items
def raw3 (i : Fin 2) : ℚ × ℚ := if i.val=0 then (1,2) else (2,1)
def ticks {n : Nat} (g : Fin n → ℚ × ℚ) := (List.ofFn (fun t => (g t).1), List.ofFn (fun t => (g t).2), List.ofFn (fun t => (g t).1 + (g t).2))
theorem emptyRead : base (ticks raw3).1 = [] ∧ base (ticks raw3).2.1 = [] ∧ base (ticks raw3).2.2=[] := by decide +kernel
theorem emptyIso (r : BlockRule) : StructIso r (base (ticks raw3).1) (base (ticks raw3).2.1) ∧
  StructIso r (base (ticks raw3).2.2) (base (ticks raw3).1) ∧ StructIso r (base (ticks raw3).2.2) (base (ticks raw3).2.1) := by
  rw [emptyRead.1,emptyRead.2.1,emptyRead.2.2]
  exact ⟨structIso_refl _ _,structIso_refl _ _,structIso_refl _ _⟩
/-- 报价插值仿正式研究库 Fin/Expiry/KlineTowerWitness 的 sample；下列分别取一轮、两轮，
只改变所有股票都共用的逐拍正价格，不把预造段列代入基底。 -/
def interp : List Nat → List Nat
  | a::b::xs => (if a ≤ b then (List.range (b-a)).map (a+·) else (List.range (a-b)).map (a-·)) ++ interp (b::xs)
  | xs => xs
def signal := interp [5,1,9,5,13,9,17,9,13,5,9,1,17] ++ [18,0]
def rawB (i : Fin signal.length) : ℚ × ℚ := (2*i.val+1, 200 - 2*(i.val:ℚ) + signal[i])
def many := (interp ([5,1] ++ (List.range 2).flatMap (fun _ => [9,5,13,9,17,9,13,5,9,1]) ++ [17]) ++ [18,0]).map (·+2)
def ra (i : Fin many.length) : ℚ × ℚ := let q : ℚ := many[i]; if i.val = 0 then (q+1/4,q-1/4) else (q,q)
def mix {n} (g : Fin n → ℚ × ℚ) := List.ofFn (fun t => ((g t).1 + (g t).2)/2)
def isCenter (v : List ℚ) (s j : Nat) := (Chan.Defs.Center.window? (base v) s j).isSome
/-- 两个成分的三个实取价，不可交换原始时标：第 0 拍与第 8 拍的弱序相反。 -/
theorem flipA : ¬ Chan.Proofs.SymmetryBasics.SameOrderType ((ticks ra).1.map point) ((ticks ra).2.1.map point) := by
  intro h
  have e := (h.2 0 8 (point (29/4)) (point 7) (point (27/4)) (point 7)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).1
  exact (by decide +kernel : ¬ (point (29/4)).lo ≤ (point 7).lo) (e.mpr (by decide +kernel))
theorem sameRead : base (ticks ra).1 = base (ticks ra).2.1 ∧ base (mix ra) = base (ticks ra).1 ∧
    isCenter (mix ra) 0 3 = true ∧
    (base (mix ra)).map (fun s => (s.source.first,s.source.last)) = [(4,36),(36,68),(68,100),(100,132)] := by decide +kernel
theorem realCenters (p : CenterPolicy) :
    (greedyCenters p (base (mix ra)) 0 4).isEmpty = false ∧
    (greedyCenters p (base (ticks ra).1) 0 4).isEmpty = false ∧
    (greedyCenters p (base (ticks ra).2.1) 0 4).isEmpty = false := by
  rw [←sameRead.1, sameRead.2.1]
  cases p <;> decide +kernel
/-- 同窗 151 根；每股与等权组合都有窗口中枢，完整段表相同。 -/
theorem counterAPrime (r : BlockRule) : StructIso r (base (ticks ra).1) (base (ticks ra).2.1) ∧
  StructIso r (base (mix ra)) (base (ticks ra).1) ∧ StructIso r (base (mix ra)) (base (ticks ra).2.1) ∧
  isCenter (ticks ra).1 0 3 = true ∧ isCenter (ticks ra).2.1 0 3 = true ∧
  ¬ Chan.Proofs.SymmetryBasics.SameOrderType ((ticks ra).1.map point) ((ticks ra).2.1.map point) := by
  have ca : isCenter (ticks ra).1 0 3 = true := by decide +kernel
  have cb : isCenter (ticks ra).2.1 0 3 = true := by decide +kernel
  rw [←sameRead.1, sameRead.2.1]
  exact ⟨structIso_refl _ _,structIso_refl _ _,structIso_refl _ _,ca,cb,flipA⟩
theorem splitRead : base (ticks rawB).1 = [] ∧ base (ticks rawB).2.1 = [] ∧
    (base (ticks rawB).2.2).map (fun s => (s.source.first,s.source.last)) = [(4,36),(36,68)] ∧
    (base (ticks rawB).2.2).length = 2 := by decide +kernel
/-- 同一 87 拍、固定正单位权；破坏 StructIso 的首项（长度），与块规则无关。 -/
theorem counterB (r : BlockRule) : StructIso r (base (ticks rawB).1) (base (ticks rawB).2.1) ∧
  ¬ StructIso r (base (ticks rawB).2.2) (base (ticks rawB).1) := by
  rw [splitRead.1,splitRead.2.1]
  refine ⟨structIso_refl _ _,fun h => ?_⟩
  have e := h.1
  rw [splitRead.2.2.2] at e
  contradiction
#eval (many.length, (base (mix ra)).map fun s => (s.source.first,s.source.last))
#eval (signal.length, (base (ticks rawB).2.2).map fun s => (s.source.first,s.source.last))
#print axioms gapRead
#print axioms incRead
#print axioms tailRead
#print axioms emptyIso
#print axioms realCenters
#print axioms counterAPrime
#print axioms counterB
end Xr3
