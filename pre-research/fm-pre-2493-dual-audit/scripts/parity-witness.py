from pathlib import Path
p=Path('research/AuditParity.lean')
seq=[(1,0,'down'),(0,1,'up'),(1,1,'down'),(1,2,'up'),(2,2,'down'),(2,3,'up'),(3,2,'down')]
cuts=[0,1,2,5,6,7]
def lit(a,b,d,i,j):
 return f'⟨.{d},⟨{min(a,b)},{max(a,b)},by decide⟩,⟨{i},{j},by decide⟩,{a},{b},by decide,by decide,by decide⟩'
t='''import Dual2493.PartB3ShapeAndNucleation
import Chan.Audit.Separation.CenterChoice
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Dual2493.PartB3B4
namespace AuditParity
def xs : List (Seg Nat) := ['''+',\n'.join(lit(a,b,d,i,i+1) for i,(a,b,d) in enumerate(seq))+']\n'
t+='def cut : Nat → Nat\n'+''.join(f'  | {i} => {c}\n' for i,c in enumerate(cuts[:-1]))+'  | _ => 7\n'
t+='def top : Fin 5 → Seg Nat\n'
for i,(a,b) in enumerate(zip(cuts,cuts[1:])):
 x,y=seq[a][0],seq[b-1][1]
 t+=f'  | {i} => '+lit(x,y,'up' if x<y else 'down',a,b)+'\n'
t+='''def row : CutRowDual xs 5 where
  cut := cut
  anchored := rfl
  strict i hi := by interval_cases i <;> decide
  bounded i hi := by interval_cases i <;> decide
  upper := top
  coarsened := by decide +kernel
def z : Center Nat := (Center.window? row.items 0 3).get (by decide +kernel)
theorem all_premises :
    Alternating xs ∧ Joined xs ∧ OddNonfinalDual row ∧ HullAtEndsDual row := by
  constructor
  · intro n a b ha hb
    have := (List.getElem?_eq_some_iff.mp hb).1
    have hn : n < 6 := by change n+1 < 7 at this; omega
    interval_cases n <;> simp [xs] at ha hb <;> subst_vars <;> decide
  constructor
  · intro n a b ha hb
    have := (List.getElem?_eq_some_iff.mp hb).1
    have hn : n < 6 := by change n+1 < 7 at this; omega
    interval_cases n <;> simp [xs] at ha hb <;> subst_vars <;> decide
  constructor
  · intro i hi
    have hi4 : i < 4 := by omega
    interval_cases i <;> decide
  · unfold HullAtEndsDual; decide +kernel

theorem O5_conclusion_false : ¬ Alternating row.items := by
  intro h
  exact h (n := 1) (a := top 1) (b := top 2) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem O5B3_conclusion_false :
    Chan.Audit.Separation.CenterChoice.fixedFirstPairThirdControl z .up row.items 3 = false ∧
    z.thirdAt .up row.items 3 = true := by decide +kernel
#print axioms all_premises
#print axioms O5_conclusion_false
#print axioms O5B3_conclusion_false
end AuditParity
'''
t=t.replace('interval_cases','interval_cases')
p.write_text('import Mathlib.Tactic.IntervalCases\n'+t)
