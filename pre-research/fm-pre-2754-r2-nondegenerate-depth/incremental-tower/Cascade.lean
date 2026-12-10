import Transducer
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level ChanLab.Tower R2.CanonDeep R2.RowZero R2.RowOne
namespace R2.IncTower
variable {P:Type} [LinearOrder P]
/-- 只在本层产生真实粗段时唤起下一层；第 1 行及以上禁用期限。 -/
def pulse (K:Option Nat):List (Cell P)→Token P→List (Cell P)
 | [],_=>[]
 | s::rest,x=>let (t,e):=pass K s x
              t::(match e with | none=>rest | some y=>pulse none rest y)
def runCells (K:Option Nat) (d:Nat) (xs:List (Token P)):=xs.foldl (pulse K) (List.replicate d init)
def line (s:List (Cell P)) (k:Nat):Option (List Nat):=s[k]?.bind read
theorem splitRun (K:Option Nat) (d:Nat) (xs:List (Token P)):
 runCells K (d+1) xs=(transcript K xs).1::runCells none d (transcript K xs).2 := by
 induction xs using List.reverseRecOn with
 | nil=>simp [runCells,transcript,List.replicate_succ]
 | append_singleton xs x ih=>
   have e:runCells K (d+1) (xs++[x])=pulse K (runCells K (d+1) xs) x:=by simp [runCells,List.foldl_append]
   have f:transcript K (xs++[x])=record K (transcript K xs) x:=by simp [transcript,List.foldl_append]
   rw [e,ih,f]
   cases pv:pass K (transcript K xs).1 x with
   | mk t e=>cases e <;> simp [pulse,record,pv,runCells,List.foldl_append]
theorem lineInit (d k:Nat):line (List.replicate d (init:Cell P)) k=none := by
 induction d generalizing k with
 | zero=>simp [line]
 | succ d ih=>rw [List.replicate_succ];cases k with | zero=>rfl | succ k=>exact ih k
end R2.IncTower
