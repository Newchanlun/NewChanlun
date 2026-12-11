import Threshold
import Markets
namespace QSC.Markets
open Chan.Defs.Base ChanLab.Fin.Xidx QCert QCert.Selected QCert.Cases
def other := signature .main 0 (pens (mA.set 89 532))
def at89 (q : ℚ) := change A 89 q
def boundary? := do
  let ks ← keys?
  let zs ← makeModels ks (at89 531) (at89 532) (at89 533)
  let p ← certifyCut project ks .main 0 wanted other (89 : Tick) 81 zs
  return (⟨ks,p⟩ : (ks : List (Pivot Tick)) × CutPlan project ks .main 0 wanted other 89 81)
def select (v : Quotes) (l : Prog.Log (Query Tick) := logA) : Option Signature := do
  let p ← boundary?
  selectCut p.2 v (bars v) pol oldPenRule times l

theorem select_sound (v : Quotes) {l out} (h : select v l = some out) :
    signature .main 0 (pens (times.map v)) = out := by
  unfold select at h
  cases e : boundary? with
  | none => simp [e] at h
  | some p =>
    simp only [e] at h
    have s := selectCut_sound p.2 v (bars v) (reads v) pol oldPenRule .preferEarlier times l h
    have he : (times.map v).map point = times.map (bars v) := by rw [List.map_map]; rfl
    unfold pens; rw [he]; exact s

def bstats := boundary?.map fun p => (p.2.guards.length,p.2.guards.any (testsPair 89 81))
def tags (v : Quotes) := (select v).map fun s => (s.trace.length, s.full.branch.map branchName)
#eval bstats
#eval ([520,529,530,531,532,533,534,535] : List ℚ).map fun q => (q,tags (at89 q))
#eval (tags A,tags B,tags (change (at89 531) 3 190),tags (change (at89 533) 3 186))
end QSC.Markets
