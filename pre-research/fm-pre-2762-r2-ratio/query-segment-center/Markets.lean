import Consumer
import Selected
namespace QSC.Markets
open Chan.Defs Chan.Defs.Base Chan.Defs.Order ChanLab.Fin.Xidx
open QCert QCert.Selected QCert.Cases
set_option maxRecDepth 100000
abbrev Tick := Fin 111
abbrev Quotes := Tick → ℚ
def A (i : Tick) := mA.get (i.cast (by decide +kernel))
def B (i : Tick) := mB.get (i.cast (by decide +kernel))
def change (v : Quotes) (i : Tick) (q : ℚ) : Quotes := fun j => if i=j then q else v j
def bars (v : Quotes) (j : Tick) := point (v j)
def times := List.finRange 111
def project (s : Slot Tick) := s.2
theorem reads (v : Quotes) (s : Slot Tick) : v (project s) = val (bars v) s := by
  rcases s with ⟨a,j⟩; cases a <;> rfl
def logA := Prog.record (oracle (bars A)) (readyQ pol oldPenRule times)
def keys? := Prog.run (oracle (bars A)) (readyQ pol oldPenRule times)
def wanted := signature .main 0 (pens mA)
def makeModels (ks : List (Pivot Tick)) (a b c : Quotes) : Option (Three (Ticket Tick)) := do
  return ⟨← draft (bars a) ks, ← draft (bars b) ks, ← draft (bars c) ks⟩
def build? (a b c : Quotes) (w : Signature) := do
  let ks ← keys?
  let zs ← makeModels ks a b c
  let plan ← certify project ks .main 0 w (5 : Tick) 21 zs
  return (⟨ks,plan⟩ : (ks : List (Pivot Tick)) × Checked project ks .main 0 w 5 21)
def variant (q : ℚ) := change A 5 q
def plan? := build? (variant 307) (variant 308) (variant 309) wanted
def check (v : Quotes) (l : Prog.Log (Query Tick) := logA) : Bool :=
  plan?.any (fun c => accept c.2 v (bars v) pol oldPenRule times l)

theorem check_sound (v : Quotes) {l} (h : check v l = true) :
    signature .main 0 (pens (times.map v)) = wanted := by
  unfold check at h
  cases e : plan? with
  | none => simp [e] at h
  | some c =>
    simp only [e,Option.any_some] at h
    have s := accept_sound c.2 v (bars v) (reads v) pol oldPenRule .preferEarlier times l h
    have he : (times.map v).map point = times.map (bars v) := by rw [List.map_map]; rfl
    unfold pens; rw [he]; exact s

def isPair (i j a b : Tick) := (i==a && j==b) || (i==b && j==a)
def testsPair (a b : Tick) : Atom Tick → Bool
  | .lt i j | .eq i j => isPair i j a b
def pointCase (v : Quotes) :=
  (check v, (signature .main 0 (pens (times.map v))) == wanted)
def extent (s : Signature) :=
  let showRow (r : TraceRow) := (r.segment.source.first,r.segment.source.last,r.endedBy.isSome)
  (s.trace.map showRow, (s.full.rows.map fun z => (z.start,z.stop)), s.full.branch.map branchName,
    (s.ended.rows.map fun z => (z.start,z.stop)), s.ended.branch.map branchName)
end QSC.Markets
