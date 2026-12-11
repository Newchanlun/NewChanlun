import Boundary
import Witness
import Local
namespace QSC.Markets
open Chan.Defs Chan.Defs.Base ChanLab.Fin.Xidx QCert QCert.Selected QCert.Cases
set_option maxRecDepth 180000
set_option maxHeartbeats 16000000
def localLog? (v : Quotes) := keys?.map fun ks =>
  Prog.record (leOracle (bars v)) (editQ 2 (sliceRefs ks 18 5))
def tryLocal (v : Quotes) (l : Prog.Log (BoundQ Tick)) :=
  editTicket (bars v) pol oldPenRule times logA 18 5 2 l
def localWord (v : Quotes) := (localLog? v).map fun l => l.map fun ((a,b),ans) =>
  (a.2.val,b.2.val,ans)
def localCheck := do
  let a ← localLog? A
  let b ← localLog? B
  return ((tryLocal A a).map Prod.snd,(tryLocal B b).map Prod.snd,
    (tryLocal B a).isSome,(tryLocal A b).isSome,(tryLocal A a.dropLast).isSome)
def one? (ref : Quotes) := QSC.issue (bars ref) pol oldPenRule times logA
def oneOK (ref target : Quotes) := (one? ref).any (validate (bars target) pol oldPenRule times logA)
def orig := (oneOK A A,oneOK A B,oneOK B B,oneOK B A)

def sameSigProbe (v : Quotes) := match select v with
  | none => false
  | some s => s == signature .main 0 (pens (times.map v))
def spanBranches (s : Signature) := (s.full.rows.map fun z => (z.start,z.stop),
  s.full.branch.map branchName,s.ended.rows.map fun z => (z.start,z.stop),s.ended.branch.map branchName)
#eval orig
#eval (localWord A,localWord B,localCheck)
#eval (bstats,frontHits 89 81,([531,532,533,535] : List ℚ).map fun q =>
  (q,oldOK (at89 q),tags (at89 q),sameSigProbe (at89 q)))
#eval (spanBranches wanted,spanBranches other)
#eval (select (at89 532) logA.dropLast).isSome
#eval (A 3,A 8,A 5,A 21)
end QSC.Markets
