import Markets
namespace QSC.Markets
open Chan.Defs.Base ChanLab.Fin.Xidx QCert QCert.Selected
set_option maxRecDepth 200000
set_option maxHeartbeats 16000000

def backendStats := plan?.map fun s =>
  (s.1.length,s.2.models.low.reps.length,s.2.models.tie.reps.length,s.2.models.high.reps.length,
    s.2.guards.length,s.2.guards.any (testsPair 5 21))
def frontHits (a b : Tick) := logA.any fun (q,_) => isPair q.lhs q.rhs a b
def oldOK (v : Quotes) :=
  (Prog.verify (oracle (bars v)) (readyQ QCert.Cases.pol oldPenRule times) logA).join.isSome
def fakeSig : Signature := {wanted with full := {wanted.full with branch := none}}
def suppressTie := (build? (variant 307) (variant 307) (variant 309) wanted).isSome
def lieAboutBranch := (build? (variant 307) (variant 308) (variant 309) fakeSig).isSome
def vals := ([307,308,309] : List ℚ).map fun q => (q,variant q 21,pointCase (variant q))
def inactive := ([186,190] : List ℚ).map fun q => (q,A 8,pointCase (change (variant 307) 3 q))
def probes := [("原甲",A),("原乙",B),("临界并入",change (variant 307) 89 532),
    ("同读数域外",change (variant 307) 81 521)].map fun (name,v) => (name,oldOK v,pointCase v)
#eval backendStats
#eval (logA.length,frontHits 5 21, vals,inactive,probes)
#eval (suppressTie,lieAboutBranch,check (variant 307) logA.dropLast)
#eval (extent wanted,extent (signature .main 0 (pens mB)))
end QSC.Markets
