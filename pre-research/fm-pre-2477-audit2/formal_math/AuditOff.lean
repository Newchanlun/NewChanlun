import ChanExplore.Step2477.Witnesses
open ChanExplore.Step2477 Chan.Defs.Level Chan.Proofs.Fm10bExpandBranch
#eval (firstBreakOrExpand? w_zig_off_Z5 0 true, firstOnlineBreakOrExpand? w_zig_off_Z5 0 true)
#eval (firstBreakOrExpand? w_noThird_all6 0 false, firstBreakOrExpand? w_noThird_all6 0 true)
open Chan.Defs.Alt
def readHit (xs : List (Seg Nat)) (p : ExpStartPolicy × Bool) :=
  (onlineScanHitCand? p.1 .current p.2 xs 0 false).map fun (t,h) =>
    (t,h.z.stop,h.k,h.cutEnd,h.branch == CloseBranch.viaExpand)
def choices : List (ExpStartPolicy × Bool) :=
  [(.afterK,false),(.fromStop,false),(.z5SkipBreak,false),(.afterK,true),(.fromStop,true),(.z5SkipBreak,true)]
#eval (level1Of tower44_C0).map fun xs => choices.map (readHit xs)
