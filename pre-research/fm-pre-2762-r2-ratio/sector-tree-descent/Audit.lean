import Walk
import OneStock
import Mathlib.Basic.Real.Basic
open SectorTree
example {N I : Type} [DecidableEq I] (s : PassSpec I) (v : N → Tape I ℝ) (t : Tree N ℝ)
    (h : t.All (fun a => s.Accept (v a))) :
    Tree.follows (fun u => s.native (u.quote v) = s.native (t.quote v)) t (Tree.walk s v t) :=
  Tree.walk_sound s v t h
#print axioms keepWord
#print axioms PassSpec.closed
#print axioms Tree.nativePath
#print axioms Tree.walk_sound
#print axioms Tree.namedBudget
#print axioms Tree.namedRouteIff
#print axioms Tree.allNative
#print axioms Native.xidxRoute
#print axioms Worlds.rawRoot
#print axioms Worlds.sameSectors
#print axioms Worlds.namedCounter
#print axioms Worlds.rightFlip
#print axioms Worlds.twinRoutes
#print axioms Worlds.noNamedSelector
#print axioms Worlds.noFreeDescent
#print axioms Worlds.notEmptyKeys
#print axioms Worlds.allTwinWords
#print axioms Worlds.twinGuardValues
#print axioms Worlds.enrolledTwins
#print axioms Worlds.crossSame
#print axioms Worlds.sameNamedTapesDifferentPath
