import Chan.Defs.Base.Pen
open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
def states : List PenOnlineState := [⟨.up,.forming⟩,⟨.up,.extending⟩,⟨.down,.forming⟩,⟨.down,.extending⟩]
def codes : List (Int × Nat) := [(1,0),(1,1),(-1,0),(-1,1)]
#eval states.all (fun s => states.all (fun t => s.code != t.code || s == t))
#eval states.all (fun s => codes.contains s.code)
#eval codes.all (fun c => states.any (fun s => s.code == c))
#eval [Chan.Defs.Alt.Dir.up,.down].all (fun d => [PenPhase.forming,.extending].all (fun p => states.contains ⟨d,p⟩))
