import Fixtures
open W ChanTest.RhythmWitnesses
#eval ds.length
#eval counts j
#eval counts (fun _ _ _ _ => false)
#eval transitions j
#eval transitions (fun _ _ _ _ => false)
#eval ds.map (fun d => rows d j)
