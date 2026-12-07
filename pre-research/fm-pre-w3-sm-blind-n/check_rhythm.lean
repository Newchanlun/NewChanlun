import Chan.Defs.Signal.Rhythm

open Chan.Defs.Signal

#check @ConstructionOutcome
#check @constructionOutcome?
#check @inConstruction
#check @Rhythm
#check @rhythmAt?

#check (inferInstance : DecidableEq ConstructionOutcome)
#check (inferInstance : DecidableEq Rhythm)

#print axioms ConstructionOutcome
#print axioms constructionOutcome?
#print axioms inConstruction
#print axioms Rhythm
#print axioms rhythmAt?
