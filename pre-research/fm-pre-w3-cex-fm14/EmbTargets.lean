module
public import Chan.Proofs.InterfaceLaws
@[expose] public section
namespace Fm14Review
open Chan.Defs.Order Chan.Defs.Path Chan.Proofs.InterfaceLaws
universe u v
variable {P : Type u} {Q : Type v} [LinearOrder P] [LinearOrder Q]

theorem mapBarEmb_contains (f : OrderEmb P Q) (a b : Bar P) :
    (mapBarEmb f a).contains (mapBarEmb f b) ↔ a.contains b :=
  and_congr (f.le_iff _ _) (f.le_iff _ _)

theorem mapBarEmb_gapUp (f : OrderEmb P Q) (a b : Bar P) :
    gapUp (mapBarEmb f a) (mapBarEmb f b) ↔ gapUp a b := emb_lt_iff f _ _

theorem mapBarEmb_gapDown (f : OrderEmb P Q) (a b : Bar P) :
    gapDown (mapBarEmb f a) (mapBarEmb f b) ↔ gapDown a b := emb_lt_iff f _ _

theorem mapBarEmb_strictUp (f : OrderEmb P Q) (a b : Bar P) :
    (mapBarEmb f a).strictUp (mapBarEmb f b) ↔ a.strictUp b :=
  and_congr (emb_lt_iff f _ _) (emb_lt_iff f _ _)

theorem mapBarEmb_strictDown (f : OrderEmb P Q) (a b : Bar P) :
    (mapBarEmb f a).strictDown (mapBarEmb f b) ↔ a.strictDown b :=
  and_congr (emb_lt_iff f _ _) (emb_lt_iff f _ _)

end Fm14Review

