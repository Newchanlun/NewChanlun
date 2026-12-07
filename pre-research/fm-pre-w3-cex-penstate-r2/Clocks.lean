import Chan.Defs.Base.Pen
namespace R2
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
variable {P : Type _} [LinearOrder P]

def RawTickBan (d : Dir) (q : PenPhase) : Prop :=
  ∀ (p : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy) (raw : List (Bar P)) (x : Bar P)
    {t : PenOnlineState},
    penOnlineState r (klineNormalize p raw) tie = some ⟨d,q⟩ →
    penOnlineState r (klineNormalize p (raw ++ [x])) tie = some t →
    t ≠ ⟨d.flip,.forming⟩

def FreshMergedTickBan (d : Dir) (q : PenPhase) : Prop :=
  ∀ (p : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy) (raw : List (Bar P)) (x : Bar P)
    (b : MergedBar P) {t : PenOnlineState},
    klineNormalize p (raw ++ [x]) = klineNormalize p raw ++ [b] →
    penOnlineState r (klineNormalize p raw) tie = some ⟨d,q⟩ →
    penOnlineState r (klineNormalize p (raw ++ [x])) tie = some t →
    t ≠ ⟨d.flip,.forming⟩
end R2
