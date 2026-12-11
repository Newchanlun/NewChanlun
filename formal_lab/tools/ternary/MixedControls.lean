import ChanLab.Proved.Base.MixedEntry

open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
open ChanLab.Base.TernaryResidual
open MixedEntry

namespace MixedControls

def native (p : InitIncludePolicy) (tie : PenTiePolicy) (h : List RawBar) :=
  segmentTrace .main (parsePens oldPenRule (klineNormalize p h) tie) 0

example {p h q} (yes : MixedEntry.admit p h = some q) (u : List RawBar) :
    (native p .preferEarlier (h ++ u)).isEmpty = out (u.foldl next q) := streaming yes u

example : [seed 10, seed 12, (seed 10).set 1 (point 0), seed 16].map (MixedEntry.admit ⟨.up⟩) =
    [some .one, some .one, some .live, none] := by decide +kernel

-- 四问均独立追加到同一原生前史；1（true）为空。
example : ([Q.zero,.one,.upper,.two,.live].map fun q =>
    ([[],[point 0],[point 1],[⟨0,2,by decide⟩,point 0]] : List (List RawBar)).map fun u =>
      (native ⟨.up⟩ .preferEarlier ((seed 10 ++ representatives q) ++ u)).isEmpty) =
    [[true,true,true,true],[true,true,true,false],[true,false,true,false],
     [true,false,false,false],[false,false,false,false]] := by decide +kernel

example (q t : Q) (different : q ≠ t) :
    ∃ u, phaseProbe q t = some u ∧
      (native ⟨.up⟩ .preferEarlier ((seed 10 ++ representatives q) ++ u)).isEmpty ≠
      (native ⟨.up⟩ .preferEarlier ((seed 10 ++ representatives t) ++ u)).isEmpty :=
  phaseProbe_separates q t different

-- 覆盖 135 个冻结代表及独审追加的非点棒代表，目标是任意正确机器的实际可达状态。
example {S : Type} (initial : S) (step : S → RawBar → S) (output : S → Bool)
    (aligned : ∀ w, (native ⟨.up⟩ .preferEarlier w).isEmpty = output (w.foldl step initial)) :
    Function.Injective (fun i : Option (Fin 135) => (rawPrefix i).foldl step initial) :=
  lower136 initial step output aligned

def shape (tie : PenTiePolicy) (h : List RawBar) :=
  (native ⟨.up⟩ tie h).map fun s => (s.a.dir,s.endedBy.isSome)

example : witness none (some 116) = some [point 1] ∧
    [extra, Bank.prefixAt 116, extra ++ [point 1], Bank.prefixAt 116 ++ [point 1]].map (shape .preferEarlier) =
    [[],[],[],[(.up,false)]] := ⟨by decide +kernel, collision.2⟩

-- S₁₆ 未获五态交接；同一个空后缀下两种破平甚至给出不同答案。
example : MixedEntry.admit ⟨.up⟩ (seed 16) = none ∧
    shape .preferEarlier (seed 16) = [] ∧ shape .preferLater (seed 16) = [(.down,false)] := by decide +kernel

example (tie : PenTiePolicy) (v : List RawBar) :
    (native ⟨.up⟩ tie ((seed 16 ++ [upperInterval,point 0]) ++ v)).isEmpty = false :=
  exitOK ⟨.up⟩ (seed 16) [upperInterval,point 0] (by decide +kernel) tie v

example {p h k} (a : DeepLow p h) (b : DeepLow p k)
    (same : encode (startAt p h) = encode (startAt p k)) (tie : PenTiePolicy) :
    (∀ u, (native p tie (h ++ u)).isEmpty = (native p tie (k ++ u)).isEmpty) ↔
    ∀ u, out (stateAt p h u) = true → (native p tie (h ++ u)).isEmpty = (native p tie (k ++ u)).isEmpty :=
  quietSuffices a b same tie

end MixedControls
