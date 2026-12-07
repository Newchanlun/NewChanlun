import Chan.Proofs.OrderIntervals
import Chan.Proofs.HistoryBasics
import Chan.Proofs.SmallModelSegs
import Chan.Proofs.AltBasics
import ChanTest.Fm10bParity
import ChanTest.SameLevelSearchLeadWitnesses

open Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt
open Chan.Proofs.OrderIntervals Chan.Proofs.HistoryBasics
open Chan.Proofs.SymmetryBasics Chan.Proofs.AltBasics

variable {P Q : Type*} [LinearOrder P] [LinearOrder Q]

-- #2590 第四项
example (a b : CoreHull P) : ∃! k : RelPos, k.Holds a b :=
  ⟨relPos a b, relPos_holds a b, fun _ hk => (relPos_eq_of_holds hk).symm⟩

-- #2591 第三项，直接构造候选集合，不需要假定结果类型有限或可判等。
example {A B : Type*} {f : History A → B} {h : History A} {legal : History A → Prop}
    [c : PendingCandidates f h legal] :
    ∃ s : Finset B, ∀ b, b ∈ s ↔ ∃ t, legal (h ++ t) ∧ f (h ++ t) = b :=
  ⟨⟨c.values, c.unique⟩, fun b => c.exactImage b⟩

-- #2592 第三项，展开 BarImage，得到原票字面等式。
example (xs : List (Bar P)) :
    ∃ m ≤ 2 * xs.length, ∃ cs : List (Bar (Fin m)),
      ∃ f : OrderEmb (Fin m) P, cs.map (mapBarEmb f) = xs := by
  obtain ⟨m, hm, cs, hx, _⟩ := common_bar_model.mp (sameOrderType_refl xs)
  exact ⟨m, hm, cs, hx⟩

-- #2593 第四项，在两种变换的结果上实例化。
example (s : AltSeq P) (f : OrderEmb P Q) {i : Nat} {a b : Seg Q}
    (ha : (AltSeq.mapEmb f s).items[i]? = some a)
    (hb : (AltSeq.mapEmb f s).items[i+1]? = some b) : b.dir = a.dir.flip :=
  altSeq_adjacent_dir (AltSeq.mapEmb f s) ha hb

example (s : AltSeq P) {i : Nat} {a b : Seg (OrderDual P)}
    (ha : (dualAltSeq s).items[i]? = some a)
    (hb : (dualAltSeq s).items[i+1]? = some b) : b.dir = a.dir.flip :=
  altSeq_adjacent_dir (dualAltSeq s) ha hb

-- #2593 第八项，通则的必要方向与主干里的具体见证。
open ChanTest.Fm10bParity Chan.Audit.Separation.CenterChoice
example {xs : List (Seg P)} {m i : Nat} (r : CutRow xs m)
    (h : Alternating xs) (hi : i+1 < m)
    (he : (r.cut (i+1) - r.cut i) % 2 = 0) : ¬ Alternating r.items := by
  intro hu
  have ho := (O1 r h).mp hu i hi
  omega

#check @ChanTest.SameLevelSearchLeadWitnesses.witness_odd_lead_nonfinal_upper_same_dir7
