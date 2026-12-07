import Lean
import Mathlib.Data.Finset.Sort
import Chan.Proofs.OrderIntervals
import ChanTest.OrderIntervalsWitnesses
import Chan.Proofs.HistoryBasics
import Chan.Proofs.SymmetryBasics
import Chan.Proofs.CutChainBasics

open Lean Meta

namespace Chan.Proofs.OrderIntervals

open Chan.Defs.Order Chan.Defs.Path

variable {P Q : Type _} [LinearOrder P] [LinearOrder Q]



axiom VerifyFrozen_contains_refl (a : Bar P) : a.contains a 

axiom VerifyFrozen_contains_trans {a b c : Bar P} (hab : a.contains b) (hbc : b.contains c) :
    a.contains c 

axiom VerifyFrozen_contains_antisymm {a b : Bar P} (hab : a.contains b) (hba : b.contains a) :
    a = b 

axiom VerifyFrozen_strictUp_irrefl (a : Bar P) : ¬ a.strictUp a 

axiom VerifyFrozen_strictUp_trans {a b c : Bar P} (hab : a.strictUp b) (hbc : b.strictUp c) :
    a.strictUp c 

axiom VerifyFrozen_contains_or_strict (a b : Bar P) :
    a.contains b ∨ b.contains a ∨ a.strictUp b ∨ a.strictDown b 

axiom VerifyFrozen_strictUp_not_contains {a b : Bar P} (h : a.strictUp b) :
    ¬ a.contains b ∧ ¬ b.contains a ∧ ¬ a.strictDown b 

axiom VerifyFrozen_ofNonemptyInterval_toNonemptyInterval (b : Bar P) :
    Bar.ofNonemptyInterval b.toNonemptyInterval = b 

axiom VerifyFrozen_toNonemptyInterval_ofNonemptyInterval (b : NonemptyInterval P) :
    (Bar.ofNonemptyInterval b).toNonemptyInterval = b 



axiom VerifyFrozen_overlaps_iff_exists_common (a b : Bar P) :
    overlaps a b ↔ ∃ p, (a.lo ≤ p ∧ p ≤ a.hi) ∧ (b.lo ≤ p ∧ p ≤ b.hi) 

axiom VerifyFrozen_overlaps_iff_lo_le_hi (a b : Bar P) :
    overlaps a b ↔ a.lo ≤ b.hi ∧ b.lo ≤ a.hi 

axiom VerifyFrozen_overlaps_refl (a : Bar P) : overlaps a a 

axiom VerifyFrozen_overlaps_comm (a b : Bar P) : overlaps a b ↔ overlaps b a 

axiom VerifyFrozen_overlaps_of_contains {a b : Bar P} (h : a.contains b) : overlaps a b 

axiom VerifyFrozen_overlaps_of_touch {a b : Bar P} (h : a.hi = b.lo) : overlaps a b 

axiom VerifyFrozen_overlaps_iff_not_gap (a b : Bar P) :
    overlaps a b ↔ ¬ gapUp a b ∧ ¬ gapDown a b 

axiom VerifyFrozen_gapUp_not_gapDown {a b : Bar P} (h : gapUp a b) : ¬ gapDown a b 

axiom VerifyFrozen_gapUp_imp_strictUp {a b : Bar P} (h : gapUp a b) : a.strictUp b 

axiom VerifyFrozen_interInterval_mem_iff (a b : Bar P) (h : overlaps a b) (p : P) :
    ((interInterval a b h).lo ≤ p ∧ p ≤ (interInterval a b h).hi) ↔
      (a.lo ≤ p ∧ p ≤ a.hi) ∧ (b.lo ≤ p ∧ p ≤ b.hi) 

axiom VerifyFrozen_interInterval_contained (a b : Bar P) (h : overlaps a b) :
    a.contains (interInterval a b h) ∧ b.contains (interInterval a b h) 

axiom VerifyFrozen_interInterval_greatest (a b c : Bar P) (h : overlaps a b)
    (hac : a.contains c) (hbc : b.contains c) : (interInterval a b h).contains c 



axiom VerifyFrozen_overlapsList_iff_exists_common (a : Bar P) (bs : List (Bar P)) :
    overlapsList a bs ↔
      ∃ p, (a.lo ≤ p ∧ p ≤ a.hi) ∧ ∀ b ∈ bs, b.lo ≤ p ∧ p ≤ b.hi 

axiom VerifyFrozen_overlapsList_iff_forall_lo_le_hi (a : Bar P) (bs : List (Bar P)) :
    overlapsList a bs ↔ ∀ x ∈ a :: bs, ∀ y ∈ a :: bs, x.lo ≤ y.hi 

axiom VerifyFrozen_overlapsList_iff_pairwise_overlaps (a : Bar P) (bs : List (Bar P)) :
    overlapsList a bs ↔ ∀ x ∈ a :: bs, ∀ y ∈ a :: bs, overlaps x y 

axiom VerifyFrozen_overlapsList_nil (a : Bar P) : overlapsList a [] 

axiom VerifyFrozen_overlapsList_singleton (a b : Bar P) : overlapsList a [b] ↔ overlaps a b 

axiom VerifyFrozen_overlapsList_perm {a c : Bar P} {bs ds : List (Bar P)}
    (h : (a :: bs).Perm (c :: ds)) : overlapsList a bs ↔ overlapsList c ds 

axiom VerifyFrozen_overlapsList_of_superset {a c : Bar P} {bs ds : List (Bar P)}
    (h : ∀ x ∈ c :: ds, x ∈ a :: bs) (hab : overlapsList a bs) : overlapsList c ds 

axiom VerifyFrozen_overlapsList?_iff_exists_common (bs : List (Bar P)) :
    overlapsList? bs ↔ bs ≠ [] ∧ ∃ p, ∀ b ∈ bs, b.lo ≤ p ∧ p ≤ b.hi 

axiom VerifyFrozen_hullInterval_contains_head (a : Bar P) (bs : List (Bar P)) :
    (hullInterval a bs).contains a 

axiom VerifyFrozen_hullInterval_contains_mem (a : Bar P) (bs : List (Bar P)) {b : Bar P} (hb : b ∈ bs) :
    (hullInterval a bs).contains b 

axiom VerifyFrozen_hullInterval_least (a c : Bar P) (bs : List (Bar P))
    (hca : c.contains a) (hcb : ∀ b ∈ bs, c.contains b) :
    c.contains (hullInterval a bs) 

axiom VerifyFrozen_hullInterval_lo_attained (a : Bar P) (bs : List (Bar P)) :
    ∃ x ∈ a :: bs, (hullInterval a bs).lo = x.lo 

axiom VerifyFrozen_hullInterval_hi_attained (a : Bar P) (bs : List (Bar P)) :
    ∃ x ∈ a :: bs, (hullInterval a bs).hi = x.hi 

axiom VerifyFrozen_hullInterval_perm {a c : Bar P} {bs ds : List (Bar P)}
    (h : (a :: bs).Perm (c :: ds)) : hullInterval a bs = hullInterval c ds 



axiom VerifyFrozen_relPos_holds (a b : CoreHull P) : (relPos a b).Holds a b 

axiom VerifyFrozen_relPos_eq_of_holds {a b : CoreHull P} {k : RelPos} (h : k.Holds a b) :
    relPos a b = k 

axiom VerifyFrozen_relPos_holds_iff (a b : CoreHull P) (k : RelPos) :
    k.Holds a b ↔ relPos a b = k 


def VerifyFrozen_relPosSwap : RelPos → RelPos
  | .separatedUp => .separatedDown
  | .separatedDown => .separatedUp
  | .expansionUp => .expansionDown
  | .expansionDown => .expansionUp
  | .coresOverlap => .coresOverlap

axiom VerifyFrozen_relPos_swap (a b : CoreHull P) : relPos b a = relPosSwap (relPos a b) 

axiom VerifyFrozen_relPos_self (a : CoreHull P) : relPos a a = .coresOverlap 

axiom VerifyFrozen_relPos_separatedUp_iff (a b : CoreHull P) :
    relPos a b = .separatedUp ↔ a.hull.hi < b.hull.lo 

axiom VerifyFrozen_relPos_expansionUp_iff (a b : CoreHull P) :
    relPos a b = .expansionUp ↔ a.core.hi < b.core.lo ∧ b.hull.lo ≤ a.hull.hi 

axiom VerifyFrozen_relPos_coresOverlap_iff (a b : CoreHull P) :
    relPos a b = .coresOverlap ↔ overlaps a.core b.core 

axiom VerifyFrozen_relPos_expansion_imp_hulls_overlap {a b : CoreHull P}
    (h : relPos a b = .expansionUp ∨ relPos a b = .expansionDown) :
    overlaps a.hull b.hull 

axiom VerifyFrozen_relPos_of_mapBarEmb (f : OrderEmb P Q) {a b : CoreHull P} {a' b' : CoreHull Q}
    (hac : a'.core = mapBarEmb f a.core) (hah : a'.hull = mapBarEmb f a.hull)
    (hbc : b'.core = mapBarEmb f b.core) (hbh : b'.hull = mapBarEmb f b.hull) :
    relPos a' b' = relPos a b 

axiom VerifyFrozen_relPos_of_dualBar {a b : CoreHull P} {a' b' : CoreHull (OrderDual P)}
    (hac : a'.core = dualBar a.core) (hah : a'.hull = dualBar a.hull)
    (hbc : b'.core = dualBar b.core) (hbh : b'.hull = dualBar b.hull) :
    relPos a' b' = relPosSwap (relPos a b) 



axiom VerifyFrozen_mapBar_contains (q : Quantizer P Q) {a b : Bar P} (h : a.contains b) :
    (q.mapBar a).contains (q.mapBar b) 

axiom VerifyFrozen_mapBar_overlaps (q : Quantizer P Q) {a b : Bar P} (h : overlaps a b) :
    overlaps (q.mapBar a) (q.mapBar b) 

axiom VerifyFrozen_mapBar_overlapsList (q : Quantizer P Q) {a : Bar P} {bs : List (Bar P)}
    (h : overlapsList a bs) : overlapsList (q.mapBar a) (bs.map q.mapBar) 

axiom VerifyFrozen_mapBar_hullInterval (q : Quantizer P Q) (a : Bar P) (bs : List (Bar P)) :
    q.mapBar (hullInterval a bs) = hullInterval (q.mapBar a) (bs.map q.mapBar) 

axiom VerifyFrozen_mapBar_gap_reflect (q : Quantizer P Q) {a b : Bar P}
    (h : gapUp (q.mapBar a) (q.mapBar b)) : gapUp a b 

end Chan.Proofs.OrderIntervals

namespace ChanTest.OrderIntervalsWitnesses

open Chan.Defs.Order


abbrev VerifyFrozen_Price := Fin 4


def VerifyFrozen_point (p : Price) : Bar Price := ⟨p, p, le_rfl⟩


def VerifyFrozen_flat : Quantizer Price Price := ⟨fun _ => 0, fun _ => le_rfl⟩


def VerifyFrozen_seg (x y : Price) : Bar Price :=
  ⟨min x y, max x y, le_trans (min_le_left x y) (le_max_left x y)⟩

axiom VerifyFrozen_flat_loses_gapUp : gapUp (point 0) (point 2) ∧
    ¬ gapUp (flat.mapBar (point 0)) (flat.mapBar (point 2)) 

axiom VerifyFrozen_flat_loses_gapDown : gapDown (point 2) (point 0) ∧
    ¬ gapDown (flat.mapBar (point 2)) (flat.mapBar (point 0)) 

axiom VerifyFrozen_joined_three_no_common : (2 : Price) < 3 ∧ (0 : Price) < 3 ∧ (0 : Price) < 1 ∧
    (seg 2 3).hi = (seg 3 0).hi ∧ (seg 3 0).lo = (seg 0 1).lo ∧
    overlaps (seg 2 3) (seg 3 0) ∧ overlaps (seg 3 0) (seg 0 1) ∧
    ¬ overlapsList (seg 2 3) [seg 3 0, seg 0 1] 

axiom VerifyFrozen_touch_single_price : (seg 0 1).hi = (seg 1 2).lo ∧ overlaps (seg 0 1) (seg 1 2) ∧
    (∀ p : Price, ((seg 0 1).lo ≤ p ∧ p ≤ (seg 0 1).hi ∧
      (seg 1 2).lo ≤ p ∧ p ≤ (seg 1 2).hi) ↔ p = 1) 

axiom VerifyFrozen_joined_three_single_price : overlapsList (seg 2 3) [seg 3 0, seg 0 2] ∧
    (∀ p : Price, (∀ b ∈ [seg 2 3, seg 3 0, seg 0 2], b.lo ≤ p ∧ p ≤ b.hi) ↔ p = 2) 

end ChanTest.OrderIntervalsWitnesses

namespace Chan.Proofs.HistoryBasics

open Chan.Defs.Path

variable {A B : Type*}



axiom VerifyFrozen_confirmed_append {f : History A → B} {h : History A} (hc : Confirmed f h)
    (t : History A) : Confirmed f (h ++ t) 

axiom VerifyFrozen_confirmed_of_isPrefix {f : History A → B} {h t : History A} (hc : Confirmed f h)
    (hp : IsPrefix h t) : Confirmed f t ∧ f t = f h 

axiom VerifyFrozen_confirmed_iff_forall_extension (f : History A → B) (h : History A) :
    Confirmed f h ↔ ∀ t, IsPrefix h t → f t = f h 

axiom VerifyFrozen_confirmedOn_of_confirmed {f : History A → B} {h : History A} (hc : Confirmed f h)
    (samples : List (History A)) : ConfirmedOn samples f h 

axiom VerifyFrozen_confirmed_iff_forall_confirmedOn (f : History A → B) (h : History A) :
    Confirmed f h ↔ ∀ samples : List (History A), ConfirmedOn samples f h 



axiom VerifyFrozen_pendingCandidates_mem {f : History A → B} {h : History A} {legal : History A → Prop}
    [inst : PendingCandidates f h legal] (tail : History A) (hl : legal (h ++ tail)) :
    f (h ++ tail) ∈ inst.values 

axiom VerifyFrozen_pendingCandidates_witness {f : History A → B} {h : History A} {legal : History A → Prop}
    [inst : PendingCandidates f h legal] {b : B} (hb : b ∈ inst.values) :
    ∃ tail, legal (h ++ tail) ∧ f (h ++ tail) = b 

axiom VerifyFrozen_finiteImage_values_perm {possible : B → Prop} (i j : FiniteImage possible) :
    i.values.Perm j.values 

axiom VerifyFrozen_confirmed_iff_values_eq_singleton (f : History A → B) (h : History A)
    [inst : PendingCandidates f h (fun _ => True)] :
    Confirmed f h ↔ inst.values = [f h] 

axiom VerifyFrozen_sampleCandidatesOn_subset [DecidableEq B] (legal : History A → Bool)
    (f : History A → B) (h : History A) (samples : List (History A))
    [inst : PendingCandidates f h (fun x => legal x = true)] :
    ∀ b ∈ sampleCandidatesOn legal f h samples, b ∈ inst.values 

axiom VerifyFrozen_sampleCandidatesOn_nodup [DecidableEq B] (legal : History A → Bool)
    (f : History A → B) (h : History A) (samples : List (History A)) :
    (sampleCandidatesOn legal f h samples).Nodup 



axiom VerifyFrozen_revision_rewritten_eq_zero_iff {Key : Type*} [DecidableEq B] (h : History A)
    (tail : List A) (addresses : List Key) (distinct : addresses.Nodup) (level : Key → Nat)
    (readAt : History A → Key → Option B) :
    (RevisionCount.measure h tail addresses distinct level readAt).rewritten = 0 ↔
      ∀ k ∈ addresses, (readAt h k).isSome → readAt (h ++ tail) k = readAt h k 

axiom VerifyFrozen_revision_deepest_eq_none_iff {Key : Type*} [DecidableEq B] (h : History A)
    (tail : List A) (addresses : List Key) (distinct : addresses.Nodup) (level : Key → Nat)
    (readAt : History A → Key → Option B) :
    (RevisionCount.measure h tail addresses distinct level readAt).deepest = none ↔
      (RevisionCount.measure h tail addresses distinct level readAt).rewritten = 0 

axiom VerifyFrozen_revision_zero_of_confirmed {Key : Type*} [DecidableEq B] (h : History A)
    (tail : List A) (addresses : List Key) (distinct : addresses.Nodup) (level : Key → Nat)
    (readAt : History A → Key → Option B)
    (hc : ∀ k ∈ addresses, Confirmed (fun x => readAt x k) h) :
    RevisionCount.measure h tail addresses distinct level readAt = ⟨0, none⟩ 

axiom VerifyFrozen_revision_nil_tail {Key : Type*} [DecidableEq B] (h : History A)
    (addresses : List Key) (distinct : addresses.Nodup) (level : Key → Nat)
    (readAt : History A → Key → Option B) :
    RevisionCount.measure h [] addresses distinct level readAt = ⟨0, none⟩ 

axiom VerifyFrozen_revision_rewritten_le {Key : Type*} [DecidableEq B] (h : History A)
    (tail : List A) (addresses : List Key) (distinct : addresses.Nodup) (level : Key → Nat)
    (readAt : History A → Key → Option B) :
    (RevisionCount.measure h tail addresses distinct level readAt).rewritten ≤
      addresses.length 

axiom VerifyFrozen_revision_deepest_spec {Key : Type*} [DecidableEq B] (h : History A)
    (tail : List A) (addresses : List Key) (distinct : addresses.Nodup) (level : Key → Nat)
    (readAt : History A → Key → Option B) {d : Nat}
    (hd : (RevisionCount.measure h tail addresses distinct level readAt).deepest = some d) :
    (∃ k ∈ addresses, level k = d ∧ (readAt h k).isSome ∧ readAt h k ≠ readAt (h ++ tail) k) ∧
      ∀ k ∈ addresses, (readAt h k).isSome → readAt h k ≠ readAt (h ++ tail) k →
        level k ≤ d 


axiom VerifyFrozen_revision_unbounded (n : Nat) :
    ∃ (h : History Unit) (addresses : List Nat) (distinct : addresses.Nodup),
      (RevisionCount.measure h [()] addresses distinct (fun k => k)
        (fun x k => if k < x.length then some x.length else none)).rewritten = n 



axiom VerifyFrozen_delayedCausal_succ {f : History A → Nat → B} {k : Nat} (hk : DelayedCausal f k) :
    DelayedCausal f (k + 1) 

axiom VerifyFrozen_delayedCausal_of_le {f : History A → Nat → B} {k k' : Nat} (hk : DelayedCausal f k)
    (hle : k ≤ k') : DelayedCausal f k' 

axiom VerifyFrozen_delayedCausal_iff_confirmed (f : History A → Nat → B) (k : Nat) :
    DelayedCausal f k ↔
      ∀ (h : History A) (i : Nat), i + k < h.length → Confirmed (fun x => f x i) h 

axiom VerifyFrozen_delayedCausalOn_of_delayedCausal {f : History A → Nat → B} {k : Nat}
    (hk : DelayedCausal f k) (samples : List (History A)) :
    DelayedCausalOn samples f k 


axiom VerifyFrozen_not_delayedCausal_length (k : Nat) :
    ¬ DelayedCausal (fun (h : History Unit) (_ : Nat) => h.length) k 



axiom VerifyFrozen_limitStableTo_unique {f : History A → B} {stream : Nat → A} {v w : B}
    (hv : LimitStableTo f stream v) (hw : LimitStableTo f stream w) : v = w 

axiom VerifyFrozen_limitStableTo_of_confirmed_prefix {f : History A → B} {stream : Nat → A} {n : Nat}
    (hc : Confirmed f (List.ofFn (fun i : Fin n => stream i.val))) :
    LimitStableTo f stream (f (List.ofFn (fun i : Fin n => stream i.val))) 

axiom VerifyFrozen_limitStableTo_iff_stableBetween (f : History A → B) (stream : Nat → A) (v : B) :
    LimitStableTo f stream v ↔
      ∃ n, f (List.ofFn (fun i : Fin n => stream i.val)) = v ∧
        ∀ m, StableBetween f stream n m 

axiom VerifyFrozen_limitStableTo_iff_spectrum_singleton (f : History A → B) (stream : Nat → A) (v : B)
    [s : TailSpectrum (fun n => f (List.ofFn (fun i : Fin n => stream i.val)))] :
    LimitStableTo f stream v ↔ s.recurrent.values = [v] 

end Chan.Proofs.HistoryBasics

namespace Chan.Proofs.SymmetryBasics

open Chan.Defs.Order Chan.Defs.Path

universe u v w

variable {P : Type u} {Q : Type v} {R : Type w} [LinearOrder P] [LinearOrder Q] [LinearOrder R]




def VerifyFrozen_embId : OrderEmb P P := ⟨fun x => x, fun _ _ => Iff.rfl⟩


def VerifyFrozen_embComp (g : OrderEmb Q R) (f : OrderEmb P Q) : OrderEmb P R :=
  ⟨fun x => g.apply (f.apply x), fun a b => (g.le_iff _ _).trans (f.le_iff a b)⟩


def VerifyFrozen_embDual (f : OrderEmb P Q) : OrderEmb (OrderDual P) (OrderDual Q) :=
  ⟨fun x => OrderDual.toDual (f.apply (OrderDual.ofDual x)),
    fun a b => f.le_iff (OrderDual.ofDual b) (OrderDual.ofDual a)⟩


def VerifyFrozen_embUndual : OrderEmb (OrderDual (OrderDual P)) P :=
  ⟨fun x => OrderDual.ofDual (OrderDual.ofDual x), fun _ _ => Iff.rfl⟩


def VerifyFrozen_embQuantizer (f : OrderEmb P Q) : Quantizer P Q :=
  ⟨f.apply, fun h => (f.le_iff _ _).2 h⟩


def VerifyFrozen_SameOrderType {S : Type v} {T : Type w} [LinearOrder S] [LinearOrder T]
    (xs : List (Bar S)) (ys : List (Bar T)) : Prop :=
  xs.length = ys.length ∧
    ∀ (i j : Nat) (x x' : Bar S) (y y' : Bar T),
      xs[i]? = some x → xs[j]? = some x' → ys[i]? = some y → ys[j]? = some y' →
        (x.lo ≤ x'.lo ↔ y.lo ≤ y'.lo) ∧ (x.lo ≤ x'.hi ↔ y.lo ≤ y'.hi) ∧
        (x.hi ≤ x'.lo ↔ y.hi ≤ y'.lo) ∧ (x.hi ≤ x'.hi ↔ y.hi ≤ y'.hi)



axiom VerifyFrozen_dualBar_injective : Function.Injective (dualBar (P := P)) 

axiom VerifyFrozen_dualBar_dualBar (b : Bar P) : mapBarEmb embUndual (dualBar (dualBar b)) = b 

axiom VerifyFrozen_dualBar_contains (a b : Bar P) :
    (dualBar a).contains (dualBar b) ↔ a.contains b 

axiom VerifyFrozen_dualBar_gapUp (a b : Bar P) : gapUp (dualBar a) (dualBar b) ↔ gapDown a b 

axiom VerifyFrozen_dualBar_gapDown (a b : Bar P) : gapDown (dualBar a) (dualBar b) ↔ gapUp a b 

axiom VerifyFrozen_dualBar_strictUp (a b : Bar P) :
    (dualBar a).strictUp (dualBar b) ↔ a.strictDown b 

axiom VerifyFrozen_dualBar_strictDown (a b : Bar P) :
    (dualBar a).strictDown (dualBar b) ↔ a.strictUp b 



axiom VerifyFrozen_emb_injective (f : OrderEmb P Q) : Function.Injective f.apply 

axiom VerifyFrozen_emb_strictMono (f : OrderEmb P Q) : StrictMono f.apply 

axiom VerifyFrozen_mapBarEmb_injective (f : OrderEmb P Q) : Function.Injective (mapBarEmb f) 

axiom VerifyFrozen_mapBarEmb_id (b : Bar P) : mapBarEmb embId b = b 

axiom VerifyFrozen_mapBarEmb_comp (g : OrderEmb Q R) (f : OrderEmb P Q) (b : Bar P) :
    mapBarEmb (embComp g f) b = mapBarEmb g (mapBarEmb f b) 

axiom VerifyFrozen_mapBarEmb_dualBar (f : OrderEmb P Q) (b : Bar P) :
    dualBar (mapBarEmb f b) = mapBarEmb (embDual f) (dualBar b) 

axiom VerifyFrozen_mapBarEmb_eq_mapBar (f : OrderEmb P Q) (b : Bar P) :
    mapBarEmb f b = (embQuantizer f).mapBar b 

axiom VerifyFrozen_mapBarEmb_contains (f : OrderEmb P Q) (a b : Bar P) :
    (mapBarEmb f a).contains (mapBarEmb f b) ↔ a.contains b 

axiom VerifyFrozen_mapBarEmb_gapUp (f : OrderEmb P Q) (a b : Bar P) :
    gapUp (mapBarEmb f a) (mapBarEmb f b) ↔ gapUp a b 

axiom VerifyFrozen_mapBarEmb_gapDown (f : OrderEmb P Q) (a b : Bar P) :
    gapDown (mapBarEmb f a) (mapBarEmb f b) ↔ gapDown a b 

axiom VerifyFrozen_mapBarEmb_strictUp (f : OrderEmb P Q) (a b : Bar P) :
    (mapBarEmb f a).strictUp (mapBarEmb f b) ↔ a.strictUp b 

axiom VerifyFrozen_mapBarEmb_strictDown (f : OrderEmb P Q) (a b : Bar P) :
    (mapBarEmb f a).strictDown (mapBarEmb f b) ↔ a.strictDown b 

axiom VerifyFrozen_mapBarEmb_strictAbove (f : OrderEmb P Q) (a : Bar P) (p : P) :
    strictAbove (mapBarEmb f a) (f.apply p) ↔ strictAbove a p 

axiom VerifyFrozen_mapBarEmb_strictBelow (f : OrderEmb P Q) (a : Bar P) (p : P) :
    strictBelow (mapBarEmb f a) (f.apply p) ↔ strictBelow a p 



axiom VerifyFrozen_sameOrderType_refl {S : Type v} [LinearOrder S] (xs : List (Bar S)) :
    SameOrderType xs xs 

axiom VerifyFrozen_sameOrderType_symm {S : Type v} {T : Type w} [LinearOrder S] [LinearOrder T]
    {xs : List (Bar S)} {ys : List (Bar T)} (h : SameOrderType xs ys) :
    SameOrderType ys xs 

axiom VerifyFrozen_sameOrderType_trans {S : Type u} {T : Type v} {U : Type w}
    [LinearOrder S] [LinearOrder T] [LinearOrder U]
    {xs : List (Bar S)} {ys : List (Bar T)} {zs : List (Bar U)}
    (h1 : SameOrderType xs ys) (h2 : SameOrderType ys zs) : SameOrderType xs zs 

axiom VerifyFrozen_sameOrderType_map_emb (f : OrderEmb P Q) (xs : List (Bar P)) :
    SameOrderType xs (xs.map (mapBarEmb f)) 

axiom VerifyFrozen_compress_sameOrderType (bars : List (Bar P)) :
    SameOrderType bars (SmallModel.compress bars).cells 

axiom VerifyFrozen_sameOrderType_overlaps {S : Type v} {T : Type w} [LinearOrder S] [LinearOrder T]
    {a b : Bar S} {c d : Bar T} (h : SameOrderType [a, b] [c, d]) :
    overlaps a b ↔ overlaps c d 

axiom VerifyFrozen_sameOrderType_overlapsList? {S : Type v} {T : Type w} [LinearOrder S] [LinearOrder T]
    {xs : List (Bar S)} {ys : List (Bar T)} (h : SameOrderType xs ys) :
    overlapsList? xs ↔ overlapsList? ys 


def VerifyFrozen_BarImage {m : Nat} (cs : List (Bar (Fin m))) (xs : List (Bar P)) : Prop :=
  ∃ f : OrderEmb (Fin m) P, cs.map (mapBarEmb f) = xs


abbrev VerifyFrozen_HasBelow (xs : List (Bar P)) : Prop :=
  ∃ p : P, ∀ b ∈ xs, p < b.lo


axiom VerifyFrozen_common_bar_model {xs : List (Bar P)} {ys : List (Bar Q)} :
    SameOrderType xs ys ↔
      ∃ m ≤ 2 * xs.length, ∃ cs : List (Bar (Fin m)),
        BarImage cs xs ∧ BarImage cs ys 


axiom VerifyFrozen_bar_natural_invariant (Φ : List (Bar P) → Prop) (Ψ : List (Bar Q) → Prop)
    (test : ∀ m, List (Bar (Fin m)) → Prop)
    (hP : ∀ m (cs : List (Bar (Fin m))) (f : OrderEmb (Fin m) P),
      Φ (cs.map (mapBarEmb f)) ↔ test m cs)
    (hQ : ∀ m (cs : List (Bar (Fin m))) (g : OrderEmb (Fin m) Q),
      Ψ (cs.map (mapBarEmb g)) ↔ test m cs)
    {xs : List (Bar P)} {ys : List (Bar Q)} (h : SameOrderType xs ys) :
    Φ xs ↔ Ψ ys 


axiom VerifyFrozen_small_model_reduction {n : Nat}
    (Φ : List (Bar P) → Prop) (φ : List (Bar (Fin (2 * n + 1))) → Prop)
    (hΦ : ∀ xs ys, xs.length = n → SameOrderType xs ys → (Φ xs ↔ φ ys))
    (hsmall : ∀ ys, ys.length = n → φ ys) :
    ∀ xs, xs.length = n → Φ xs 


axiom VerifyFrozen_nonnatural_witness :
    let xs : List (Bar (Fin 4)) := [⟨2, 2, by decide⟩]
    HasBelow xs ∧ ¬HasBelow (SmallModel.compress xs).cells 

end Chan.Proofs.SymmetryBasics

namespace Chan.Proofs.CutChainBasics

open Chan.Defs.Alt




def VerifyFrozen_blocksOf {n : Nat} (row : CutChain n) : List (Nat × Nat) :=
  row.marks.zip row.marks.tail


def VerifyFrozen_allBlocks {n : Nat} (cuts : NestedCuts n) : List (Nat × Nat) :=
  cuts.rows.flatMap blocksOf


def VerifyFrozen_ThreeFold {n : Nat} (cuts : NestedCuts n) : Prop :=
  ∀ p ∈ cuts.rows.zip cuts.rows.tail, ∀ b ∈ blocksOf p.2,
    3 ≤ ((blocksOf p.1).filter (fun c => decide (b.1 ≤ c.1 ∧ c.2 ≤ b.2))).length



axiom VerifyFrozen_blocksOf_length {n : Nat} (row : CutChain n) :
    (blocksOf row).length = row.marks.length - 1 

axiom VerifyFrozen_blocksOf_lt {n : Nat} (row : CutChain n) : ∀ b ∈ blocksOf row, b.1 < b.2 

axiom VerifyFrozen_blocksOf_bounded {n : Nat} (row : CutChain n) : ∀ b ∈ blocksOf row, b.2 ≤ n 

axiom VerifyFrozen_blocksOf_pairwise_disjoint {n : Nat} (row : CutChain n) :
    (blocksOf row).Pairwise (fun a b => a.2 ≤ b.1) 

axiom VerifyFrozen_blocksOf_length_le {n : Nat} (row : CutChain n) : (blocksOf row).length ≤ n 

axiom VerifyFrozen_blocksOf_unique_cover {n : Nat} (row : CutChain n) (i : Nat) {k k' : Nat}
    {b b' : Nat × Nat} (hk : (blocksOf row)[k]? = some b) (hk' : (blocksOf row)[k']? = some b')
    (hb : b.1 ≤ i ∧ i < b.2) (hb' : b'.1 ≤ i ∧ i < b'.2) : k = k' 

axiom VerifyFrozen_blocksOf_cover_iff {n : Nat} (row : CutChain n) (i : Nat) :
    (∃ b ∈ blocksOf row, b.1 ≤ i ∧ i < b.2) ↔
      (∃ lo ∈ row.marks.head?, lo ≤ i) ∧ (∃ hi ∈ row.marks.getLast?, i < hi) 



axiom VerifyFrozen_nested_trans {n : Nat} (cuts : NestedCuts n) {r s : Nat} {lower upper : CutChain n}
    (hrs : r ≤ s) (hr : cuts.rows[r]? = some lower) (hs : cuts.rows[s]? = some upper) :
    ∀ j ∈ upper.marks, j ∈ lower.marks 

axiom VerifyFrozen_nestedCuts_laminar {n : Nat} (cuts : NestedCuts n) : Laminar (allBlocks cuts) 

axiom VerifyFrozen_upper_block_union_of_lower {n : Nat} (cuts : NestedCuts n) {r s : Nat}
    {lower upper : CutChain n} (hrs : r ≤ s) (hr : cuts.rows[r]? = some lower)
    (hs : cuts.rows[s]? = some upper) :
    ∀ c ∈ blocksOf lower, ∀ b ∈ blocksOf upper,
      c.2 ≤ b.1 ∨ b.2 ≤ c.1 ∨ (b.1 ≤ c.1 ∧ c.2 ≤ b.2) 



axiom VerifyFrozen_multiAddress_length {n : Nat} (cuts : NestedCuts n) (i : Fin n) :
    (MultiAddress cuts i).length = cuts.rows.length 

axiom VerifyFrozen_multiAddress_some_iff {n : Nat} (cuts : NestedCuts n) (i : Fin n) (r k : Nat) :
    (MultiAddress cuts i)[r]? = some (some k) ↔
      ∃ row b, cuts.rows[r]? = some row ∧ (blocksOf row)[k]? = some b ∧
        b.1 ≤ i.val ∧ i.val < b.2 

axiom VerifyFrozen_multiAddress_none_iff {n : Nat} (cuts : NestedCuts n) (i : Fin n) (r : Nat) :
    (MultiAddress cuts i)[r]? = some none ↔
      ∃ row, cuts.rows[r]? = some row ∧ ∀ b ∈ blocksOf row, ¬ (b.1 ≤ i.val ∧ i.val < b.2) 

axiom VerifyFrozen_multiAddress_mono {n : Nat} (cuts : NestedCuts n) {i j : Fin n} (hij : i ≤ j)
    {r k k' : Nat} (hi : (MultiAddress cuts i)[r]? = some (some k))
    (hj : (MultiAddress cuts j)[r]? = some (some k')) : k ≤ k' 

axiom VerifyFrozen_multiAddress_upper_some_imp_lower {n : Nat} (cuts : NestedCuts n) (i : Fin n)
    {r s k : Nat} (hrs : r ≤ s) (hs : (MultiAddress cuts i)[s]? = some (some k)) :
    ∃ k', (MultiAddress cuts i)[r]? = some (some k') 



axiom VerifyFrozen_threeFold_blocks_mul_le {n : Nat} (cuts : NestedCuts n) (h3 : ThreeFold cuts)
    {r : Nat} {lower upper : CutChain n} (hr : cuts.rows[r]? = some lower)
    (hs : cuts.rows[r + 1]? = some upper) :
    3 * (blocksOf upper).length ≤ (blocksOf lower).length 

axiom VerifyFrozen_threeFold_blocks_pow_le {n : Nat} (cuts : NestedCuts n)
    (h3 : ThreeFold cuts)
    (h0 : ∀ first ∈ cuts.rows.take 1, ∀ b ∈ blocksOf first, b.1 + 3 ≤ b.2)
    {r : Nat} {row : CutChain n} (hr : cuts.rows[r]? = some row) :
    (blocksOf row).length ≤ n / 3 ^ (r + 1) 

axiom VerifyFrozen_threeFold_depth_bound {n : Nat} (cuts : NestedCuts n)
    (h3 : ThreeFold cuts)
    (h0 : ∀ first ∈ cuts.rows.take 1, ∀ b ∈ blocksOf first, b.1 + 3 ≤ b.2)
    {r : Nat} {row : CutChain n} (hr : cuts.rows[r]? = some row)
    (hne : blocksOf row ≠ []) : 3 ^ (r + 1) ≤ n 

end Chan.Proofs.CutChainBasics


set_option pp.universes true
#check @Chan.Proofs.SymmetryBasics.VerifyFrozen_small_model_reduction
