import WholeEvidence
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level
namespace R2.Whole
variable {P : Type _} [LinearOrder P]
def Admits (xs : List (Seg P)) (ms : List Nat) (frozen : Option (List (List (Center P)))) (i j : Nat) :=
  ∃ (f : Finished xs) (k : TrendKind), ms[i]?=some f.first ∧ ms[j]?=some f.stop ∧ classifyTrend f=some k ∧
    ∀ zss, frozen=some zss → f.centers=(zss.extract i j).flatten

theorem permits (xs : List (Seg P)) (ms : List Nat) (zss : Option (List (List (Center P)))) (i j : Nat) :
    (bookOracle xs ms zss i j).isSome=true ↔ Admits xs ms zss i j := by
  cases a : ms[i]? with
  | none=>simp [bookOracle,oracle,Admits,a]
  | some lo=>
    cases b : ms[j]? with
    | none=>simp [bookOracle,oracle,Admits,b]
    | some hi=>
      cases zss with
      | none=>
        simp [bookOracle,oracle,Admits,a,b,free_iff]
        grind
      | some frozen=>
        simp [bookOracle,oracle,Admits,a,b,prescribed_iff]
        grind

inductive Legal (xs : List (Seg P)) (ms : List Nat) (zss : Option (List (List (Center P)))) (n : Nat) :
  Nat → List Nat → Prop where
| stop : Legal xs ms zss n n []
| step {i j ps} : i<j → Admits xs ms zss i j → Legal xs ms zss n j ps → Legal xs ms zss n i (j::ps)

theorem equivalence (xs : List (Seg P)) (ms : List Nat) (zss : Option (List (List (Center P)))) (n i ps) :
    Route (fun a b=>(bookOracle xs ms zss a b).isSome) n i ps ↔ Legal xs ms zss n i ps := by
  constructor
  · intro p;induction p with
    | done=>exact .stop
    | step lt e _ ih=>exact .step lt ((permits _ _ _ _ _).1 e) ih
  · intro p;induction p with
    | stop=>exact .done
    | step lt e _ ih=>exact .step lt ((permits _ _ _ _ _).2 e) ih

theorem full_iff (xs : List (Seg P)) (ms : List Nat) (zss : Option (List (List (Center P)))) (n : Nat) :
    (decompose (bookOracle xs ms zss) n).isSome=true ↔ ∃ ps,Legal xs ms zss n 0 ps := by
  rw [decompose_iff];exact exists_congr fun ps=>equivalence _ _ _ _ _ ps
#print axioms full_iff
end R2.Whole
