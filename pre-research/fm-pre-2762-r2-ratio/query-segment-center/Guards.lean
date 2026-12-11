import Observe

namespace QSC
open Chan.Defs Chan.Defs.Base Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Order
open ChanLab.Base Chan.Proofs.KlineBasics QCert

inductive Atom (K : Type) where
  | lt (a b : K)
  | eq (a b : K)
  deriving DecidableEq, Repr

def Atom.test {K P : Type} [LinearOrder P] (v : K → P) : Atom K → Bool
  | .lt a b => decide (v a < v b)
  | .eq a b => decide (v a = v b)

variable {I K P : Type} [LinearOrder P]
def adj (g : Slot I → K) : List (Slot I) → List (Atom K)
  | a::b::rest => .lt (g a) (g b) :: adj g (b::rest)
  | _ => []

theorem adj_ok (g : Slot I → K) (v : K → P) (t : I → Bar P) (hv : ∀ s, v (g s) = val t s)
    (ss : List (Slot I)) :
    (adj g ss).all (Atom.test v) = true ↔ Increasing t ss := by
  match ss with
  | [] | [_] => simp [adj,Increasing]
  | a::b::rs =>
    have ih := adj_ok g v t hv (b::rs)
    simp only [adj,List.all_cons,Bool.and_eq_true,Atom.test,decide_eq_true_eq,hv,ih,Increasing,
      List.isChain_cons_cons]
termination_by ss.length

def staticBar (k : Key I) {n} (b : MergedBar (Fin n)) :=
  decide (k.span = b.source ∧ k.lowAt = b.lowAt ∧ k.highAt = b.highAt)
def staticPivot (k : Pivot I) {n} (f : LocalFractal (Fin n)) :=
  decide (k.first = f.first ∧ k.kind = f.kind) && staticBar k.left f.left &&
  staticBar k.middle f.middle && staticBar k.right f.right

def barAtoms (g : Slot I → K) (rs : List (Slot I)) (k : Key I) (b : MergedBar (Fin rs.length)) :
    List (Atom K) :=
  [.eq (g (.lo,k.lo)) (g (rs.get b.range.lo)), .eq (g (.hi,k.hi)) (g (rs.get b.range.hi))]
def pivotAtoms (g : Slot I → K) (rs : List (Slot I)) (k : Pivot I) (f : LocalFractal (Fin rs.length)) :=
  barAtoms g rs k.left f.left ++ barAtoms g rs k.middle f.middle ++ barAtoms g rs k.right f.right

private theorem bar_ok (g : Slot I → K) (v : K → P) (t : I → Bar P) (hv : ∀ s, v (g s) = val t s)
    {rs : List (Slot I)} (h : Increasing t rs) {k : Key I} {b : MergedBar (Fin rs.length)}
    (hs : staticBar k b = true) (ha : (barAtoms g rs k b).all (Atom.test v) = true) :
    Fits t k (mapMergedBar (ladder t rs h) b) := by
  obtain ⟨hs1,hs2,hs3⟩ := of_decide_eq_true hs
  simp only [barAtoms,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,Atom.test,
    decide_eq_true_eq,hv] at ha
  exact ⟨hs1,hs2,hs3,ha.1,ha.2⟩

private theorem pivot_ok (g : Slot I → K) (v : K → P) (t : I → Bar P) (hv : ∀ s, v (g s) = val t s)
    {rs : List (Slot I)} (h : Increasing t rs) {k : Pivot I} {f : LocalFractal (Fin rs.length)}
    (hs : staticPivot k f = true) (ha : (pivotAtoms g rs k f).all (Atom.test v) = true) :
    FitsPivot t k (mapLocalFractal (ladder t rs h) f) := by
  simp only [staticPivot,Bool.and_eq_true,decide_eq_true_eq] at hs
  simp only [pivotAtoms,List.all_append,Bool.and_eq_true] at ha
  exact ⟨hs.1.1.1.1,bar_ok _ _ _ hv h hs.1.1.2 ha.1.1,
    bar_ok _ _ _ hv h hs.1.2 ha.1.2,bar_ok _ _ _ hv h hs.2 ha.2,hs.1.1.1.2⟩

def rowsForm (g : Slot I → K) (rs : List (Slot I)) :
    List (Pivot I) → List (LocalFractal (Fin rs.length)) → Option (List (Atom K))
  | [],[] => some []
  | k::ks,f::fs => if staticPivot k f then (rowsForm g rs ks fs).map (pivotAtoms g rs k f ++ ·) else none
  | _,_ => none

private theorem rows_ok (g : Slot I → K) (v : K → P) (t : I → Bar P) (hv : ∀ s, v (g s) = val t s)
    {rs : List (Slot I)} (h : Increasing t rs) (ks : List (Pivot I)) (fs : List (LocalFractal (Fin rs.length)))
    {as} (hs : rowsForm g rs ks fs = some as) (ha : as.all (Atom.test v) = true) :
    List.Forall₂ (FitsPivot t) ks (fs.map (mapLocalFractal (ladder t rs h))) := by
  induction ks generalizing fs as with
  | nil => cases fs with | nil => exact .nil | cons _ _ => contradiction
  | cons k ks ih =>
    cases fs with
    | nil => contradiction
    | cons f fs =>
      simp only [rowsForm] at hs
      split at hs
      · rename_i hk
        obtain ⟨ts,ht,rfl⟩ := Option.map_eq_some_iff.mp hs
        simp only [List.all_append,Bool.and_eq_true] at ha
        exact .cons (pivot_ok _ _ _ hv _ hk ha.1) (ih _ ht ha.2)
      · contradiction

/-- 一个模型的全部价格前提展平成源键原子；来源身份、档位、窗口只做静态核查。 -/
def form [DecidableEq I] (g : Slot I → K) (ks : List (Pivot I)) (z : Ticket I) : Option (List (Atom K)) :=
  if within z ks then (rowsForm g z.reps ks z.model).map (adj g z.reps ++ ·) else none

theorem form_sound [DecidableEq I] (g : Slot I → K) (v : K → P) (t : I → Bar P)
    (hv : ∀ s, v (g s) = val t s) (p : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy)
    (js : List I) (log : Prog.Log (Query I)) {ks z as} (cfg : SegRuleConfig) (start : Nat)
    (hp : Prog.verify (oracle t) (readyQ p r js) log = some (some ks))
    (hz : form g ks z = some as) (ha : as.all (Atom.test v) = true) :
    signature cfg start (parsePens r (klineNormalize p (js.map t)) tie) = ModelSig cfg start z := by
  unfold form at hz
  split at hz
  · rename_i hin
    obtain ⟨ts,ht,rfl⟩ := Option.map_eq_some_iff.mp hz
    simp only [List.all_append,Bool.and_eq_true] at ha
    have hi := (adj_ok g v t hv z.reps).mp ha.1
    have fits := rows_ok g v t hv hi _ _ ht ha.2
    apply ticket_sound t p r tie js log z cfg start
    simp only [validate,hp,hin,Bool.not_true,Bool.false_eq_true,ite_false,restore_list_correct fits]
    simp [hi]
  · contradiction
end QSC
