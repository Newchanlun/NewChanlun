module

public import ChanLab.Proved.Base.SegmentCut.Signature

/-! 把秩代表严格递增与候选端点相等编成可合成的原拍约束；模型和验票器复用 SegmentCertificate。 -/

@[expose] public section

namespace ChanLab.Base.SegmentCut
open Chan.Defs Chan.Defs.Base Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Center
open ChanLab.Base ChanLab.Base.QueryCertificate ChanLab.Base.SegmentCertificate ChanLab.Signal Chan.Proofs.InterfaceLaws
open Chan.Proofs.KlineBasics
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

theorem adj_ok (g : Slot I → K) (v : K → P) (t : I → Bar P) (hv : ∀ s, v (g s) = slotPrice t s)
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

theorem bar_ok (g : Slot I → K) (v : K → P) (t : I → Bar P) (hv : ∀ s, v (g s) = slotPrice t s)
    {rs : List (Slot I)} (h : Increasing t rs) {k : Key I} {b : MergedBar (Fin rs.length)}
    (hs : staticBar k b = true) (ha : (barAtoms g rs k b).all (Atom.test v) = true) :
    Fits t k (mapMergedBar (ladder t rs h) b) := by
  obtain ⟨hs1,hs2,hs3⟩ := of_decide_eq_true hs
  simp only [barAtoms,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,Atom.test,
    decide_eq_true_eq,hv] at ha
  exact ⟨hs1,hs2,hs3,ha.1,ha.2⟩

theorem pivot_ok (g : Slot I → K) (v : K → P) (t : I → Bar P) (hv : ∀ s, v (g s) = slotPrice t s)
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

theorem rows_ok (g : Slot I → K) (v : K → P) (t : I → Bar P) (hv : ∀ s, v (g s) = slotPrice t s)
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
def form [DecidableEq I] (g : Slot I → K) (ks : List (Pivot I)) (z : RankTicket I) : Option (List (Atom K)) :=
  if within z ks then (rowsForm g z.reps ks z.model).map (adj g z.reps ++ ·) else none

/-- 编译出的守卫通过，足以让目标在既有验价档入口取到同一个模型。 -/
theorem form_sound {n : Nat} [DecidableEq K]
    (g : Slot (Fin n) → K) (v : K → P) (t : Fin n → Bar P)
    (hv : ∀ s, v (g s) = slotPrice t s) (p : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy)
    (log : Receipt n) {ks z as} (cfg : SegRuleConfig) (start : Nat)
    (hp : Prog.verify (oracle t) (readyQ p r (List.finRange n)) log = some (some ks))
    (hz : form g ks z = some as) (ha : as.all (Atom.test v) = true) :
    signature cfg start (parsePens r (klineNormalize p ((List.finRange n).map t)) tie) = modelSig cfg start z := by
  obtain ⟨xs, hl, he⟩ : ∃ xs : List (Bar P), ∃ h : xs.length = n,
      ∀ i : Fin n, xs.get (i.cast h.symm) = t i := ⟨List.ofFn t, by simp, by simp⟩
  subst n
  have eq : xs.get = t := funext he
  subst t
  rw [List.map_get_finRange]
  unfold form at hz
  split at hz
  · rename_i hin
    obtain ⟨ts,ht,rfl⟩ := Option.map_eq_some_iff.mp hz
    simp only [List.all_append,Bool.and_eq_true] at ha
    have hi := (adj_ok g v xs.get hv z.reps).mp ha.1
    have fits := rows_ok g v xs.get hv hi _ _ ht ha.2
    have hk : penKeys? p r xs log = some ks := by simp [penKeys?, hp]
    apply rankedSignature p r tie xs log z (f := ladder xs.get z.reps hi)
    simp [rankEmbedding?,hk,hin,guard,restore_list_correct fits,hi]
  · contradiction

end ChanLab.Base.SegmentCut
