import WholeEvidence
import Recovery
import DirectionalBooks
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level ChanLab.Tower R2.Interval R2.Directional
namespace R2.Whole
variable {P : Type} [LinearOrder P] {xs ys : List (Seg P)}
theorem refit_unchanged (pre : xs <+: ys) (a b : Nat) (hb : b≤xs.length) :
    (free xs a b).isSome=(free ys a b).isSome := by
  apply Bool.eq_iff_iff.mpr
  rw [free_iff,free_iff]
  constructor
  · rintro ⟨f,k,ha,hb,hk⟩;exact ⟨extendBook pre f,k,ha,hb,hk⟩
  · rintro ⟨f,k,ha,ht,hk⟩
    have c := (clipped_search_iff ys a b (Nat.le_trans hb pre.length_le) k).2 ⟨f,ha,ht,hk⟩
    obtain ⟨s,rfl⟩ := pre
    rw [List.take_append_of_le_length hb] at c
    obtain ⟨g,hg⟩:=(clipped_search_iff xs a b hb k).1 c
    exact ⟨g,k,hg⟩

def refitEdge (r : BlockRule.{0}) (k : Nat) (xs : List (Seg P)) (i j : Nat) :=
    (bookOracle xs (marks r k xs) none i j).isSome
def latestIndex (r : BlockRule.{0}) (k : Nat) (xs : List (Seg P)) :=
  latest (refitEdge r k xs) ((marks r k xs).length-1)
theorem marks_pre {r : BlockRule.{0}} (hl : InterfaceLaws r) (hd : DeterministicRule r) (k : Nat)
    (pre : xs <+: ys) : marks r k xs <+: marks r k ys :=
  List.cons_prefix_cons.mpr ⟨rfl,confirmedRow_mono hl hd k pre⟩

theorem refit_old_edge {r : BlockRule.{0}} (hl : InterfaceLaws r) (hd : DeterministicRule r)
    (pre : xs <+: ys) (k i j : Nat) (ij : i<j) (jb : j≤(marks r k xs).length-1) :
    refitEdge r k xs i j = refitEdge r k ys i j := by
  let ms:=marks r k xs
  have ln : 0<ms.length := by simp [ms,marks]
  have jl : j<ms.length := by change j≤ms.length-1 at jb;omega
  have il : i<ms.length := by omega
  have a:= getElem?_of_prefix (marks_pre hl hd k pre) il
  have b:= getElem?_of_prefix (marks_pre hl hd k pre) jl
  unfold refitEdge bookOracle oracle
  rw [←a,←b]
  have hx : (marks r k xs)[i]?=some (ms[i]) := List.getElem?_eq_getElem il
  have hy : (marks r k xs)[j]?=some (ms[j]) := List.getElem?_eq_getElem jl
  rw [hx,hy]
  exact refit_unchanged pre _ _ ((true_bounds r k xs).2 _ (List.getElem_mem jl))

theorem actual_latest_mono {r : BlockRule.{0}} (hl : InterfaceLaws r) (hd : DeterministicRule r)
    (pre : xs <+: ys) (k : Nat) :
    latestIndex r k xs ≤ latestIndex r k ys := by
  have h:=(marks_pre hl hd k pre).length_le
  apply latest_mono (by omega)
  intro a b lt hb hit;exact refit_old_edge hl hd pre k a b lt hb ▸ hit
#print axioms refit_old_edge
#print axioms actual_latest_mono
end R2.Whole
