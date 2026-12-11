import FeedbackStable
import FeedbackDepth
import Readout
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Limits
open Chan.Proofs.CanonicalTower ChanLab.Tower ChanLab.Signal
open R2.Directional R2.CanonDeep R2.StreamDepth R2.UniversalStream
namespace R2.Feedback
variable {P : Type _} [LinearOrder P]

/-- 已发布的绝对块尾；没有该反馈层或该层没有发布时均为空。 -/
def published (pol : CenterPolicy) (k : Nat) (a : AltSeq P) : List Nat :=
  ((travel pol 0 (Stage.bottom a) (k+1)).map fun s => s.raw.tail).getD []

theorem published_mono (pol : CenterPolicy) (k : Nat) {a b : AltSeq P} (hp : a.items <+: b.items) :
    published pol k a <+: published pol k b := by
  unfold published
  cases ha : travel pol 0 (Stage.bottom a) (k+1) with
  | none => simp
  | some s =>
    obtain ⟨t,e,_,_,_,raw⟩ := base_mono pol _ hp ha
    simp only [e,Option.map_some,Option.getD_some]
    obtain ⟨tail,h⟩ := raw
    rw [←h];cases s.raw with
    | nil => exact List.nil_prefix
    | cons a l => exact List.prefix_append l tail

theorem published_bound (pol : CenterPolicy) (k : Nat) (a : AltSeq P) :
    ∀ i ∈ published pol k a, i≤a.items.length := by
  unfold published
  cases e : travel pol 0 (Stage.bottom a) (k+1) with
  | none => simp
  | some s =>
    obtain ⟨_,_,gs,_,_,_⟩ := base_mono pol _ (show a.items <+: a.items by rfl) e
    intro i hi; exact gs.bounded i (List.mem_of_mem_tail hi)

def times (N w : Nat) := vlist N (fun i=>(i+1)*w)
theorem timeSnoc (N w : Nat) : times (N+1) w = times N w ++ [(N+1)*w] := vl_end _ _
theorem timesAt (p : CenterPolicy) (k N : Nat) (hn : 0<N) :
    published p k (base (clock k N)) = times N (width k) := by
  obtain ⟨_,he,_,_,_,_⟩ := infiniteMarket p k N hn
  simp only [published,he,Option.map_some,Option.getD_some,st,marks,vl_succ,List.tail_cons,times]

/-- 相邻里程碑之间：已有公布保留，下一块绝对尾越过现有已封段数，不能提前出现。 -/
theorem between (p : CenterPolicy) (k n N : Nat)
    (low : 0<N → clock k N ≤ n) (high : n < clock k (N+1)) :
    published p k (base n) = times N (width k) := by
  let old := published p k (base n)
  have lower : times N (width k) <+: old := by
    cases N with
    | zero => exact List.nil_prefix
    | succ N =>
      rw [←timesAt p k _ (by omega)]
      exact published_mono p k (closedMono (prefixMono x (low (by omega))))
  have upper : old <+: times N (width k) ++ [(N+1)*width k] := by
    rw [←timeSnoc,←timesAt p k _ (by omega)]
    exact published_mono p k (closedMono (prefixMono x (Nat.le_of_lt high)))
  change old=_
  symm;apply lower.eq_of_length_le
  by_contra! longer
  let ix := (times N (width k)).length
  have ok : ix < old.length := longer
  have eq := getElem?_of_prefix upper ok
  rw [List.getElem?_append_right (show (times N (width k)).length ≤ ix from le_rfl),
    show ix-(times N (width k)).length=0 from Nat.sub_self _,List.getElem?_cons_zero] at eq
  have got := List.mem_of_getElem? eq
  have bound := published_bound p k (base n) _ got
  rw [temporalCount] at bound
  have pos := width_pos k
  have wpos : 0 < (N+1)*width k := Nat.mul_pos (by omega) pos
  simp only [clock,Nat.mul_comm (width k) (N+1)] at high
  omega

/-- 精确到每个观察时刻，而不只在整块时刻读到趋势。n 是观察点数，不是价格段数。 -/
theorem everyTick (p : CenterPolicy) (k n : Nat) :
    published p k (base n) = times ((n-2)/width k) (width k) := by
  let N := (n-2)/width k
  have pos := width_pos k
  have lo : N*width k ≤ n-2 := Nat.div_mul_le_self _ _
  have hi : n-2 < (N+1)*width k := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self N)
  apply between
  · intro hn
    change width k*N+2≤n
    rw [Nat.mul_comm]
    have np : 0<N*width k := Nat.mul_pos hn pos
    omega
  · change n < width k*(N+1)+2
    rw [Nat.mul_comm]
    omega

#print axioms published_mono
#print axioms everyTick
end R2.Feedback
