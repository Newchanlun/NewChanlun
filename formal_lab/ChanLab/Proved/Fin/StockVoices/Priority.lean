module

public import ChanLab.Proved.Fin.StockVoices.Allocation

/-! # 无节流排队：按本单的实际成交扣同侧余量
priority 的数量列表与输入名单同序。每重参拍一次时传入无重复名单；全成判据与顺序无关，
指定的部分成交则必须逐位匹配，不能把自由配额的合法性当成队列的执行结果。 -/

@[expose] public section

namespace ChanLab.Fin.StockVoices

open FundFills

variable {ι : Type}
def debit (d : Side → Nat) (side : Side) (q : Nat) (s : Side) :=
  if side = s then d s - q else d s
def Desk.priority (t : Desk ι) : List ι → (Side → Nat) → List Nat
  | [],_ => []
  | i::is,d =>
    let q := t.hit i (d (t.side i))
    q :: t.priority is (debit d (t.side i) q)

theorem within_cons (t : Desk ι) (i is d q) :
    t.within (i::is) d q ↔ q i ≤ d (t.side i) ∧ t.within is (debit d (t.side i) (q i)) q := by
  constructor
  · intro h
    have z := h (t.side i)
    simp [Desk.load] at z
    refine ⟨by omega,fun s => ?_⟩
    have hz := h s
    by_cases hs : t.side i = s <;> simp [Desk.load,debit,hs] at hz ⊢ <;> omega
  · rintro ⟨hq,hr⟩ s
    have h := hr s
    by_cases hs : t.side i = s
    · subst s; simp [debit,Desk.load] at h ⊢; omega
    · simpa [debit,Desk.load,hs] using h

/-- 固定次序、无配额的撮合器：全员足额成交的可行域不依赖优先序。 -/
theorem priority_full_iff (t : Desk ι) (is : List ι) (d : Side → Nat) :
    t.priority is d = is.map (fun i => (t.order i).left) ↔
    (∀ i ∈ is, t.ok i (t.order i).left) ∧ t.within is d (fun i => (t.order i).left) := by
  induction is generalizing d with
  | nil => simp [Desk.priority,Desk.within,Desk.load]
  | cons i is ih =>
    simp only [Desk.priority,List.map_cons,List.cons.injEq,within_cons,List.mem_cons,forall_eq_or_imp]
    constructor
    · rintro ⟨hi,ht⟩
      have hh := (full_iff ..).mp hi
      rw [hi] at ht
      obtain ⟨ho,hc⟩ := (ih _).mp ht
      exact ⟨⟨hh.2,ho⟩,hh.1,hc⟩
    · rintro ⟨⟨ho,hos⟩,hd,hds⟩
      have hi : t.hit i (d (t.side i)) = (t.order i).left := (full_iff ..).mpr ⟨hd,ho⟩
      exact ⟨hi,by rw [hi]; exact (ih _).mpr ⟨hos,hds⟩⟩

def Desk.priorityFits (t : Desk ι) : List ι → (Side → Nat) → (ι → Nat) → Prop
  | [],_,_ => True
  | i::is,d,q =>
    t.hit i (d (t.side i)) = q i ∧ t.priorityFits is (debit d (t.side i) (q i)) q

/-- 对指定的部分成交向量，不能只验和；每一步都必须恰好是当时剩余深度下的最大合法量。 -/
theorem priority_iff (t : Desk ι) (is : List ι) (d q) :
    t.priority is d = is.map q ↔ t.priorityFits is d q := by
  induction is generalizing d with
  | nil => simp [Desk.priority,Desk.priorityFits]
  | cons i is ih =>
    simp only [Desk.priority,Desk.priorityFits,List.map_cons,List.cons.injEq]
    constructor <;> rintro ⟨hi,ht⟩
    · exact ⟨hi,by rw [← hi]; exact (ih _).mp ht⟩
    · exact ⟨hi,by rw [hi]; exact (ih _).mpr ht⟩

/-- 这不假定费用单调：任何联合解的排头数量都不超过实际优先撮合量。 -/
theorem first_is_max (t : Desk ι) (i is d q) (h : t.realizes (i::is) d q) :
    q i ≤ t.hit i (d (t.side i)) := by
  obtain ⟨hl,hd⟩ := (joint_iff ..).mp h
  obtain ⟨hlft,ho⟩ := hl i (by simp)
  have hdep := ((within_cons ..).mp hd).1
  exact Nat.le_findGreatest (le_min hlft hdep) ho

end ChanLab.Fin.StockVoices
