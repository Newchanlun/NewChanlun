import Voices
namespace StockVoices
open FundFills
variable {ι : Type}

def Desk.needed (t : Desk ι) (N : ι → Nat) (i : ι) : Nat :=
  match t.side i with | .buy => N i - (t.book i).shares | .sell => (t.book i).shares - N i

def Desk.oriented (t : Desk ι) (N : ι → Nat) (i : ι) : Prop :=
  match t.side i with | .buy => (t.book i).shares ≤ N i | .sell => N i ≤ (t.book i).shares

theorem target_delta_iff (t : Desk ι) (N : ι → Nat) (i q) :
    (N i : Int) = ((t.book i).shares : Int) + signed (t.side i) q ↔
    t.oriented N i ∧ t.needed N i = q := by
  cases hs : t.side i <;> simp only [Desk.oriented,Desk.needed,hs,signed] <;> omega

/-- 无存在量词的目标仓判别器：先由实际旧仓和有授权的一侧逐重算数，再验证该股数。 -/
theorem target_test (t : Desk ι) (is : List ι) (d : Side → Nat) (N : ι → Nat) :
    (∃ caps, t.within is d caps ∧ ∀ i ∈ is, (t.after i (t.hit i (caps i))).shares = N i) ↔
    (∀ i ∈ is, t.oriented N i) ∧ t.local is (t.needed N) ∧ t.within is d (t.needed N) := by
  rw [positions_iff]
  constructor
  · rintro ⟨q,loc,hd,hs⟩
    have he := fun i hi => (target_delta_iff t N i (q i)).mp (hs i hi)
    refine ⟨fun i hi => (he i hi).1,fun i hi => ?_,fun s => ?_⟩
    · rw [(he i hi).2]; exact loc i hi
    · exact (load_mono t (fun i hi => ((he i hi).2).le) s).trans (hd s)
  · rintro ⟨orient,loc,hd⟩
    exact ⟨_,loc,hd,fun i hi => (target_delta_iff ..).mpr ⟨orient i hi,rfl⟩⟩

/-- 原版针对每片成交的费用，先逐重收，再相加；不能替换成按总股数仅收一次。 -/
theorem fees_by_ticket (t : Desk ι) (is : List ι) (q : ι → Nat) :
    (is.map (fun i => (t.after i (q i)).fees)).sum =
    (is.map (fun i => (t.book i).fees)).sum +
      (is.map (fun i => charge t.venue (t.side i) (t.px (t.side i)) (q i))).sum := by
  induction is with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    have h : (t.after i (q i)).fees = (t.book i).fees + charge t.venue (t.side i) (t.px (t.side i)) (q i) := by
      cases hs : t.side i <;> simp [Desk.after,hs,post]
    rw [h]; ring
end StockVoices
