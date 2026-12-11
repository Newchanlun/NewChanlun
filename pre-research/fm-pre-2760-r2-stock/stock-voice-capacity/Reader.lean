import Targets
namespace StockVoices
open FundFills
variable {ι : Type}
instance (t : Desk ι) (N : ι → Nat) (i : ι) : Decidable (t.oriented N i) := by
  unfold Desk.oriented; split <;> infer_instance
instance (t : Desk ι) (i : ι) (q : Nat) : Decidable (t.ok i q) := by
  unfold Desk.ok; infer_instance

def Desk.accepts (t : Desk ι) (is : List ι) (d : Side → Nat) (N : ι → Nat) : Bool :=
  let q := t.needed N
  is.all (fun i => decide (t.oriented N i ∧ q i ≤ (t.order i).left ∧ t.ok i (q i))) &&
    decide (t.load is q .buy ≤ d .buy) && decide (t.load is q .sell ≤ d .sell)

theorem accept_iff (t : Desk ι) (is : List ι) (d : Side → Nat) (N : ι → Nat) :
    t.accepts is d N = true ↔
    ∃ caps, t.within is d caps ∧ ∀ i ∈ is, (t.after i (t.hit i (caps i))).shares = N i := by
  rw [target_test]
  simp only [Desk.accepts,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hl,hb⟩,hs⟩
    exact ⟨fun i hi => (hl i hi).1,fun i hi => (hl i hi).2,fun s => by cases s <;> assumption⟩
  · rintro ⟨ho,hl,hd⟩
    exact ⟨⟨fun i hi => ⟨ho i hi,hl i hi⟩,hd .buy⟩,hd .sell⟩

/-- 阻断时不冒充部分成功，成功时按原名原序返回原版实际成交数量和 post 全账户。 -/
def Desk.allocate? (t : Desk ι) (is : List ι) (d : Side → Nat) (N : ι → Nat) :
    Option (List (ι × Nat × Book)) :=
  if t.accepts is d N then some (is.map fun i =>
    let f := t.hit i (t.needed N i)
    (i,f,t.after i f)) else none

theorem allocated_reads (t : Desk ι) (is : List ι) (d : Side → Nat) (N : ι → Nat)
    {rows} (h : t.allocate? is d N = some rows) :
    rows.map Prod.fst = is ∧ rows.map (fun r => r.2.2.shares) = is.map N ∧
    t.within is d (t.needed N) := by
  unfold Desk.allocate? at h
  split at h
  next hp =>
    have he := (target_test ..).mp ((accept_iff ..).mp hp)
    have qeq (i) (hi : i ∈ is) : t.hit i (t.needed N i) = t.needed N i := by
      obtain ⟨hl,ho⟩ := he.2.1 i hi
      change legal _ _ _ _ _ at ho
      simpa [Desk.hit,fill,min_eq_right hl] using Nat.findGreatest_eq ho
    have pos (i) (hi : i ∈ is) : (t.after i (t.hit i (t.needed N i))).shares = N i := by
      have hn := (target_delta_iff t N i (t.needed N i)).mpr ⟨he.1 i hi,rfl⟩
      have ho := after_shares t i (t.needed N i) (he.2.1 i hi).2
      rw [qeq i hi]; omega
    cases h
    refine ⟨by rw [List.map_map]; change is.map id = is; simp,?_,he.2.2⟩
    rw [List.map_map]; exact List.map_congr_left pos
  next => simp at h
/-- 消费者入口拒绝重复股仓归属；不能多报一份声部名单来复制现金、股票或深度。 -/
def Desk.named? [DecidableEq ι] (t : Desk ι) (is : List ι) (d : Side → Nat) (N : ι → Nat) :=
  if is.Nodup then t.allocate? is d N else none

theorem named_iff [DecidableEq ι] (t : Desk ι) (is : List ι) (d : Side → Nat) (N : ι → Nat) :
    (t.named? is d N).isSome = true ↔ is.Nodup ∧ ∃ caps, t.within is d caps ∧
      ∀ i ∈ is, (t.after i (t.hit i (caps i))).shares = N i := by
  rw [←accept_iff]; by_cases hn : is.Nodup
  · cases h : t.accepts is d N <;> simp [Desk.named?,Desk.allocate?,h,hn]
  · simp [Desk.named?,hn]
end StockVoices
