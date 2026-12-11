module

public import ChanLab.Proved.Fin.FundFills
import Mathlib.Tactic.Ring

/-! # 自由配额：从具名目标仓读回实账
每重有一张已授权委托和自己的旧账。买、卖容量分别是本拍市场可供我方买入、
卖出的股数。named? 先验名单不重名，再验逐重合法性与逐侧容量；成功按原名原序
返回（声部、实成股数、过账后的原账），失败表示这组目标不能同时达到。 -/

@[expose] public section

namespace ChanLab.Fin.StockVoices

open FundFills

structure Desk (ι : Type) where
  venue : Venue
  book : ι → Book
  order : ι → Order
  px : Side → ℚ

variable {ι : Type}
def Desk.side (t : Desk ι) (i : ι) := (t.order i).side
def Desk.hit (t : Desk ι) (i : ι) (d : Nat) :=
  fill t.venue (t.book i) (t.order i) (t.px (t.side i)) d
def Desk.ok (t : Desk ι) (i : ι) (q : Nat) :=
  legal t.venue (t.book i) (t.order i) (t.px (t.side i)) q
def Desk.after (t : Desk ι) (i : ι) (q : Nat) :=
  post t.venue (t.book i) (t.side i) (t.px (t.side i)) q

/-- 与原 settle 的账户投影相等；本研究接在本拍发出指令之后，不读取未来报价。 -/
theorem settle_book (t : Desk ι) (i) (a : State) (hb : a.book = t.book i)
    (ho : a.live = some (t.order i)) (d) :
    (settle t.venue a (t.px (t.side i)) d).book = t.after i (t.hit i d) := by
  simp [settle,ho,hb,Desk.after,Desk.hit,Desk.side]

def Desk.load (t : Desk ι) : List ι → (ι → Nat) → Side → Nat
  | [],_,_ => 0
  | i :: is,a,s => (if t.side i = s then a i else 0) + t.load is a s

def Desk.within (t : Desk ι) (is : List ι) (d : Side → Nat) (a : ι → Nat) :=
  ∀ s, t.load is a s ≤ d s
def Desk.local (t : Desk ι) (is : List ι) (q : ι → Nat) :=
  ∀ i ∈ is, q i ≤ (t.order i).left ∧ t.ok i (q i)
def Desk.realizes (t : Desk ι) (is : List ι) (d : Side → Nat) (q : ι → Nat) :=
  ∃ a, t.within is d a ∧ ∀ i ∈ is, t.hit i (a i) = q i

theorem load_mono (t : Desk ι) {is : List ι} {a b : ι → Nat}
    (h : ∀ i ∈ is, a i ≤ b i) (s) : t.load is a s ≤ t.load is b s := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [Desk.load]
    apply Nat.add_le_add
    · split <;> simp_all
    · exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- 指定目标可在实成向量中实现，当且仅当每重单片合法且买、卖各自的量不重复分配。 -/
theorem joint_iff (t : Desk ι) (is : List ι) (d : Side → Nat) (q : ι → Nat) :
    t.realizes is d q ↔ t.local is q ∧ t.within is d q := by
  constructor
  · rintro ⟨a,ha,he⟩
    constructor
    · intro i hi
      rw [← he i hi]
      exact ⟨le_trans (fill_le ..) (min_le_left ..),fill_legal ..⟩
    · intro s
      apply le_trans (load_mono t (b := a) _ s) (ha s)
      intro i hi
      rw [← he i hi]
      exact le_trans (fill_le ..) (min_le_right ..)
  · rintro ⟨hl,hd⟩
    refine ⟨q,hd,fun i hi => ?_⟩
    obtain ⟨h1,h2⟩ := hl i hi
    change legal t.venue (t.book i) (t.order i) (t.px (t.side i)) (q i) at h2
    simpa [Desk.hit,fill,min_eq_right h1] using Nat.findGreatest_eq h2

def signed : Side → Nat → Int | .buy,q => q | .sell,q => -(q:Int)
theorem after_shares (t : Desk ι) (i q) (h : t.ok i q) :
    ((t.after i q).shares : Int) = ((t.book i).shares : Int) + signed (t.side i) q := by
  rcases h with rfl | ⟨_,_,_,hs,_⟩
  · simp [Desk.after]; cases t.side i <;> simp [signed]
  · cases hz : t.side i with
    | buy => simp [Desk.after,hz,post,signed]
    | sell =>
      have hh : q ≤ (t.book i).shares := hs hz
      simp [Desk.after,hz,post,signed,Int.ofNat_sub hh]; omega

theorem each_valid (t : Desk ι) (is) (d) (q) (h : t.realizes is d q)
    (i) (hi : i ∈ is) (hv : Valid (t.book i)) : Valid (t.after i (q i)) :=
  post_valid hv (((joint_iff ..).mp h).1 i hi).2

/-- 直接以逐重目标股仓而非人手填的成交报告提问。对卖侧不可把 Nat 截断当作卖空。 -/
theorem positions_iff (t : Desk ι) (is : List ι) (d : Side → Nat) (N : ι → Nat) :
    (∃ a, t.within is d a ∧ ∀ i ∈ is, (t.after i (t.hit i (a i))).shares = N i) ↔
    ∃ q, t.local is q ∧ t.within is d q ∧
      ∀ i ∈ is, (N i : Int) = ((t.book i).shares : Int) + signed (t.side i) (q i) := by
  constructor
  · rintro ⟨a,hd,hN⟩
    let q := fun i => t.hit i (a i)
    obtain ⟨h1,h2⟩ := (joint_iff t is d q).mp ⟨a,hd,fun _ _ => rfl⟩
    exact ⟨q,h1,h2,fun i hi => by rw [← hN i hi]; exact after_shares t i _ (fill_legal ..)⟩
  · rintro ⟨q,h1,h2,hN⟩
    obtain ⟨a,ha,he⟩ := (joint_iff t is d q).mpr ⟨h1,h2⟩
    refine ⟨a,ha,fun i hi => ?_⟩
    have h := after_shares t i (q i) (h1 i hi).2
    have hn := hN i hi
    rw [he i hi]; omega

theorem total_shares (t : Desk ι) (is : List ι) (q : ι → Nat) (hl : t.local is q) :
    (is.map (fun i => ((t.after i (q i)).shares : Int))).sum =
    (is.map (fun i => ((t.book i).shares : Int))).sum + (t.load is q .buy : Int) -
    (t.load is q .sell : Int) := by
  induction is with
  | nil => simp [Desk.load]
  | cons i is ih =>
    have h := after_shares t i (q i) (hl i (by simp)).2
    have hr := ih (fun j hj => hl j (by simp [hj]))
    cases hs : t.side i <;> simp [List.map_cons,Desk.load,hs,signed] at h ⊢ <;> omega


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
def Desk.named? [DecidableEq ι] (t : Desk ι) (is : List ι) (d : Side → Nat) (N : ι → Nat) :
    Option (List (ι × Nat × Book)) :=
  if is.Nodup ∧ t.accepts is d N = true then some (is.map fun i =>
    let f := t.hit i (t.needed N i)
    (i,f,t.after i f)) else none

theorem named_reads [DecidableEq ι] (t : Desk ι) (is : List ι) (d : Side → Nat) (N : ι → Nat)
    {rows} (h : t.named? is d N = some rows) :
    rows.map Prod.fst = is ∧ rows.map (fun r => r.2.2.shares) = is.map N ∧
    t.within is d (t.needed N) := by
  unfold Desk.named? at h
  split at h
  next hp =>
    have he := (target_test ..).mp ((accept_iff ..).mp hp.2)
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
theorem named_iff [DecidableEq ι] (t : Desk ι) (is : List ι) (d : Side → Nat) (N : ι → Nat) :
    (t.named? is d N).isSome = true ↔ is.Nodup ∧ ∃ caps, t.within is d caps ∧
      ∀ i ∈ is, (t.after i (t.hit i (caps i))).shares = N i := by
  rw [← accept_iff]
  by_cases hn : is.Nodup <;> cases ha : t.accepts is d N <;> simp [Desk.named?, hn, ha]

end ChanLab.Fin.StockVoices
