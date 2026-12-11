import FundFills
/-! 同一时钟、一股名、两侧市场深度。每个具名声部使用自己的原版已结算账户、未成交委托及实际撮合器。 -/
namespace StockVoices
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
end StockVoices
