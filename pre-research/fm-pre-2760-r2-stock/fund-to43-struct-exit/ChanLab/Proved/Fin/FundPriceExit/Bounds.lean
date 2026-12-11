module

public import ChanLab.Proved.Fin.FundPriceExit.Execution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace ChanLab.Fin.FundPriceExit
open FundFills

/-- 一份实际成交回执；仓位未清时不允许拿剩余股份按价抵账。 -/
def Kept (p g : ℚ) (r : Receipt) : Prop :=
  ∃ loss, realized? r = some loss ∧ loss ≤ r.position.purchase.account.shares * (p - g)

/-- 逐条路径的充要式：N>0 且以 p 买入时，实际卖完、整仓成交加权均价 ≥ G 即可。
右侧先乘 N，以免在零成交时构造一个虚假的均价。 -/
theorem kept_iff (v : Venue) (pos : Position) (perm : Option Permit) (ts : List Quote)
    (p g : ℚ) (hn : 0 < pos.purchase.account.shares)
    (hc : pos.purchase.account.bought = pos.purchase.account.shares*p) :
    let r := execute v pos perm ts
    Kept p g r ↔ qty r.sales.rows = pos.purchase.account.shares ∧
      (pos.purchase.account.shares : ℚ)*g ≤ gross r.sales.rows := by
  let b := pos.purchase.account
  let r := execute v pos perm ts
  have he : r.position = pos := by
    cases perm <;> simp [r, execute]; split <;> rfl
  obtain ⟨hs, _, hr, _, _⟩ := execute_posted v pos perm ts
  change r.sales.book.shares + qty r.sales.rows = b.shares at hs
  change r.sales.book.received = b.received + gross r.sales.rows at hr
  change 0 < b.shares at hn
  change b.bought = b.shares*p at hc
  change Kept p g r ↔ qty r.sales.rows = b.shares ∧ (b.shares : ℚ)*g ≤ gross r.sales.rows
  unfold Kept realized?
  rw [he]
  change (∃ loss, (if b.shares > 0 ∧ r.sales.book.shares = 0 then
    some (b.bought - (r.sales.book.received - b.received)) else none) = some loss ∧
    loss ≤ ↑b.shares * (p-g)) ↔ _
  by_cases flat : r.sales.book.shares = 0
  · have hq : qty r.sales.rows = b.shares := by omega
    simp only [hn, flat, and_self, ite_true, Option.some.injEq, exists_eq_left', hq, true_and]
    rw [hr, hc]; constructor <;> intro h <;> linarith
  · have hq : qty r.sales.rows ≠ b.shares := by omega
    simp [flat,hq]

/-- 从实际末账直接查：清仓、净现金增量加回本次卖费，必须覆盖 N×G。
初始剩余现金不算卖款，既有费不重复加回。 -/
theorem kept_cash_iff (v : Venue) (pos : Position) (perm : Option Permit) (ts : List Quote)
    (p g : ℚ) (hn : 0 < pos.purchase.account.shares)
    (hc : pos.purchase.account.bought = pos.purchase.account.shares*p) :
    let b := pos.purchase.account
    let r := execute v pos perm ts
    Kept p g r ↔ r.sales.book.shares = 0 ∧
      (b.shares:ℚ)*g ≤ (r.sales.book.cash - b.cash) + (r.sales.book.fees - b.fees) := by
  refine (kept_iff v pos perm ts p g hn hc).trans ?_
  obtain ⟨hs, _, _, hf, hm⟩ := execute_posted v pos perm ts
  constructor
  · rintro ⟨q, pay⟩
    exact ⟨by omega, by rw [hm,hf]; linarith⟩
  · rintro ⟨flat, net⟩
    rw [hm,hf] at net
    exact ⟨by omega,by linarith⟩

/-- 从专属本金实际买入，直到卖清。含费亏损（本金减末现金）等于整仓毛亏加实扣买卖费。 -/
theorem net_loss_at_close (v : Venue) (name : String) (capital : ℚ) (wanted : Nat)
    (limit : ℚ) (ask : Quote) (perm : Option Permit) (ts : List Quote) (loss : ℚ) :
    let pos := enter v name capital wanted limit ask
    let r := execute v pos perm ts
    realized? r = some loss → capital - r.sales.book.cash = loss + r.sales.book.fees := by
  intro pos r done_
  have positionEq : r.position = pos := by
    cases perm <;> simp [r, execute]; split <;> rfl
  obtain ⟨_, _, proceeds, fee, cash⟩ := execute_posted v pos perm ts
  obtain ⟨_, bought, _, buyCash⟩ := buy_fields v name capital wanted limit ask
  have buyFee : pos.purchase.account.fees = charge v .buy ask.px pos.purchase.qty := by
    change 0 + _ = _; exact zero_add _
  unfold realized? at done_
  rw [positionEq] at done_
  split at done_
  · injection done_ with eq
    change pos.purchase.account.cash = capital - pos.purchase.qty * ask.px - charge v .buy ask.px pos.purchase.qty at buyCash
    change pos.purchase.account.bought = pos.purchase.qty * ask.px at bought
    change r.sales.book.received = _ at proceeds
    change r.sales.book.cash = _ at cash
    change r.sales.book.fees = _ at fee
    rw [cash, fee, buyCash, buyFee]
    rw [proceeds, bought] at eq
    linarith
  · contradiction

theorem each_fill_suffices (v : Venue) (pos : Position) (perm : Option Permit)
    (ts : List Quote) (p g : ℚ) (hn : 0 < pos.purchase.account.shares)
    (hc : pos.purchase.account.bought = pos.purchase.account.shares*p)
    (full : qty (execute v pos perm ts).sales.rows = pos.purchase.account.shares)
    (floor : ∀ m ∈ (execute v pos perm ts).sales.rows, 0 < m.qty → g ≤ m.quote.px) :
    Kept p g (execute v pos perm ts) := by
  have floor_cash (g : ℚ) (ms : List Match)
      (h : ∀ m ∈ ms, 0 < m.qty → g ≤ m.quote.px) : (qty ms : ℚ)*g ≤ gross ms := by
    induction ms with
    | nil => simp [qty,gross]
    | cons m ms ih =>
      have tail := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      have head : (m.qty : ℚ)*g ≤ m.qty*m.quote.px := by
        by_cases hz : m.qty = 0
        · simp [hz]
        · exact mul_le_mul_of_nonneg_left (h m (by simp) (by omega)) (Nat.cast_nonneg _)
      simp only [qty, gross, Nat.cast_add, add_mul]
      exact add_le_add head tail
  exact (kept_iff v pos perm ts p g hn hc).mpr ⟨full, full ▸ floor_cash g _ floor⟩

theorem enter_valid (v n P k l t) (hp : 0 ≤ P) : Valid (enter v n P k l t).purchase.account :=
  post_valid (o := ⟨.buy,k,l⟩) (fresh_valid hp) (fill_legal ..)

/-- 设 A 为卖账已收的增量、r 为余股。若本片确实卖清，守界当且仅当 x ≥ (NG−A)/r。
下界未必可成交；卖清另须通过右侧的配额、正价、限价、整手与卖费条件。 -/
theorem last_price_iff (v : Venue) (b₀ b : Book) (l g : ℚ) (t : Quote) (hn : 0 < b.shares) :
    let m := sale v b l t
    (m.account.shares = 0 ∧ (b₀.shares : ℚ)*g ≤ m.account.received - b₀.received) ↔
      (b.shares ≤ t.depth ∧ 0 < t.px ∧ l ≤ t.px ∧ v.sellLot ∣ b.shares ∧
        charge v .sell t.px b.shares ≤ b.cash + b.shares*t.px) ∧
      ((b₀.shares : ℚ)*g - (b.received - b₀.received)) / b.shares ≤ t.px := by
  have close_iff (v : Venue) (b : Book) (l : ℚ) (t : Quote) (hn : 0 < b.shares) :
      (sale v b l t).account.shares = 0 ↔
        b.shares ≤ t.depth ∧ 0 < t.px ∧ l ≤ t.px ∧ v.sellLot ∣ b.shares ∧
        charge v .sell t.px b.shares ≤ b.cash + b.shares*t.px := by
    let o : Order := ⟨.sell,b.shares,l⟩
    let q := fill v b o t.px t.depth
    have hq : q ≤ b.shares := le_trans (fill_le ..) (min_le_left o.left _)
    have hflat : (sale v b l t).account.shares = 0 ↔ q = b.shares := by
      change b.shares - q = 0 ↔ _; omega
    rw [hflat]
    change fill v b o t.px t.depth = o.left ↔ _
    rw [full_iff]
    simp only [o, legal, crosses, lot, cashMove, Nat.ne_of_gt hn, false_or, forall_const,
      le_refl, true_and]
    constructor <;> rintro ⟨d,hp,hl,lot,hf⟩ <;> exact ⟨d,hp,hl,lot,by linarith⟩
  let m := sale v b l t
  have hp : (0 : ℚ) < b.shares := Nat.cast_pos.mpr hn
  have hq : m.qty ≤ b.shares := le_trans (fill_le ..) (min_le_left b.shares _)
  have eq (h : m.account.shares = 0) : m.qty = b.shares := by
    change b.shares - m.qty = 0 at h; omega
  have cash : m.account.received = b.received + (m.qty : ℚ)*t.px := rfl
  change (m.account.shares = 0 ∧ _) ↔ _
  rw [div_le_iff₀ hp]
  constructor
  · rintro ⟨hf, h⟩
    refine ⟨(close_iff _ _ _ _ hn).mp hf, ?_⟩
    change (b₀.shares : ℚ)*g ≤ m.account.received - b₀.received at h
    rw [cash, eq hf] at h; linarith
  · rintro ⟨conditions, h⟩
    have hf : m.account.shares = 0 := (close_iff _ _ _ _ hn).mpr conditions
    refine ⟨hf, ?_⟩
    change (b₀.shares : ℚ)*g ≤ m.account.received - b₀.received
    rw [cash, eq hf]; linarith

/-- 已触发前缀的真实末账作输入；追加一拍，直接判完整路径返回的同一具名卖账。 -/
theorem next_quote_on_path (v : Venue) (pos : Position) (a : Permit)
    (prior : List Quote) (hit : Quote) (taken : List Quote) (next : Quote)
    (owner : a.owner = pos.name)
    (earlier : ∀ x ∈ prior, ¬ (0 < x.px ∧ x.px ≤ a.trigger))
    (firstHit : 0 < hit.px ∧ hit.px ≤ a.trigger) :
    let b₀ := pos.purchase.account
    let b := (execute v pos (some a) (prior ++ hit :: taken)).sales.book
    let final := (execute v pos (some a) (prior ++ hit :: (taken ++ [next]))).sales.book
    0 < b.shares →
    ((final.shares = 0 ∧ (b₀.shares:ℚ)*a.trigger ≤ final.received - b₀.received) ↔
      (b.shares ≤ next.depth ∧ 0 < next.px ∧ a.sellLimit ≤ next.px ∧ v.sellLot ∣ b.shares ∧
        charge v .sell next.px b.shares ≤ b.cash + b.shares*next.px) ∧
      ((b₀.shares:ℚ)*a.trigger - (b.received - b₀.received)) / b.shares ≤ next.px) := by
  have sweep_snoc (v : Venue) (l : ℚ) (b : Book) (ts : List Quote) (t : Quote) :
      (sweep v l b (ts ++ [t])).book = (sale v (sweep v l b ts).book l t).account := by
    induction ts generalizing b with
    | nil => rfl
    | cons x xs ih => exact ih (sale v b l x).account
  dsimp only
  simp only [execute,owner,ne_eq,not_true_eq_false,ite_false,suffix_at_first _ _ _ _ earlier firstHit]
  rw [← List.cons_append, sweep_snoc]
  exact last_price_iff v pos.purchase.account _ a.sellLimit a.trigger next

/-- 一股一手、零费用模型；分散在多拍的量按本重获配计算。 -/
def unitVenue : Venue := ⟨1,1,by decide,by decide,fun _ _ => 0,by simp⟩
def capacity (l : ℚ) (t : Quote) := if 0 < t.px ∧ l ≤ t.px then t.depth else 0
def depthSum (l : ℚ) : List Quote → Nat
  | [] => 0
  | t :: ts => capacity l t + depthSum l ts

theorem residual_by_depth (b : Book) (l : ℚ) (ts : List Quote) (hb : Valid b) :
    (sweep unitVenue l b ts).book.shares = b.shares - depthSum l ts := by
  have unit_qty (b : Book) (l : ℚ) (t : Quote) (hb : 0 ≤ b.cash) :
      (sale unitVenue b l t).qty = min b.shares (capacity l t) := by
    let o : Order := ⟨.sell,b.shares,l⟩
    change fill unitVenue b o t.px t.depth = _
    by_cases h : 0 < t.px ∧ l ≤ t.px
    · rw [capacity,ite_eq_left h]
      let q := min b.shares t.depth
      have ok : legal unitVenue b o t.px q := by
        right
        refine ⟨h.1,h.2,one_dvd _,fun _ => min_le_left ..,?_⟩
        have prod : (0:ℚ) ≤ (q:ℚ)*t.px := mul_nonneg (Nat.cast_nonneg _) h.1.le
        simpa [o,cashMove,charge,unitVenue] using add_nonneg hb prod
      exact Nat.findGreatest_eq ok
    · rw [capacity,ite_eq_right h,min_zero]
      rcases fill_legal unitVenue b o t.px t.depth with hz | ⟨hp,hcross,_⟩
      · exact hz
      · exact False.elim (h ⟨hp,hcross⟩)
  induction ts generalizing b with
  | nil => simp [sweep,depthSum]
  | cons t ts ih =>
    let m := sale unitVenue b l t
    change (sweep unitVenue l m.account ts).book.shares = b.shares - (capacity l t + depthSum l ts)
    rw [ih m.account (post_valid (o := ⟨.sell,b.shares,l⟩) hb (fill_legal ..))]
    change b.shares - m.qty - depthSum l ts = _
    rw [show m.qty = min b.shares (capacity l t) from unit_qty _ _ _ hb.1]; omega

/-- 止损限价取 G 时，保护价格不保护成交。对任意单条后市，足量的确切阈值；
对任意许可后市集合逐条应用，同一事前授权，无需为未来重选委托。 -/
theorem locked_depth_iff (pos : Position) (a : Permit) (ts : List Quote) (p : ℚ)
    (ha : a.owner = pos.name) (hl : a.sellLimit = a.trigger)
    (hb : Valid pos.purchase.account) (hn : 0 < pos.purchase.account.shares)
    (hc : pos.purchase.account.bought = pos.purchase.account.shares*p) :
    Kept p a.trigger (execute unitVenue pos (some a) ts) ↔
      pos.purchase.account.shares ≤ depthSum a.trigger (suffix a.trigger ts) := by
  have limit_floor (v : Venue) (b : Book) (l : ℚ) (ts : List Quote) :
      ∀ m ∈ (sweep v l b ts).rows, 0 < m.qty → l ≤ m.quote.px := by
    induction ts generalizing b with
    | nil => simp [sweep]
    | cons t ts ih =>
      intro m hm hq
      rcases List.mem_cons.mp hm with rfl | hm
      · rcases fill_legal v b (⟨.sell,b.shares,l⟩ : Order) t.px t.depth with h | ⟨_,hx,_⟩
        · change 0 < fill v b ⟨.sell,b.shares,l⟩ t.px t.depth at hq
          omega
        · exact hx
      · exact ih _ _ hm hq
  let r := execute unitVenue pos (some a) ts
  have hs := (execute_posted unitVenue pos (some a) ts).shares
  have hd : r.sales.book.shares = pos.purchase.account.shares - depthSum a.trigger (suffix a.trigger ts) := by
    simpa only [r, execute, ha, ne_eq, not_true_eq_false, ite_false, hl] using
      residual_by_depth pos.purchase.account a.trigger (suffix a.trigger ts) hb
  change r.sales.book.shares + qty r.sales.rows = pos.purchase.account.shares at hs
  constructor
  · intro kept
    have full : qty r.sales.rows = pos.purchase.account.shares :=
      ((kept_iff unitVenue pos (some a) ts p a.trigger hn hc).mp kept).1
    omega
  · intro enough
    apply each_fill_suffices unitVenue pos (some a) ts p a.trigger hn hc
    · change qty r.sales.rows = pos.purchase.account.shares
      omega
    · simpa only [execute, ha, ne_eq, not_true_eq_false, ite_false, hl] using
        limit_floor unitVenue pos.purchase.account a.trigger (suffix a.trigger ts)

/-- 同一张预先给定的风险授权，对一个非空可行后市集合逐路径保证；
非空性是使用时的域条件，等价式本身对空集也有效。 -/
theorem guaranteed_locked_iff (pos : Position) (a : Permit) (p : ℚ) (E : List Quote → Prop)
    (ha : a.owner = pos.name) (hl : a.sellLimit = a.trigger)
    (hb : Valid pos.purchase.account) (hn : 0 < pos.purchase.account.shares)
    (hc : pos.purchase.account.bought = pos.purchase.account.shares*p) :
    (∀ ts, E ts → Kept p a.trigger (execute unitVenue pos (some a) ts)) ↔
    ∀ ts, E ts → pos.purchase.account.shares ≤ depthSum a.trigger (suffix a.trigger ts) := by
  constructor <;> intro h ts hts
  · exact (locked_depth_iff pos a ts p ha hl hb hn hc).mp (h ts hts)
  · exact (locked_depth_iff pos a ts p ha hl hb hn hc).mpr (h ts hts)

/-- 所有可成交报价不超过 H 时，分多少片、怎样分配深度都绕不开这个下界；
没有平仓就没有整仓已实现亏损。 -/
theorem capped_exit (v : Venue) (pos : Position) (a : Permit) (ts : List Quote) (p hi : ℚ)
    (ha : a.owner = pos.name) (hc : pos.purchase.account.bought = pos.purchase.account.shares*p)
    (hhi : ∀ t ∈ suffix a.trigger ts, t.px ≤ hi) {loss : ℚ}
    (done_ : realized? (execute v pos (some a) ts) = some loss) :
    (pos.purchase.account.shares:ℚ)*(p-hi) ≤ loss := by
  have cap_cash (v b l ts) (hi : ℚ) (h : ∀ t ∈ ts, t.px ≤ hi) :
      gross (sweep v l b ts).rows ≤ (qty (sweep v l b ts).rows : ℚ)*hi := by
    induction ts generalizing b with
    | nil => simp [sweep,qty,gross]
    | cons t ts ih =>
      have tail := ih (sale v b l t).account (fun x hx => h x (List.mem_cons_of_mem _ hx))
      let m := sale v b l t
      let r := sweep v l m.account ts
      have head : (m.qty:ℚ)*t.px ≤ m.qty*hi := mul_le_mul_of_nonneg_left (h t (by simp)) (Nat.cast_nonneg _)
      change (m.qty:ℚ)*t.px + gross r.rows ≤ ((m.qty + qty r.rows : Nat):ℚ)*hi
      rw [Nat.cast_add,add_mul]; exact add_le_add head tail
  let b := pos.purchase.account
  let r := sweep v a.sellLimit b (suffix a.trigger ts)
  have hs := (sweep_posted v a.sellLimit b (suffix a.trigger ts)).shares
  have hr := (sweep_posted v a.sellLimit b (suffix a.trigger ts)).proceeds
  have high := cap_cash v b a.sellLimit (suffix a.trigger ts) hi hhi
  change gross r.rows ≤ (qty r.rows : ℚ)*hi at high
  change r.book.shares + qty r.rows = b.shares at hs
  change r.book.received = b.received + gross r.rows at hr
  change b.bought = b.shares*p at hc
  simp only [realized?,execute,ha,ne_eq,not_true_eq_false,ite_false] at done_
  change (if b.shares > 0 ∧ r.book.shares = 0 then some (b.bought - (r.book.received - b.received))
    else none) = some loss at done_
  split at done_
  · rename_i h
    have hq : qty r.rows = b.shares := by omega
    rw [Option.some.injEq,hr,hc] at done_
    rw [hq] at high
    change (b.shares:ℚ)*(p-hi) ≤ loss
    linarith
  · contradiction

end ChanLab.Fin.FundPriceExit
