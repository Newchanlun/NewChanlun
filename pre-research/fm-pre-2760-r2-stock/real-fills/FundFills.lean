import Mathlib.Data.Nat.Find
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # 单一股票、单一重的两腿实际成交。见本目录《结果.md》。
报价先展示，策略发指令后才揭示本单当次可分配的市场数量。 -/
namespace FundFills

inductive Side | buy | sell deriving DecidableEq, Repr

def Side.flip : Side → Side | .buy => .sell | .sell => .buy

/-- 已结算现金与可交付股份；累积买卖金额、费用、成交股数均可独立核对。 -/
structure Book where
  (principal cash withdrawn bought received fees : ℚ)
  (shares qtyBought qtySold : Nat)
  deriving DecidableEq, Repr

def fresh (p : ℚ) : Book := ⟨p,p,0,0,0,0,0,0,0⟩
def cf (b : Book) : ℚ := b.bought - b.received + b.fees

/-- 金额为有理数；每个实成单片单独计费（可含最低佣金）。 -/
structure Venue where
  (buyLot sellLot : Nat)
  buyLot_pos : 0 < buyLot
  sellLot_pos : 0 < sellLot
  fee : Side → ℚ → ℚ
  fee_nonneg : ∀ s x, 0 ≤ x → 0 ≤ fee s x

def lot (v : Venue) : Side → Nat | .buy => v.buyLot | .sell => v.sellLot

def charge (v : Venue) (s : Side) (p : ℚ) (q : Nat) : ℚ :=
  if q = 0 then 0 else v.fee s (q*p)

def cashMove (v : Venue) (s : Side) (p : ℚ) (q : Nat) : ℚ :=
  (match s with | .buy => -(q*p) | .sell => q*p) - charge v s p q

structure Order where
  side : Side
  left : Nat
  limit : ℚ
  deriving DecidableEq, Repr

def crosses (o : Order) (p : ℚ) : Prop :=
  match o.side with | .buy => p ≤ o.limit | .sell => o.limit ≤ p

instance (o : Order) (p : ℚ) : Decidable (crosses o p) := by unfold crosses; split <;> infer_instance

/-- 当次匹配在委托余额与已分配量之内，取本账可实成的最大合法数量；
无正解时零成交，包含费用大于卖款且本账无法贴费的情形。 -/
def legal (v : Venue) (b : Book) (o : Order) (p : ℚ) (q : Nat) : Prop :=
  q = 0 ∨ (0 < p ∧ crosses o p ∧ lot v o.side ∣ q ∧
    (o.side = .sell → q ≤ b.shares) ∧ 0 ≤ b.cash + cashMove v o.side p q)

instance (v : Venue) (b : Book) (o : Order) (p : ℚ) (q : Nat) : Decidable (legal v b o p q) := by
  unfold legal; infer_instance

def fill (v : Venue) (b : Book) (o : Order) (p : ℚ) (depth : Nat) : Nat :=
  Nat.findGreatest (legal v b o p) (min o.left depth)

theorem fill_legal (v b o p depth) : legal v b o p (fill v b o p depth) :=
  Nat.findGreatest_spec (Nat.zero_le _) (Or.inl rfl : legal v b o p 0)

theorem fill_le (v b o p depth) : fill v b o p depth ≤ min o.left depth :=
  Nat.findGreatest_le _

theorem full_iff (v b o p depth) :
    fill v b o p depth = o.left ↔ o.left ≤ depth ∧ legal v b o p o.left := by
  constructor
  · intro h
    have hq := fill_le v b o p depth
    have hl := fill_legal v b o p depth
    rw [h] at hq hl
    exact ⟨le_trans hq (min_le_right ..), hl⟩
  · rintro ⟨hd,hl⟩
    simpa [fill,min_eq_left hd] using (Nat.findGreatest_eq hl)

def post (v : Venue) (b : Book) (s : Side) (p : ℚ) (q : Nat) : Book :=
  let c := b.cash + cashMove v s p q
  let f := b.fees + charge v s p q
  match s with
  | .buy => {b with cash := c, fees := f, bought := b.bought + q*p,
                     shares := b.shares+q, qtyBought := b.qtyBought+q}
  | .sell => {b with cash := c, fees := f, received := b.received + q*p,
                      shares := b.shares-q, qtySold := b.qtySold+q}

@[simp] theorem post_zero (v b s p) : post v b s p 0 = b := by
  cases s <;> simp [post,cashMove,charge]

theorem post_cash (v b s p q) : (post v b s p q).cash = b.cash + cashMove v s p q := by
  cases s <;> rfl

theorem post_cf (v b s p q) : cf (post v b s p q) = cf b - cashMove v s p q := by
  cases s <;> simp [cf,post,cashMove] <;> ring

def Valid (b : Book) : Prop :=
  0 ≤ b.cash ∧ b.cash + cf b + b.withdrawn = b.principal ∧ b.shares + b.qtySold = b.qtyBought

theorem fresh_valid {p : ℚ} (hp : 0 ≤ p) : Valid (fresh p) := by
  simpa [Valid,fresh,cf]

theorem post_valid {v b o p q} (hb : Valid b) (hq : legal v b o p q) :
    Valid (post v b o.side p q) := by
  rcases hq with rfl | ⟨_,_,_,hs,hc⟩
  · simpa using hb
  rcases hb with ⟨_,he,hn⟩
  refine ⟨(post_cash ..).symm ▸ hc, ?_, ?_⟩
  · rw [post_cf,post_cash]
    cases h : o.side <;> simp [post] <;> linarith
  · cases h : o.side <;> simp only [post]
    · omega
    · have := hs h; omega

inductive Command | wait | cancel | start (q : Nat) (limit : ℚ) | reverse (limit : ℚ)
  deriving DecidableEq, Repr

/-- 每次 start 只建一张开仓单；reverse 只对实际欠腿股数下单。撤单不销账。 -/
structure State where
  book : Book
  first : Side
  begun : Bool := false
  opened : Nat := 0
  returned : Nat := 0
  live : Option Order := none
  deriving DecidableEq, Repr

def beginRound (b : Book) (s : Side) : State := {book := b, first := s}

def command (a : State) : Command → State
  | .wait => a
  | .cancel => {a with live := none}
  | .start q l =>
    if !a.begun && q > 0 then {a with begun := true, live := some ⟨a.first,q,l⟩} else a
  | .reverse l =>
    if a.live.isNone && a.returned < a.opened then
      {a with live := some ⟨a.first.flip,a.opened-a.returned,l⟩} else a

def settle (v : Venue) (a : State) (p : ℚ) (depth : Nat) : State :=
  match a.live with
  | none => a
  | some o =>
    let q := fill v a.book o p depth
    {a with book := post v a.book o.side p q,
            opened := if o.side = a.first then a.opened+q else a.opened,
            returned := if o.side = a.first then a.returned else a.returned+q,
            live := if q = o.left then none else some {o with left := o.left-q}}

/-- 时间片：先公开价格与可选信号；指令入队或撤单；再揭示本单实际可分配量，撮合一次。 -/
structure Tick where
  price : ℚ
  signal : Nat
  depth : Nat
  deriving DecidableEq, Repr

structure Tape where
  state : State
  seen : List Tick := []
  deriving DecidableEq, Repr

abbrev Policy := Tape → ℚ → Nat → Command

def step (v : Venue) (π : Policy) (t : Tape) (x : Tick) : Tape :=
  ⟨settle v (command t.state (π t x.price x.signal)) x.price x.depth, x :: t.seen⟩

def run (v : Venue) (π : Policy) (t : Tape) (xs : List Tick) : Tape := xs.foldl (step v π) t

/-- 不同未来、乃至同一当前报价的不同未揭示流动性，不改变当下授权。 -/
def decisionAt (v : Venue) (π : Policy) (t : Tape) (path : List Tick) (k : Nat)
    (p : ℚ) (signal : Nat) := π (run v π t (path.take k)) p signal

theorem same_prefix {v π t xs ys k p signal} (h : xs.take k = ys.take k) :
    decisionAt v π t xs k p signal = decisionAt v π t ys k p signal := by simp [decisionAt,h]

@[simp] theorem command_book (a cmd) : (command a cmd).book = a.book := by
  cases cmd <;> simp [command] <;> split <;> rfl

theorem step_valid {v π t x} (ht : Valid t.state.book) : Valid (step v π t x).state.book := by
  let a := command t.state (π t x.price x.signal)
  change Valid (settle v a x.price x.depth).book
  have ha : Valid a.book := by simpa [a] using ht
  unfold settle; split
  · exact ha
  · apply post_valid ha (fill_legal ..)

theorem run_valid {v π t} (xs : List Tick) (h : Valid t.state.book) :
    Valid (run v π t xs).state.book := by
  induction xs generalizing t with
  | nil => exact h
  | cons x xs ih => exact ih (step_valid h)

/-- 正量开腿的实际数量已反向全数交割。 -/
def closed (a : State) : Prop := 0 < a.opened ∧ a.returned = a.opened

/-- 一个区间内累计的实付和实收费用，来自实际账单而非价差预报。 -/
def proceeds (a b : Book) := b.received-a.received
def spend (a b : Book) := b.bought-a.bought
def feesPaid (a b : Book) := b.fees-a.fees

theorem cf_noninc_iff (a b : Book) :
    cf b ≤ cf a ↔ spend a b + feesPaid a b ≤ proceeds a b := by
  unfold cf spend feesPaid proceeds; constructor <;> intro h <;> linarith

theorem ratio_noninc_iff {a b : Book} (hp : 0 < a.principal) (h : b.principal = a.principal) :
    cf b / b.principal ≤ cf a / a.principal ↔ spend a b + feesPaid a b ≤ proceeds a b := by
  rw [h, div_le_div_iff_of_pos_right hp,cf_noninc_iff]

/-- 选定观测边界（允许未闭合或撤单账）：路径反单调当且仅当每相邻区间净回款非负。 -/
theorem path_g3 (B : Nat → Book) :
    Antitone (fun i => cf (B i)) ↔
    ∀ i, spend (B i) (B (i+1)) + feesPaid (B i) (B (i+1)) ≤ proceeds (B i) (B (i+1)) := by
  constructor
  · intro h i; exact (cf_noninc_iff ..).mp (h (Nat.le_succ i))
  · intro h; exact antitone_nat_of_succ_le (fun i => (cf_noninc_iff ..).mpr (h i))

/-- 回合内每一股的来去相对开局对账。资金账与此式独立。 -/
def shareEq (base : Nat) (a : State) : Prop :=
  match a.first with
  | .buy => a.book.shares + a.returned = base + a.opened
  | .sell => a.book.shares + a.opened = base + a.returned

theorem command_shareEq {base a} (h : shareEq base a) (cmd : Command) :
    shareEq base (command a cmd) := by
  cases cmd <;> simp only [command]
  all_goals first | exact h | split <;> exact h

theorem settle_shareEq {base a} (h : shareEq base a) (v p depth) :
    shareEq base (settle v a p depth) := by
  unfold settle
  split
  · exact h
  · rename_i o ho
    obtain hs | ⟨_,_,_,hs,_⟩ := fill_legal v a.book o p depth
    · simp [hs,shareEq] at *; exact h
    · cases dir : a.first <;> cases sd : o.side <;>
        simp [shareEq,dir,sd,post] at *
      all_goals omega

theorem run_shareEq {base v π t} (xs : List Tick) (h : shareEq base t.state) :
    shareEq base (run v π t xs).state := by
  induction xs generalizing t with
  | nil => exact h
  | cons x xs ih => exact ih (settle_shareEq (command_shareEq h _) ..)

theorem actual_close_iff {base a} (h : shareEq base a) (ho : 0 < a.opened) :
    closed a ↔ a.book.shares = base := by
  cases sd : a.first <;> simp [shareEq,sd] at h <;> unfold closed <;> omega

theorem start_shareEq (b s) : shareEq b.shares (beginRound b s) := by
  cases s <;> simp [beginRound,shareEq]

/-- 在无挂单而有实际欠腿的账上，反向委托在本次报价一次闭合的充要条件；
法定手数、库存、含费现金都在 legal，市场可分配量是独立条件。 -/
theorem close_on_quote_iff {a : State} (ha : a.live = none) (hd : a.returned < a.opened)
    (v : Venue) (p limit : ℚ) (depth : Nat) :
    let o : Order := ⟨a.first.flip, a.opened-a.returned, limit⟩
    closed (settle v (command a (.reverse limit)) p depth) ↔
      o.left ≤ depth ∧ legal v a.book o p o.left := by
  let o : Order := ⟨a.first.flip,a.opened-a.returned,limit⟩
  change _ ↔ o.left ≤ _ ∧ _
  rw [← full_iff]
  have hs : o.side ≠ a.first := by dsimp [o]; cases a.first <;> decide
  simp only [command,ha,hd,Option.isNone_none,Bool.true_and,decide_true,ite_true,settle,closed]
  change (0 < (if o.side = a.first then _ else _) ∧ _ = _) ↔ _ = o.left
  have hs2 : a.first.flip ≠ a.first := hs
  dsimp only [o,Order.left] at *
  simp only [hs2,ite_false]
  omega

@[simp] theorem fill_depth_zero (v b o p) : fill v b o p 0 = 0 := by
  have h := fill_le v b o p 0; simpa using h

/-- 不论任何在线策略如何撤挂，零可分配量不能抹去已发生的两腿数量。 -/
theorem zero_depth_step (v π t x) (hx : x.depth = 0) :
    (step v π t x).state.opened = t.state.opened ∧ (step v π t x).state.returned = t.state.returned := by
  have aux (a : State) :
      (settle v a x.price 0).opened = a.opened ∧ (settle v a x.price 0).returned = a.returned := by
    unfold settle; split <;> simp
  obtain ⟨h1,h2⟩ := aux (command t.state (π t x.price x.signal))
  have cmd (a : State) (c : Command) :
      (command a c).opened = a.opened ∧ (command a c).returned = a.returned := by
    cases c <;> simp only [command]
    all_goals first | trivial | split <;> exact ⟨rfl,rfl⟩
  obtain ⟨h3,h4⟩ := cmd t.state (π t x.price x.signal)
  simpa [step,hx] using And.intro (h1.trans h3) (h2.trans h4)

theorem zero_depth_run {v π t} (xs : List Tick) (h : ∀ x ∈ xs, x.depth = 0) :
    (run v π t xs).state.opened = t.state.opened ∧ (run v π t xs).state.returned = t.state.returned := by
  induction xs generalizing t with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    have hh := zero_depth_step v π t x (h x (by simp))
    have hi := ih (t := step v π t x) (fun y hy => h y (by simp [hy]))
    exact ⟨hi.1.trans hh.1,hi.2.trans hh.2⟩

theorem no_unconditional_close {v π t} (hd : t.state.returned < t.state.opened)
    (xs : List Tick) (h : ∀ x ∈ xs, x.depth = 0) : ¬closed (run v π t xs).state := by
  obtain ⟨h1,h2⟩ := zero_depth_run (v:=v) (π:=π) (t:=t) xs h
  intro hc; have eq := hc.2; omega

/-- 即使有整手深度与无限高的买限价，有限现金仍买不起比全账现金还贵的一股。 -/
theorem no_buy_above_cash (v : Venue) (b : Book) (qty depth : Nat) (p limit : ℚ)
    (hp : 0 < p) (hCash : b.cash < p) :
    fill v b ⟨.buy,qty,limit⟩ p depth = 0 := by
  let o : Order := ⟨.buy,qty,limit⟩
  let q := fill v b o p depth
  change q = 0
  by_contra h
  obtain h0 | ⟨_,_,_,_,hc⟩ := fill_legal v b o p depth
  · exact h h0
  change 0 ≤ b.cash + (-(q*p) - charge v .buy p q) at hc
  have hn : (1 : ℚ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  have hqp : p ≤ q*p := by simpa using mul_le_mul_of_nonneg_right hn hp.le
  have hf : 0 ≤ charge v .buy p q := by
    simp [charge,h,v.fee_nonneg .buy _ (mul_nonneg (Nat.cast_nonneg q) hp.le)]
  linarith

/-- 开腿累计量不被回补超出，且尚挂的反向余单也没有超额。 -/
def reserved (a : State) : Prop :=
  a.returned ≤ a.opened ∧ ∀ o, a.live = some o → o.side ≠ a.first → o.left ≤ a.opened-a.returned

theorem command_reserved {a} (h : reserved a) (cmd : Command) : reserved (command a cmd) := by
  cases cmd with
  | wait => exact h
  | cancel => exact ⟨h.1,by simp [command]⟩
  | start n l =>
    simp only [command]; split
    · exact ⟨h.1,by intro o he; cases he; simp⟩
    · exact h
  | reverse l =>
    simp only [command]; split
    · exact ⟨h.1,by intro o he; cases he; simp⟩
    · exact h

theorem settle_reserved {a} (h : reserved a) (v p depth) : reserved (settle v a p depth) := by
  obtain ⟨h0,h1⟩ := h
  unfold settle
  split
  · exact ⟨h0,h1⟩
  · rename_i o ho
    let q := fill v a.book o p depth
    have hl : q ≤ o.left := le_trans (fill_le ..) (min_le_left ..)
    by_cases same : o.side = a.first
    · simp only [reserved,same,ite_true]
      constructor
      · omega
      · intro o' ht
        split at ht <;> cases ht
        simp
    · have hq := h1 o ho same
      simp only [reserved,same,ite_false]
      constructor
      · change a.returned + q ≤ a.opened; omega
      · intro o' ht
        split at ht <;> cases ht
        change _ → o.left-q ≤ a.opened-(a.returned+q)
        omega

theorem run_reserved {v π t} (xs : List Tick) (h : reserved t.state) :
    reserved (run v π t xs).state := by
  induction xs generalizing t with
  | nil => exact h
  | cons x xs ih => exact ih (settle_reserved (command_reserved h _) ..)

theorem start_reserved (b s) : reserved (beginRound b s) := by simp [reserved,beginRound]

/-- 当前有卖出待回补 q 股，反向报价的不确定集合 E 可任取。
固定限价的当次保证全补当且仅当 E 的每一可发生报价都满足以下四项，
其中资金必须负担实际 q 股的整笔费用。对多次成交应使用各片的实际费用。 -/
theorem robust_rebuy_iff {a : State} (hs : a.first = .sell) (ha : a.live = none)
    (hd : a.returned < a.opened) (v : Venue) (limit : ℚ) (E : ℚ → Nat → Prop) :
    (∀ p d, E p d → closed (settle v (command a (.reverse limit)) p d)) ↔
      ∀ p d, E p d →
        let q := a.opened-a.returned
        q ≤ d ∧ (0 < p ∧ p ≤ limit) ∧ v.buyLot ∣ q ∧ q*p + charge v .buy p q ≤ a.book.cash := by
  have hq : a.opened-a.returned ≠ 0 := by omega
  have pointwise (p : ℚ) (d : Nat) :
      closed (settle v (command a (.reverse limit)) p d) ↔
        let q := a.opened-a.returned
        q ≤ d ∧ (0 < p ∧ p ≤ limit) ∧ v.buyLot ∣ q ∧ q*p + charge v .buy p q ≤ a.book.cash := by
    have hclose := close_on_quote_iff ha hd v p limit d
    dsimp only at hclose
    rw [hclose]
    simp only [legal,hq,hs,Side.flip,crosses,lot,cashMove,false_or]
    constructor
    · rintro ⟨hl,hp,ht,hm,_,hfund⟩
      exact ⟨hl,⟨hp,ht⟩,hm,by linarith⟩
    · rintro ⟨hl,⟨hp,ht⟩,hm,hfund⟩
      exact ⟨hl,hp,ht,hm,by simp,by linarith⟩
  exact ⟨fun h p d he => (pointwise p d).mp (h p d he),
         fun h p d he => (pointwise p d).mpr (h p d he)⟩

end FundFills
