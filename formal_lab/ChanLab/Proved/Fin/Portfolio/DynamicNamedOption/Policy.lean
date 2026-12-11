module

public import ChanLab.Proved.Fin.Portfolio.DynamicNamedOption.Execution
public import ChanLab.Proved.Fin.FundFills

/-! 以整本旧账递推，不把期权重改回股票重。时钟 t 的末账先持过 t→t+1；
    下一拍沿尚未吸收的唯一价格历史再接单。 -/
namespace ChanLab.Fin.DynamicNamedOption
@[expose] public section

open ChanLab.Fin.FiniteCallMarket ChanLab.Fin.CallReplication ChanLab.Fin.NamedOption
noncomputable section
set_option maxRecDepth 10000
attribute [local irreducible] lowPx highPx spot
/-- 从股单实成末账读取现金和股数。现金沿用原账扣费后的余额。 -/
def ofStockBook (b : FundFills.Book) : Account := ⟨b.cash, b.shares⟩

def units (r : Account) := r.shares / 100
def canonical (r : Account) := rep r.cash (units r)
def stockBook (r : Account) := shareBook r.cash r.shares

/-- 真正持过下次报价的，是逐笔成交后的仓位。比较其所有相容后继；不读成交后的第二次指令。 -/
def Next (t : Pre) (a : Inv) (r : Account) : Prop :=
  ∀ v, seen t.castSucc v = none → marked (book a) t.succ v = marked (stockBook r) t.succ v

theorem allMarks (r : Account) (h : 100 ∣ r.shares) (u : Time) (v : Leaf) :
    marked (book (canonical r)) u v = marked (stockBook r) u v := by
  obtain ⟨k,hk⟩ := h
  have hd : units r = k := by unfold units; omega
  simp only [book,canonical,hd,rep,stockBook,hk,optionBook,shareBook,marked,
    ChanLab.Fin.CallReplication.quote,qty, Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,
    Nat.cast_mul,Nat.cast_ofNat,zero_mul,add_zero]
  rw [← syntheticStock u v]
  ring

theorem next_iff (t : Pre) (a : Inv) (r : Account) :
    Next t a r ↔ 100 ∣ r.shares ∧ a = canonical r := by
  constructor
  · intro e
    have id := identifyExits a.cash a.low (-a.short) r.cash r.shares (by
      intro z
      have h := e (some (t,z)) (by simp [seen])
      have hs : seen t.succ (some (t,z)) = some (t,z) := by simp [seen]
      simpa only [book,stockBook,frozenBook _ hs] using h)
    obtain ⟨ec,el,eh⟩ := id
    have eh' : (r.shares:ℝ)=100*a.short := by linarith
    have eq : (r.shares:ℤ)=100*a.short := by exact_mod_cast eh'
    have low : a.low = 2*a.short := by
      have hx : (a.low:ℝ) = 2*a.short := by linarith
      exact_mod_cast hx
    have lot : 100 ∣ r.shares := by omega
    have k : a.short = (units r:ℕ) := by unfold units; omega
    refine ⟨lot,?_⟩
    cases a; simp_all [canonical,rep]
  · rintro ⟨h,rfl⟩ v _; exact allMarks r h _ v

variable {n : ℕ}
abbrev Rows (n : ℕ) := Fin n → Account
abbrev Books (n : ℕ) := Fin n → Inv
abbrev Tickets (n : ℕ) := Fin n → Tape

def Fits (f : Tickets n) (d : Tape) := ∀ s, ∑ i, f i s ≤ d s
def orders (x y : Rows n) : Tickets n := fun i => need (units (x i)) (units (y i))

/-- 买低、卖低、卖开高、买平高分别共用外部供量。若各账增持的百股手数之和为 P，
    减持之和为 M，四侧至少须有 (2P, 2M, P, M) 张；每账另验净现金。 -/
def Check (t : Pre) (x y : Rows n) (d : Tape) : Prop :=
  (∀ i, 100 ∣ (y i).shares ∧ 0 ≤ (y i).cash ∧
    (y i).cash = funds t (x i).cash (units (x i)) (units (y i))) ∧ Fits (orders x y) d

def Trades (t : Pre) (a : Books n) (f : Tickets n) (d : Tape) (a' : Books n) :=
  Fits f d ∧ ∀ i, Filled t (a i) (f i) ∧ after t (a i) (f i) = a' i

/-- 一拍、具名、对所有未来的实成复制。左侧容许四侧任意多次周转。 -/
private theorem fromLots_iff (t : Pre) (x y : Rows n) (d : Tape) (hx : ∀ i, 0 ≤ (x i).cash) :
    (∃ f a', Trades t (canonical ∘ x) f d a' ∧ ∀ i, Next t (a' i) (y i)) ↔ Check t x y d := by
  constructor
  · rintro ⟨f,a',⟨cap,per⟩,next⟩
    have eq (i) := ((per i).2).trans (((next_iff ..).mp (next i)).2)
    have pay (i) : (y i).cash = funds t (x i).cash (units (x i)) (units (y i)) := by
      have he := parityCash t (x i).cash (units (x i)) (units (y i)) (f i)
        (congrArg Inv.low (eq i)) (congrArg Inv.short (eq i))
      exact (congrArg Inv.cash (eq i)).symm.trans he
    refine ⟨fun i => ⟨((next_iff ..).mp (next i)).1,?_,pay i⟩,fun s => ?_⟩
    · exact le_trans (finalSafe (per i).1).1 (congrArg Inv.cash (eq i)).le
    · apply le_trans (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => ?_)) (cap s)
      apply lowerBounds (t:=t) (b:=(x _).cash)
      simpa only [Function.comp_apply,canonical,pay i] using eq i
  · rintro ⟨per,cap⟩
    refine ⟨orders x y,canonical ∘ y,⟨cap,?_⟩,fun i => (next_iff ..).mpr ⟨(per i).1,rfl⟩⟩
    intro i
    obtain ⟨_,hy,c⟩ := per i
    obtain ⟨hf,he⟩ := build t _ _ _ (hx i) (c ▸ hy)
    exact ⟨hf,by simpa only [Function.comp_apply,canonical,orders,c] using he⟩

/-- 输入上拍实际留下的期权仓 a；先验它逐账复制旧股账，再判能否实成新股账。
    整百股、旧仓相符、逐账末现金、四侧共享毛量缺一不可。 -/
theorem local_iff (t : Pre) (a : Books n) (x y : Rows n) (d : Tape) (hx : ∀ i, 0 ≤ (x i).cash) :
    ((∀ i, Next t (a i) (x i)) ∧
      ∃ f a', Trades t a f d a' ∧ ∀ i, Next t (a' i) (y i)) ↔
    ((∀ i, 100 ∣ (x i).shares) ∧ a = canonical ∘ x) ∧ Check t x y d := by
  constructor
  · rintro ⟨old, run⟩
    have eq : a = canonical ∘ x := funext fun i => ((next_iff ..).mp (old i)).2
    exact ⟨⟨fun i => ((next_iff ..).mp (old i)).1, eq⟩, (fromLots_iff t x y d hx).mp (eq ▸ run)⟩
  · rintro ⟨⟨lot, rfl⟩, ck⟩
    exact ⟨fun i => (next_iff ..).mpr ⟨lot i, rfl⟩, (fromLots_iff t x y d hx).mpr ck⟩

/-- x(0) 是已复制的股账；x(t.succ) 是 t 见价成交后的股账，单位仍为股。
    a(0) 为实有期权账，以后 a(t.succ) 必须是上一步逐笔实成唯一算出的账。 -/
def Strategy (opening : Books n) (x : Time → Rows n) (d : Pre → Tape) :=
  ∃ (a : Time → Books n) (f : Pre → Tickets n), a 0 = opening ∧
    ∀ t : Pre, Trades t (a t.castSucc) (f t) (d t) (a t.succ) ∧
      ∀ i, Next t (a t.succ i) (x t.succ i)

/-- 全树，不按未来叶选首笔；同一活历史只有一组 f(t)，退出后不再下单。 -/
theorem strategy_iff (opening : Books n) (x : Time → Rows n) (d : Pre → Tape)
    (initial : ∀ i, 0 ≤ (x 0 i).cash ∧ Next 0 (opening i) (x 0 i)) :
    Strategy opening x d ↔ ∀ t, Check t (x t.castSucc) (x t.succ) (d t) := by
  have first : opening = canonical ∘ x 0 := funext fun i => ((next_iff ..).mp (initial i).2).2
  constructor
  · rintro ⟨a,f,h0,run⟩
    have known (u : Time) : a u = canonical ∘ x u := by
      induction u using Fin.cases with
      | zero => exact h0.trans first
      | succ t => funext i; exact ((next_iff ..).mp ((run t).2 i)).2
    have positive (u : Time) (i : Fin n) : 0 ≤ (x u i).cash := by
      induction u using Fin.cases with
      | zero => exact (initial i).1
      | succ t =>
        have e := ((run t).1.2 i).2
        have hh := (finalSafe ((run t).1.2 i).1).1
        rw [e,known] at hh; exact hh
    intro t
    apply (fromLots_iff t _ _ _ (positive _)).mp
    exact ⟨f t,a t.succ,known t.castSucc ▸ (run t).1,(run t).2⟩
  · intro ck
    refine ⟨fun u => canonical ∘ x u,fun t => orders (x t.castSucc) (x t.succ),first.symm,?_⟩
    have positive (u : Time) (i : Fin n) : 0 ≤ (x u i).cash := by
      induction u using Fin.cases with
      | zero => exact (initial i).1
      | succ t => exact ((ck t).1 i).2.1
    intro t
    refine ⟨⟨(ck t).2,?_⟩,fun i => (next_iff ..).mpr ⟨((ck t).1 i).1,rfl⟩⟩
    intro i
    obtain ⟨_,hy,c⟩ := (ck t).1 i
    obtain ⟨hf,he⟩ := build t _ _ _ (positive _ i) (c ▸ hy)
    exact ⟨hf,by simpa only [Function.comp_apply,canonical,orders,c] using he⟩

/-- 即刻退出的叶持到原到期日；活到 81 的叶同样用真实末价结算。 -/
theorem maturity (t : Pre) (a : Inv) (r : Account) (h : Next t a r) (v : Leaf) :
    a.cash = r.cash ∧ marked (book a) 81 v = r.cash + r.shares * terminalStock v := by
  obtain ⟨lot,rfl⟩ := (next_iff ..).mp h
  exact ⟨rfl,(allMarks r lot _ v).trans (by simp [stockBook,shareBook,marked,ChanLab.Fin.CallReplication.quote,lastStock])⟩

end
end
end ChanLab.Fin.DynamicNamedOption
