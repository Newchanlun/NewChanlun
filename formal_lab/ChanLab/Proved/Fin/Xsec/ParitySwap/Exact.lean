module

public import ChanLab.Proved.Fin.Xsec.ParitySwap.Ledger
import Mathlib.Tactic.Ring

/-! # 给定两笔毛额与实际回报，能否按等额换股？

clear 从已获卖出授权的状态开始，复用账本的 sell 与 buy；两笔同拍实成毛额相等才算精确。
exact_possible 刻画可接受的回报存在性：共同整手格、双方容量、旧股库存及两笔费用都要满足。
它不把存在一组回报当成市场已给出回报。
-/

open ChanLab.Xsec.ParitySwap
namespace ChanLab.Fin.ParitySwap

@[expose] public section

/-- 定义只选取实际生效的整手回报；没有把挂单或行情容量记为成交。 -/
def clear (c : Config) (h : Book) (p : Policy Report) (prev : List Report) (o : Report)
    (q k l : ℕ) : Phase :=
  (readTick c h p ⟨prev, .selling q⟩ ⟨o, ⟨k,l⟩⟩).state.phase

/-- 若买腿政策已放行，两份已收到的同拍回报何时真能落成精确等毛额？
固定回报手数而非按未来回调成交。 -/
theorem clear_exact_iff (c : Config) (h : Book) (p : Policy Report) (prev : List Report)
    (o : Report) (q k l : ℕ) (go : p.enter prev o = true)
    (a : 0 < c.lotA) (b : 0 < c.lotB) (sa : 0 < o.px.a) (sb : 0 < o.px.b)
    (v : gross (sold c o k) = gross (bought c o l)) :
    clear c h p prev o q k l = .settled (sold c o k) (bought c o l) ↔
    0 < k ∧ k ≤ q ∧ k ≤ o.sellCapacity ∧ ((k*c.lotA : ℕ) : ℤ) ≤ h.a ∧
      0 < l ∧ l ≤ o.buyCapacity ∧ (c.feeA : ℤ) + c.feeB ≤ h.cash := by
  have scaled : (gross (sold c o k) : ℤ) = gross (bought c o l) := by exact_mod_cast v
  change buy c h (p.enter prev o) ⟨o,⟨k,l⟩⟩ (sell c h ⟨o,⟨k,l⟩⟩ (.selling q)) = _ ↔ _
  simp only [sell, a, sa, true_and]
  change (buy c h (p.enter prev o) ⟨o, ⟨k,l⟩⟩
    (if 0 < k ∧ k ≤ q ∧ k ≤ o.sellCapacity ∧ ((k*c.lotA : ℕ) : ℤ) ≤ h.a ∧
       0 ≤ (sellBook h (sold c o k)).cash then .funded (sold c o k) else .selling q)
    = .settled (sold c o k) (bought c o l)) ↔ _
  split_ifs with hsale
  · have readCash : (buyBook (sellBook h (sold c o k)) (bought c o l)).cash =
        h.cash - c.feeA - c.feeB := by
      change h.cash + (gross (sold c o k) : ℤ) - c.feeA - gross (bought c o l) - c.feeB = _
      rw [scaled]; ring
    simp only [buy, go, b, sb, true_and]
    change (if 0 < l ∧ l ≤ o.buyCapacity ∧ gross (bought c o l) ≤ gross (sold c o k) ∧
      0 ≤ (buyBook (sellBook h (sold c o k)) (bought c o l)).cash then
      Phase.settled (sold c o k) (bought c o l) else .funded (sold c o k)) = _ ↔ _
    rw [readCash, v]
    simp only [le_refl, true_and]
    rcases hsale with ⟨hk,hq,hcs,hown,_⟩
    split_ifs <;> simp_all <;> omega
  · simp only [buy, reduceCtorEq, false_iff]
    rintro ⟨hk,hq,hcs,hown,_,_,hfees⟩
    apply hsale
    refine ⟨hk,hq,hcs,hown,?_⟩
    change 0 ≤ h.cash + (gross (sold c o k) : ℤ) - c.feeA
    omega

/-- 可落账的同拍、精确等毛额回报存在，当且仅当金额在共同整手格、容量和资金界内。 -/
theorem exact_possible (c : Config) (h : Book) (p : Policy Report) (prev : List Report)
    (o : Report) (q held V : ℕ) (own : h.a = held) (go : p.enter prev o = true)
    (a : 0 < c.lotA) (b : 0 < c.lotB) (sa : 0 < o.px.a) (sb : 0 < o.px.b)
    (nonzero : 0 < V) :
    (∃ k l : ℕ, gross (sold c o k) = V ∧ gross (bought c o l) = V ∧
      clear c h p prev o q k l = .settled (sold c o k) (bought c o l)) ↔
    Nat.lcm (c.lotA*o.px.a) (c.lotB*o.px.b) ∣ V ∧
      V ≤ (c.lotA*o.px.a) * min q (min o.sellCapacity (held / c.lotA)) ∧
      V ≤ (c.lotB*o.px.b) * o.buyCapacity ∧
      (c.feeA : ℤ) + c.feeB ≤ h.cash := by
  have executable_lattice (A B S T V : ℕ) (ha : 0 < A) (hb : 0 < B) (hv : 0 < V) :
      (∃ k l : ℕ, 0 < k ∧ k ≤ S ∧ 0 < l ∧ l ≤ T ∧ A*k = V ∧ B*l = V) ↔
      Nat.lcm A B ∣ V ∧ V ≤ A*S ∧ V ≤ B*T := by
    constructor
    · rintro ⟨k,l,_,hk,_,hl,ea,eb⟩
      exact ⟨Nat.lcm_dvd ⟨k,ea.symm⟩ ⟨l,eb.symm⟩,
        ea ▸ Nat.mul_le_mul_left A hk, eb ▸ Nat.mul_le_mul_left B hl⟩
    · rintro ⟨hd,hs,ht⟩
      obtain ⟨k,ek⟩ := dvd_trans (Nat.dvd_lcm_left A B) hd
      obtain ⟨l,el⟩ := dvd_trans (Nat.dvd_lcm_right A B) hd
      have kp : 0 < k := by
        by_contra! hz
        have zero : k = 0 := by omega
        rw [zero, Nat.mul_zero] at ek
        omega
      have lp : 0 < l := by
        by_contra! hz
        have zero : l = 0 := by omega
        rw [zero, Nat.mul_zero] at el
        omega
      exact ⟨k,l,kp,
        (Nat.le_of_mul_le_mul_left (ek ▸ hs) ha),lp,
        (Nat.le_of_mul_le_mul_left (el ▸ ht) hb),ek.symm,el.symm⟩
  let A := c.lotA*o.px.a
  let B := c.lotB*o.px.b
  let S := min q (min o.sellCapacity (held / c.lotA))
  have gs (k : ℕ) : gross (sold c o k) = A*k := by simp [gross, sold, A]; ring
  have gb (l : ℕ) : gross (bought c o l) = B*l := by simp [gross, bought, B]; ring
  have hc (k : ℕ) : k ≤ S ↔ k ≤ q ∧ k ≤ o.sellCapacity ∧ ((k*c.lotA : ℕ) : ℤ) ≤ h.a := by
    simp [S, Nat.le_div_iff_mul_le a, own]
    intros; exact_mod_cast Iff.rfl
  have lat := executable_lattice A B S o.buyCapacity V (Nat.mul_pos a sa) (Nat.mul_pos b sb) nonzero
  constructor
  · rintro ⟨k,l,x,y,done⟩
    have cf := (clear_exact_iff c h p prev o q k l go a b sa sb (x.trans y.symm)).mp done
    rcases cf with ⟨kp,kq,kc,kh,lp,lc,f⟩
    rcases lat.mp ⟨k,l,kp,(hc k).mpr ⟨kq,kc,kh⟩,lp,lc,(gs k).symm.trans x,(gb l).symm.trans y⟩ with
      ⟨g,lo,hi⟩
    exact ⟨g,lo,hi,f⟩
  · rintro ⟨g,lo,hi,f⟩
    obtain ⟨k,l,kp,ks,lp,lc,x,y⟩ := lat.mpr ⟨g,lo,hi⟩
    rcases (hc k).mp ks with ⟨kq,kc,kh⟩
    have x' := (gs k).trans x
    have y' := (gb l).trans y
    exact ⟨k,l,x',y',(clear_exact_iff c h p prev o q k l go a b sa sb (x'.trans y'.symm)).mpr
      ⟨kp,kq,kc,kh,lp,lc,f⟩⟩

end

end ChanLab.Fin.ParitySwap
