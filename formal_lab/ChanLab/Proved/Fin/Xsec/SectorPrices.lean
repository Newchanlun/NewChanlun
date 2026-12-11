module

public import ChanLab.Proved.Xsec.ClassEvents
public import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # 用同一份预热和两笔续价实现全部不降类别配对

106:22 的八个周期是例子。这里另选含当拍的足窗 SMA，以及“昨日价 ≤ 昨日线且
今日价 > 今日线”的上穿；窗口从下标 233 起。上穿是单拍事件，类别取窗口内曾攻克
的连续前缀。pairSpec 在同一份正有理预热上实现 45 对；flatOpen 说明不能换成任意
给定预热：若预热全平，则首拍只有第 1 或 9 类。
-/

open ChanLab.Xsec.SectorMigration
namespace ChanLab.Fin.SectorPrices

@[expose] public section

abbrev Quotes := ℕ → ℚ

def periods : List ℕ := [5,13,21,34,55,89,144,233]

def period (i : ℕ) := periods[i]?.getD 0

def cumul (p : Quotes) : ℕ → ℚ
  | 0 => 0
  | n+1 => cumul p n + p n

theorem windowSum (p : Quotes) (start L : ℕ) :
    cumul p (start+L)-cumul p start = ((List.range L).map fun j => p (start+j)).sum := by
  induction L with
  | zero => simp
  | succ L ih => rw [List.range_succ]; simp only [List.map_append, List.sum_append,
       List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,cumul]
                 change cumul p (start+L)+p (start+L)-cumul p start = _
                 rw [← ih]; ring

/-- stop 是右开端点；长度为零或不够 L 笔时没有均线。 -/
def sma (p : Quotes) (stop L : ℕ) : Option ℚ :=
  if 0<L ∧ L≤stop then some ((cumul p stop-cumul p (stop-L))/(L:ℚ)) else none

def up (tot p : Quotes) (L j : ℕ) : Bool :=
  decide (0<L ∧ L≤j ∧ p (j-1)*(L:ℚ) ≤ tot j-tot (j-L) ∧
     tot (j+1)-tot (j+1-L) < p j*(L:ℚ))

def hits (p : Quotes) : Hits := fun i j => up (cumul p) p (period i) j

theorem up_iff (p : Quotes) (L j : ℕ) :
 up (cumul p) p L j = true ↔
   ∃ old new, sma p j L = some old ∧ sma p (j+1) L = some new ∧ p (j-1) ≤ old ∧ new < p j := by
  by_cases h : 0<L ∧ L≤j
  · have h' : 0<L ∧ L≤j+1 := by omega
    have pos : (0:ℚ)<L := by exact_mod_cast h.1
    simp [up,sma,h,h', le_div_iff₀ pos, div_lt_iff₀ pos]
  · simp [sma,h,up]; tauto

def point (p : Quotes) : Row := ((grade (hits p) 233 233:ℤ),(grade (hits p) 233 234:ℤ))

def levels : List ℚ := [2001/2,1003,1007,1012,1020,1032,1050,1080,1118]

def level (i : ℕ) : ℚ := levels[i]?.getD 1000

/-- 全股共用的前 233 个收盘为 1232, 1231, …, 1000；i、j 是零基类别。 -/
def path (i j d : ℕ) : ℚ :=
  if d<233 then 1232-(d:ℚ) else if d=233 then level i else level j+1/8

def warm (p : Quotes) : Prop := (∀ d, 0 < p d) ∧ ∀ d<233, p d = 1232-(d:ℚ)

/-- 每个构造序列都是正有理报价，所有序列逐拍共享同一预热。 -/
theorem path_warm (i j : ℕ) : warm (path i j) := by
  have level_pos (i : ℕ) : 0 < level i := by
    by_cases h : i < 9
    · interval_cases i <;> decide +kernel
    · have he : levels[i]? = none := List.getElem?_eq_none (by unfold levels; simpa using (show 9 ≤ i from by omega))
      simp [level,he]
  have path_pos (i j d : ℕ) : 0 < path i j d := by
    unfold path; split
    next h => have : (d:ℚ) < 233 := by exact_mod_cast h
              linarith
    next => split
            next => exact level_pos _
            next => linarith only [level_pos j]
  exact ⟨path_pos i j,fun d h => by simp [path,h]⟩

private def warmSum (n : ℕ) : ℚ := (n:ℚ)*1232 - (n:ℚ)*((n:ℚ)-1)/2

private def fast (i j k : ℕ) : ℚ :=
  if k≤233 then warmSum k else warmSum 233 + level i + ((k:ℚ)-234)*(level j+1/8)

private def flag (i j line time : ℕ) : Bool := up (fast i j) (path i j) (period line) time

private def shortPoint (i j : ℕ) : Row :=
  ((1+prefixLength 8 (fun line => flag i j line 233) : ℕ),
   (1+prefixLength 8 (fun line => flag i j line 233 || flag i j line 234) : ℕ))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
/-- 对九类的全部 45 个不降配对，两个收盘连续上涨。首拍新穿前 i 线，
次拍只新穿随后 j−i 线；累计读数为一基的 (i+1,j+1)。 -/
theorem pairSpec (i j : Fin 9) (h : i ≤ j) :
    point (path i j) = ((i.val:ℤ)+1,(j.val:ℤ)+1) ∧
    (path i j 232 < path i j 233 ∧ path i j 233 < path i j 234) ∧
    ∀ k : Fin 8, hits (path i j) k 233 = decide (k.val < i.val) ∧
      hits (path i j) k 234 = decide (i.val ≤ k.val ∧ k.val < j.val) := by
  have prefix_fast (i j k : ℕ) : cumul (path i j) k = fast i j k := by
    induction k with
    | zero => norm_num [cumul,fast,warmSum]
    | succ k ih =>
      rw [cumul,ih]
      by_cases h : k<233
      · simp only [fast,path,ite_eq_left h,ite_eq_left (show k≤233 by omega),ite_eq_left (show k+1≤233 by omega),
          warmSum,Nat.cast_add,Nat.cast_one]; ring
      · by_cases e : k=233
        · subst k; norm_num [fast,path]
        · simp only [fast,path,ite_eq_right h,ite_eq_right e,ite_eq_right (show ¬k≤233 by omega),
            ite_eq_right (show ¬k+1≤233 by omega),Nat.cast_add,Nat.cast_one]; ring
  have hit_flag (i j : ℕ) : hits (path i j) = flag i j := by
    funext line time; simp only [hits,flag,up,prefix_fast]
  have point_fast (i j : ℕ) : point (path i j) = shortPoint i j := by
    simp only [point,grade,everAtStart,everAtNext,shortPoint,hit_flag]
  have table : ∀ a b : Fin 9, a ≤ b →
      shortPoint a b = ((a.val:ℤ)+1,(b.val:ℤ)+1) ∧
      (path a b 232 < path a b 233 ∧ path a b 233 < path a b 234) ∧
      ∀ k : Fin 8, flag a b k 233 = decide (k.val < a.val) ∧
        flag a b k 234 = decide (a.val ≤ k.val ∧ k.val < b.val) := by decide +kernel
  rw [point_fast, hit_flag]
  exact table i j h

def encode (r : Row) : Quotes := path (r.1.toNat-1) (r.2.toNat-1)

/-- 按一基类别配对取得原始报价，无须为不同股改预热或读数器。 -/
theorem encode_read (r : Row) (hv : valid r) : point (encode r) = r := by
  obtain ⟨hl,hm,hh⟩ := hv
  let i : Fin 9 := ⟨r.1.toNat-1,by omega⟩
  let j : Fin 9 := ⟨r.2.toNat-1,by omega⟩
  have e := (pairSpec i j (by change r.1.toNat-1 ≤ r.2.toNat-1; omega)).1
  change point (path i j) = r
  rw [e]; apply Prod.ext <;> dsimp [i,j] <;> omega

theorem named {ι : Type*} (r : ι → Row) (hv : ∀ i, valid (r i)) :
   ∃ pp : ι → Quotes, ∀ i, warm (pp i) ∧ point (pp i) = r i :=
   ⟨fun i => encode (r i), fun i => ⟨path_warm _ _,encode_read _ (hv i)⟩⟩

theorem flatOpen (p : Quotes) (q : ℚ) (hc : ∀ d<233, p d=q) :
    grade (hits p) 233 233 = if q < p 233 then 9 else 1 := by
  have constSum (p : Quotes) (q : ℚ) (hc : ∀ d<233, p d=q) (n : ℕ) (hn : n≤233) :
      cumul p n = (n:ℚ)*q := by
    induction n with
    | zero => simp [cumul]
    | succ n ih => rw [cumul,ih (by omega),hc n (by omega),Nat.cast_succ]; ring
  have constHit (p : Quotes) (q : ℚ) (hc : ∀ d<233, p d=q) (L : ℕ) (hl : 2≤L ∧ L≤233) :
      up (cumul p) p L 233 = true ↔ q < p 233 := by
    have h₀ := constSum p q hc
    have hb : (0:ℚ)<(L:ℚ)-1 := by
      apply sub_pos.mpr; exact_mod_cast (show 1<L from by omega)
    have prior : p (233-1)=q := hc _ (by decide)
    have next : cumul p (233+1) = (233:ℚ)*q+p 233 := by rw [cumul,h₀ 233 le_rfl]; norm_num
    simp only [up,decide_eq_true_eq]
    rw [prior,next,h₀ 233 le_rfl,h₀ (233-L) (by omega),h₀ (233+1-L) (by omega),
        Nat.cast_sub (show L≤233 from hl.2),Nat.cast_sub (show L≤233+1 from by omega)]
    push_cast
    have old : q*(L:ℚ) ≤ 233*q-(233-L)*q := by apply le_of_eq; ring
    have rhs : p 233*(L:ℚ)-(233*q+p 233-(234-L)*q) = (p 233-q)*((L:ℚ)-1) := by ring
    constructor
    · intro h
      have pos : 0<(p 233-q)*((L:ℚ)-1) := by linarith only [rhs,h.2.2.2]
      exact sub_pos.mp ((mul_pos_iff_of_pos_right hb).1 pos)
    · intro h
      have pos := mul_pos (sub_pos.mpr h) hb
      refine ⟨by omega,hl.2,old,?_⟩; linarith only [rhs,pos]
  have m : (fun i => hits p i 233) = fun i => decide (i<8 ∧ q<p 233) := by
    funext i; apply Bool.eq_iff_iff.2
    simp only [hits,decide_eq_true_eq]
    by_cases hi : i<8
    · have bounds : 2≤period i ∧ period i≤233 := by interval_cases i <;> decide +kernel
      rw [constHit p q hc _ bounds]; simp [hi]
    · have he : periods[i]? = none := List.getElem?_eq_none (by change 8 ≤ i; omega)
      simp [period,he,up,hi]
  simp only [grade,everAtStart,m]
  by_cases h : q<p 233
  · simp only [h,and_true,↓reduceIte,prefixLength_cut]; decide
  · simp only [h,and_false,decide_false,↓reduceIte]; rfl

end

end ChanLab.Fin.SectorPrices
