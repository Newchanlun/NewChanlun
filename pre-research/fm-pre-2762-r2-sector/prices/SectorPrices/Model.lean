import SectorMigration.Event

namespace R2.SectorPrices
open R2.Move
abbrev Quotes := ℕ → ℚ
def periods : List ℕ := [5,13,21,34,55,89,144,233]
def period (i : ℕ) := periods[i]?.getD 0

/-- 前 n 拍原始收盘之和，不含下标 n。 -/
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

/-- 以 stop 为不包括在内的右端；不满窗或长度为零返回 none。 -/
def sma (p : Quotes) (stop L : ℕ) : Option ℚ :=
  if 0<L ∧ L≤stop then some ((cumul p stop-cumul p (stop-L))/(L:ℚ)) else none

/-- 只读原价和其前缀和。前一拍不高于旧足窗、这一拍严格高于新足窗；两窗均含各自末价。 -/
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

/-- 冻结上一研究件的窗口读数改用真实收盘所产生的上穿。 -/
def point (p : Quotes) : Row := ((grade (hits p) 233 233:ℤ),(grade (hits p) 233 234:ℤ))

def levels : List ℚ := [2001/2,1003,1007,1012,1020,1032,1050,1080,1118]
def level (i : ℕ) : ℚ := levels[i]?.getD 1000

/-- 同一份233拍预热，i,j 从0起标记目标旧、新类别。 -/
def path (i j d : ℕ) : ℚ :=
  if d<233 then 1232-(d:ℚ) else if d=233 then level i else level j+1/8

theorem level_pos (i : ℕ) : 0 < level i := by
  by_cases h : i < 9
  · interval_cases i <;> decide +kernel
  · have he : levels[i]? = none := List.getElem?_eq_none (by unfold levels; simpa using (show 9 ≤ i from by omega))
    simp [level,he]

theorem path_pos (i j d : ℕ) : 0 < path i j d := by
  unfold path; split
  next h => have : (d:ℚ) < 233 := by exact_mod_cast h
            linarith
  next => split
          next => exact level_pos _
          next => linarith only [level_pos j]

theorem shared_warm (i j d : ℕ) (h : d<233) : path i j d = 1232-(d:ℚ) := by simp [path,h]

def warmSum (n : ℕ) : ℚ := (n:ℚ)*1232 - (n:ℚ)*((n:ℚ)-1)/2

def fast (i j k : ℕ) : ℚ :=
  if k≤233 then warmSum k else warmSum 233 + level i + ((k:ℚ)-234)*(level j+1/8)

theorem prefix_fast (i j k : ℕ) : cumul (path i j) k = fast i j k := by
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

end R2.SectorPrices
