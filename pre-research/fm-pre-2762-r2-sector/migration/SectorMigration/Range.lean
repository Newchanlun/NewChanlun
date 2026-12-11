import SectorMigration.Cell

namespace R2.Move

/-- 未舍入总分 S 对当时强股数的下、上界。整数除法向下取整。 -/
def low (n t S : ℤ) : ℤ := max 0 (-((n*(t-1)-S)/(10-t)))
def high (n t S : ℤ) : ℤ := min n ((S-n)/(t-1))

theorem marginal {n t S h : ℤ} (ht : 2 ≤ t ∧ t ≤ 9) :
    low n t S ≤ h ∧ h ≤ high n t S ↔
      0 ≤ h ∧ h ≤ n ∧ n+h*(t-1) ≤ S ∧ S ≤ n*(t-1)+h*(10-t) := by
  simp only [low, high, max_le_iff, le_min_iff]
  have ha : 0 < 10-t := by omega
  have hb : 0 < t-1 := by omega
  have hh : -((n*(t-1)-S)/(10-t)) ≤ h ↔ S ≤ n*(t-1)+h*(10-t) := by
    rw [neg_le, Int.le_ediv_iff_mul_le ha, neg_mul]
    omega
  rw [hh, Int.le_ediv_iff_mul_le hb]
  omega

/-- 用同一个 h 表示旧强股数，故新强股数必须为 h+c。 -/
theorem commonOld {t : ℤ} (ht : 2 ≤ t ∧ t ≤ 9) (n c : ℕ) (X Y : ℤ) :
    Observed t n c X Y ↔ (X+c ≤ Y ∧ ∃ h : ℤ,
    (low n t X ≤ h ∧ h ≤ high n t X) ∧ (low n t Y ≤ h+c ∧ h+c ≤ high n t Y)) := by
  rw [observed_iff ht]
  simp_rw [marginal ht]
  constructor
  · rintro ⟨w,h,hn,hc⟩
    have hn' : (n : ℤ) = w+c+h := by exact_mod_cast hn.symm
    simp only [counted,InCell] at hc
    refine ⟨hc.2.2.2.2, h,?_,?_⟩ <;> rw [hn'] <;> constructor
    · positivity
    · refine ⟨by omega,?_,?_⟩ <;> linarith only [hc.1,hc.2.1]
    · positivity
    · refine ⟨by omega,?_,?_⟩ <;> linarith only [hc.2.2.1,hc.2.2.2.1]
  · rintro ⟨hg,h,⟨hp,hn,hx,hx'⟩,⟨_,hn',hy,hy'⟩⟩
    let w : ℕ := (n-c-h : ℤ).toNat
    have hw : (w : ℤ) = n-c-h := Int.toNat_of_nonneg (by omega)
    have hh : (h.toNat : ℤ) = h := Int.toNat_of_nonneg hp
    refine ⟨w,h.toNat,by omega,?_⟩
    simp only [counted,InCell,hw,hh]
    refine ⟨?_,?_,?_,?_,hg⟩ <;> linarith only [hx,hx',hy,hy']

/-- 包含边界的封闭区间；附两张边际表非空这一输入核验。 -/
theorem sharpRange {t : ℤ} (ht : 2 ≤ t ∧ t ≤ 9) (n c : ℕ) (X Y : ℤ) :
    Observed t n c X Y ↔
    low n t X ≤ high n t X ∧ low n t Y ≤ high n t Y ∧
    max 0 (low n t Y - high n t X) ≤ (c : ℤ) ∧
    (c : ℤ) ≤ min (Y-X) (high n t Y - low n t X) := by
  rw [commonOld ht]
  constructor
  · rintro ⟨g,h,hx,hy⟩; omega
  · intro p; refine ⟨by omega,max (low n t X) (low n t Y-c),by omega,by omega⟩

/-- 每个合法整数总分均有一张静止的同股两期表。 -/
theorem diagonal {t : ℤ} (n : ℕ) (S : ℤ) (hS : n ≤ S ∧ S ≤ 9*n) :
    Observed t n 0 S S := by
  induction n generalizing S with
  | zero =>
    have : S = 0 := by omega
    subst S; exact ⟨[],by simp,rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    let v := max 1 (S-9*n)
    have hv : 1 ≤ v ∧ v ≤ 9 := by dsimp [v]; omega
    have hr : n ≤ S-v ∧ S-v ≤ 9*n := by dsimp [v]; omega
    obtain ⟨ps, hp, hn, h₀, h₁, hc⟩ := ih (S-v) hr
    have hr' : role t (v,v) ≠ .cross := by simp [role]; split <;> simp_all
    refine ⟨(v,v)::ps,?_,by simpa using hn,by simp [h₀],by simp [h₁],?_⟩
    · intro p h; rcases List.mem_cons.mp h with rfl|hm
      · exact ⟨hv.1,le_rfl,hv.2⟩
      · exact hp p hm
    · simp [hc,hr']

/-- 主定理：两组合法未舍入总分、同标签、逐股不降类。当且仅当 c 在这个整数区间内。 -/
theorem exactRange {t : ℤ} (ht : 2 ≤ t ∧ t ≤ 9) (n c : ℕ) (X Y : ℤ)
    (hx : n ≤ X ∧ X ≤ 9*n) (hy : n ≤ Y ∧ Y ≤ 9*n) :
    Observed t n c X Y ↔ max 0 (low n t Y-high n t X) ≤ (c : ℤ) ∧
       (c : ℤ) ≤ min (Y-X) (high n t Y-low n t X) := by
  have a := ((sharpRange ht n 0 X X).1 (diagonal n X hx)).1
  have b := ((sharpRange ht n 0 Y Y).1 (diagonal n Y hy)).1
  rw [sharpRange ht]; tauto

/-- 每一对有序、合法的整数总分，至少有一种同标签轨迹。 -/
theorem someCount (t : ℤ) (n : ℕ) (X Y : ℤ) (h : n ≤ X ∧ X ≤ Y ∧ Y ≤ 9*n) :
    ∃ c, Observed t n c X Y := by
  induction n generalizing X Y with
  | zero =>
    have hx : X = 0 := by omega
    have hy : Y = 0 := by omega
    subst X; subst Y; exact ⟨0,[],by simp,rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    let x := max 1 (X-9*n)
    let y := max 1 (Y-9*n)
    have hv : valid (x,y) := by simp only [valid,x,y]; omega
    have rem : n ≤ X-x ∧ X-x ≤ Y-y ∧ Y-y ≤ 9*n := by dsimp [x,y]; omega
    obtain ⟨c,ps,hp,hn,h₀,h₁,_⟩ := ih _ _ rem
    let qs : List Row := (x,y)::ps
    refine ⟨(qs.map (role t)).count .cross,qs,?_,by simpa [qs] using hn,
       by simp [qs,h₀],by simp [qs,h₁],rfl⟩
    intro p hh; rcases List.mem_cons.mp hh with rfl|hm; exact hv; exact hp _ hm

/-- 两个端点本身均可达到，而不是仅对已给轨迹成立的外包界。 -/
theorem bothEnds {t : ℤ} (ht : 2 ≤ t ∧ t ≤ 9) (n : ℕ) (X Y : ℤ)
    (h : n ≤ X ∧ X ≤ Y ∧ Y ≤ 9*n) :
    let lo := max 0 (low n t Y-high n t X)
    let hi := min (Y-X) (high n t Y-low n t X)
    lo ≤ hi ∧ Observed t n lo.toNat X Y ∧ Observed t n hi.toNat X Y := by
  have ir := fun c => exactRange ht n c X Y (by omega) (by omega)
  obtain ⟨c,hc⟩ := someCount t n X Y h
  obtain ⟨lc,cu⟩ := (ir c).1 hc
  refine ⟨by omega, (ir _).2 (by omega), (ir _).2 (by omega)⟩

end R2.Move
