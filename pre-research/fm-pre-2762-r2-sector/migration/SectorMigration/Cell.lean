import Mathlib.Tactic

namespace R2.Move
/-- 两次观察的整数分数，受两轴区间和斜向增长条件约束。 -/
structure Cell where
  lo₀ : ℤ
  hi₀ : ℤ
  lo₁ : ℤ
  hi₁ : ℤ
  gap : ℤ
  deriving DecidableEq

def InCell (a : Cell) (x y : ℤ) : Prop :=
  a.lo₀ ≤ x ∧ x ≤ a.hi₀ ∧ a.lo₁ ≤ y ∧ y ≤ a.hi₁ ∧ x + a.gap ≤ y

def Tight (a : Cell) : Prop :=
  a.lo₀ + a.gap ≤ a.lo₁ ∧ a.lo₁ ≤ a.hi₀ + a.gap ∧ a.hi₀ + a.gap ≤ a.hi₁

def plus (a b : Cell) : Cell :=
  ⟨a.lo₀+b.lo₀, a.hi₀+b.hi₀, a.lo₁+b.lo₁, a.hi₁+b.hi₁, a.gap+b.gap⟩

theorem tightPlus {a b : Cell} (ha : Tight a) (hb : Tight b) : Tight (plus a b) := by
  simp only [Tight, plus] at *; omega

/-- 给第一格分配一对整数，将两个总分的余量留给第二格。 -/
def first (a b : Cell) (X Y : ℤ) : ℤ × ℤ :=
  let x := max (max a.lo₀ (X-b.hi₀)) (a.lo₁+X+b.gap-Y)
  (x,max (max a.lo₁ (Y-b.hi₁)) (x+a.gap))

theorem first_ok {a b : Cell} (ha : Tight a) (hb : Tight b) {X Y : ℤ}
    (h : InCell (plus a b) X Y) :
    let p := first a b X Y
    InCell a p.1 p.2 ∧ InCell b (X-p.1) (Y-p.2) := by
  simp only [Tight] at ha hb
  simp only [InCell, plus] at h
  simp only [first,InCell]
  omega

/-- 整数格的和不留空洞；两个坐标始终对应同一只股票。 -/
theorem splitCell {a b : Cell} (ha : Tight a) (hb : Tight b) (X Y : ℤ) :
    InCell (plus a b) X Y ↔ ∃ x y : ℤ, InCell a x y ∧ InCell b (X-x) (Y-y) := by
  constructor
  · exact fun h => ⟨_,_,first_ok ha hb h⟩
  · simp only [InCell, plus]; rintro ⟨x,y,h⟩; omega

inductive Role where | weak | cross | strong deriving DecidableEq, Repr
abbrev Row := ℤ × ℤ

def valid (p : Row) : Prop := 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 9

def role (t : ℤ) (p : Row) : Role :=
  if t ≤ p.1 then .strong else if t ≤ p.2 then .cross else .weak

def slot (t : ℤ) : Role → Cell
  | .weak => ⟨1,t-1,1,t-1,0⟩
  | .cross => ⟨1,t-1,t,9,1⟩
  | .strong => ⟨t,9,t,9,0⟩

theorem slotTight {t : ℤ} (ht : 2 ≤ t ∧ t ≤ 9) (r : Role) : Tight (slot t r) := by
  cases r <;> simp [slot,Tight] <;> omega

theorem slotSpec {t : ℤ} (ht : 2 ≤ t ∧ t ≤ 9) (p : Row) (r : Role) :
    InCell (slot t r) p.1 p.2 ↔ valid p ∧ role t p = r := by
  cases r <;> simp only [valid,role,slot,InCell]
  all_goals split_ifs <;> simp <;> omega

def total (t : ℤ) : List Role → Cell
  | [] => ⟨0,0,0,0,0⟩
  | r::rs => plus (slot t r) (total t rs)

theorem totalTight {t : ℤ} (ht : 2 ≤ t ∧ t ≤ 9) (rs : List Role) : Tight (total t rs) := by
  induction rs with
  | nil => norm_num [Tight,total]
  | cons r rs ih => exact tightPlus (slotTight ht r) ih

def history (t : ℤ) (rs : List Role) (X Y : ℤ) : Prop :=
  ∃ ps : List Row, (∀ p ∈ ps, valid p) ∧ ps.map (role t) = rs ∧
       (ps.map Prod.fst).sum = X ∧ (ps.map Prod.snd).sum = Y

theorem history_iff {t : ℤ} (ht : 2 ≤ t ∧ t ≤ 9) (rs : List Role) (X Y : ℤ) :
    history t rs X Y ↔ InCell (total t rs) X Y := by
  induction rs generalizing X Y with
  | nil =>
    constructor
    · rintro ⟨ps,_,hm,hx,hy⟩
      have ep : ps = [] := by simpa using hm
      subst ps; simp at hx hy; subst X; subst Y
      norm_num [total,InCell]
    · simp only [total,InCell] at *
      intro h
      have : X = 0 := by omega
      have : Y = 0 := by omega
      exact ⟨[],by simp, rfl,by simp_all,by simp_all⟩
  | cons r rs ih =>
    rw [total, splitCell (slotTight ht r) (totalTight ht rs)]
    constructor
    · rintro ⟨ps,hv,hm,hx,hy⟩
      cases ps with
      | nil => simp at hm
      | cons p ps =>
        simp only [List.map_cons, List.cons.injEq] at hm
        simp only [List.map_cons, List.sum_cons] at hx hy
        refine ⟨p.1,p.2,(slotSpec ht p r).2 ⟨hv p (by simp), hm.1⟩,(ih _ _).1 ?_⟩
        exact ⟨ps,fun q hq => hv q (by simp [hq]),hm.2,by omega,by omega⟩
    · rintro ⟨x,y,hxy,hrem⟩
      obtain ⟨ps,hv,hm,hx,hy⟩ := (ih _ _).2 hrem
      obtain ⟨hp,hr⟩ := (slotSpec ht (x,y) r).1 hxy
      refine ⟨(x,y)::ps,?_,by simp [hm,hr],by simp [hx],by simp [hy]⟩
      intro p h; rcases List.mem_cons.mp h with rfl|h; exact hp; exact hv _ h

/-- 前后均弱、新跨阈值、前后均强的只数。 -/
def counted (t W C H : ℤ) : Cell :=
  ⟨W+C+H*t,(W+C)*(t-1)+H*9,W+(C+H)*t,W*(t-1)+(C+H)*9,C⟩

theorem total_counted (t : ℤ) (rs : List Role) :
    total t rs = counted t (rs.count .weak) (rs.count .cross) (rs.count .strong) := by
  induction rs with
  | nil => simp [total,counted]
  | cons r rs ih =>
    cases r <;> simp [total, plus, ih, counted,slot] <;> ring_nf <;> trivial

theorem partition (rs : List Role) :
    rs.count .weak + rs.count .cross + rs.count .strong = rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih => cases r <;> simp <;> omega

/-- 外部读到两个未舍入总分；每个位置是同一只股票的两次读数。 -/
def Observed (t : ℤ) (n c : ℕ) (X Y : ℤ) : Prop :=
  ∃ ps : List Row, (∀ p ∈ ps, valid p) ∧ ps.length = n ∧
    (ps.map Prod.fst).sum = X ∧ (ps.map Prod.snd).sum = Y ∧ (ps.map (role t)).count .cross = c

theorem observed_iff {t : ℤ} (ht : 2 ≤ t ∧ t ≤ 9) (n c : ℕ) (X Y : ℤ) :
 Observed t n c X Y ↔ ∃ w h : ℕ, w + c + h = n ∧ InCell (counted t w c h) X Y := by
  constructor
  · rintro ⟨ps,hv,hl,hx,hy,hc⟩
    let rs := ps.map (role t)
    have p := partition rs
    have H := (history_iff ht rs X Y).1 ⟨ps,hv,rfl,hx,hy⟩
    rw [total_counted] at H
    change rs.count .cross = c at hc
    refine ⟨rs.count .weak,rs.count .strong,?_,by simpa [hc] using H⟩
    simpa [rs,hc,hl] using p
  · rintro ⟨w,h,hn,ha⟩
    let rs := List.replicate w Role.weak ++ List.replicate c Role.cross ++ List.replicate h Role.strong
    have tEq : total t rs = counted t w c h := by
      rw [total_counted]; simp [rs,List.count_replicate,BEq.beq]
    obtain ⟨ps,hv,hm,hx,hy⟩ := (history_iff ht rs X Y).2 (tEq ▸ ha)
    have l := congrArg List.length hm; simp [rs] at l
    exact ⟨ps,hv,by omega,hx,hy,by rw [hm]; simp [rs,List.count_replicate,BEq.beq]⟩

end R2.Move
