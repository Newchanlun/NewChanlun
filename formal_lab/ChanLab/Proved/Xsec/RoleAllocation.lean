module

public import ChanLab.Proved.Xsec.ClassEvents
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # 从两期总分按指定角色构造逐股配对

同一张角色表同时约束两期：新晋一股至少净增一分。
roleAllocation 给出可行判据及分配算法的正确性；整行换名不影响可行性。
-/

namespace ChanLab.Xsec.SectorMigration

@[expose] public section

inductive Role where | weak | cross | strong deriving DecidableEq

def role (t : ℤ) (p : Row) : Role :=
  if t ≤ p.1 then .strong else if t ≤ p.2 then .cross else .weak

/-- 依名册顺序指定角色：旧强、新晋、持续弱。每一行都是同一股票的两个类别。 -/
def Matches (t X Y : ℤ) (rs : List Role) (ps : List Row) : Prop :=
  (∀ p ∈ ps, valid p) ∧ ps.map (role t) = rs ∧
  (ps.map Prod.fst).sum = X ∧ (ps.map Prod.snd).sum = Y

def history (t : ℤ) (rs : List Role) (X Y : ℤ) : Prop :=
  ∃ ps, Matches t X Y rs ps

/-- w、c、h 分别为持续弱、新晋、旧强的只数。前两对界约束总分，末条约束净增。 -/
def roleTotals (t w c h X Y : ℤ) : Prop :=
  w+c+h*t ≤ X ∧ X ≤ (w+c)*(t-1)+h*9 ∧ w+(c+h)*t ≤ Y ∧ Y ≤ w*(t-1)+(c+h)*9 ∧ X+c ≤ Y

/-- 两期总分的矩形界，加上新分与旧分之差的下界。 -/
structure Cell where
  lo₀ : ℤ
  hi₀ : ℤ
  lo₁ : ℤ
  hi₁ : ℤ
  gap : ℤ

private def InCell (a : Cell) (x y : ℤ) : Prop :=
  a.lo₀ ≤ x ∧ x ≤ a.hi₀ ∧ a.lo₁ ≤ y ∧ y ≤ a.hi₁ ∧ x + a.gap ≤ y

private def Tight (a : Cell) : Prop :=
  a.lo₀ + a.gap ≤ a.lo₁ ∧ a.lo₁ ≤ a.hi₀ + a.gap ∧ a.hi₀ + a.gap ≤ a.hi₁

private def plus (a b : Cell) : Cell :=
  ⟨a.lo₀+b.lo₀, a.hi₀+b.hi₀, a.lo₁+b.lo₁, a.hi₁+b.hi₁, a.gap+b.gap⟩

/-- 把两个总分拆给首组和余组时，首组可取这一行。 -/
def first (a b : Cell) (X Y : ℤ) : ℤ × ℤ :=
  let x := max (max a.lo₀ (X-b.hi₀)) (a.lo₁+X+b.gap-Y)
  (x,max (max a.lo₁ (Y-b.hi₁)) (x+a.gap))

private def slot (t : ℤ) : Role → Cell
  | .weak => ⟨1,t-1,1,t-1,0⟩
  | .cross => ⟨1,t-1,t,9,1⟩
  | .strong => ⟨t,9,t,9,0⟩

private def total (t : ℤ) : List Role → Cell
  | [] => ⟨0,0,0,0,0⟩
  | r::rs => plus (slot t r) (total t rs)

/-- 三类角色的只数给出两期总分的五个边界值。 -/
def counted (t W C H : ℤ) : Cell :=
  ⟨W+C+H*t,(W+C)*(t-1)+H*9,W+(C+H)*t,W*(t-1)+(C+H)*9,C⟩

/-- 由给定名册的角色计数得到其总分域。 -/
def rosterCell (t : ℤ) (rs : List Role) : Cell :=
  counted t (rs.count .weak) (rs.count .cross) (rs.count .strong)

/-- 依给定角色顺序分配整数总分；可行性与正确性见 roleAllocation。 -/
def assignRoles (t : ℤ) : List Role → ℤ → ℤ → List Row
  | [], _, _ => []
  | r::rs, X, Y =>
    let p := first (rosterCell t [r]) (rosterCell t rs) X Y
    p::assignRoles t rs (X-p.1) (Y-p.2)

/-- 给定角色表的五个不等式既必要又充分；满足时可直接取 assignRoles 的配对表。 -/
theorem roleAllocation {t : ℤ} (ht : 2 ≤ t ∧ t ≤ 9) (rs : List Role) (X Y : ℤ) :
    let ok := roleTotals t (rs.count .weak) (rs.count .cross) (rs.count .strong) X Y
    (history t rs X Y ↔ ok) ∧ (ok → Matches t X Y rs (assignRoles t rs X Y)) := by
  have tightPlus {a b : Cell} (ha : Tight a) (hb : Tight b) : Tight (plus a b) := by
    simp only [Tight, plus] at *; omega
  have first_ok {a b : Cell} (ha : Tight a) (hb : Tight b) {X Y : ℤ}
      (h : InCell (plus a b) X Y) :
      let p := first a b X Y
      InCell a p.1 p.2 ∧ InCell b (X-p.1) (Y-p.2) := by
    simp only [Tight] at ha hb
    simp only [InCell, plus] at h
    simp only [first,InCell]
    omega
  have slotTight {t : ℤ} (ht : 2 ≤ t ∧ t ≤ 9) (r : Role) : Tight (slot t r) := by
    cases r <;> simp [slot,Tight] <;> omega
  have slotSpec {t : ℤ} (ht : 2 ≤ t ∧ t ≤ 9) (p : Row) (r : Role) :
      InCell (slot t r) p.1 p.2 ↔ valid p ∧ role t p = r := by
    cases r <;> simp only [valid,role,slot,InCell]
    all_goals split_ifs <;> simp <;> omega
  have totalTight {t : ℤ} (ht : 2 ≤ t ∧ t ≤ 9) (rs : List Role) : Tight (total t rs) := by
    induction rs with
    | nil => norm_num [Tight,total]
    | cons r rs ih => exact tightPlus (slotTight ht r) ih
  have total_counted (t : ℤ) (rs : List Role) :
      total t rs = counted t (rs.count .weak) (rs.count .cross) (rs.count .strong) := by
    induction rs with
    | nil => simp [total,counted]
    | cons r rs ih =>
      cases r <;> simp [total, plus, ih, counted,slot] <;> ring_nf <;> trivial
  -- 必要性只逐行相加；反方向稍后直接交付 assignRoles 算出的表。
  have required (rs : List Role) (X Y : ℤ) : history t rs X Y → InCell (total t rs) X Y := by
    induction rs generalizing X Y with
    | nil =>
      rintro ⟨ps,_,hm,hx,hy⟩
      have ep : ps = [] := by simpa using hm
      subst ps; simp at hx hy; subst X; subst Y
      norm_num [total,InCell]
    | cons r rs ih =>
      rintro ⟨rows,hv,hm,hx,hy⟩
      cases rows with
      | nil => simp at hm
      | cons p ps =>
        simp only [List.map_cons, List.cons.injEq] at hm
        simp only [List.map_cons, List.sum_cons] at hx hy
        have hp := (slotSpec ht p r).2 ⟨hv p (by simp),hm.1⟩
        have tail := ih (X-p.1) (Y-p.2) ⟨ps,fun q h => hv q (by simp [h]),hm.2,by omega,by omega⟩
        simp only [total,plus,InCell] at hp tail ⊢
        omega
  have step (t : ℤ) (r : Role) (rs : List Role) (X Y : ℤ) :
      assignRoles t (r::rs) X Y =
        let p := first (slot t r) (total t rs) X Y
        p :: assignRoles t rs (X-p.1) (Y-p.2) := by
    have h : rosterCell t [r] = slot t r := by cases r <;> simp [rosterCell,counted,slot]
    rw [assignRoles,h,total_counted]; rfl
  have build_ok {t : ℤ} (ht : 2 ≤ t ∧ t ≤ 9) (rs : List Role) (X Y : ℤ)
      (h : InCell (total t rs) X Y) :
      let ps := assignRoles t rs X Y
      (∀ p ∈ ps, valid p) ∧ ps.map (role t) = rs ∧
        (ps.map Prod.fst).sum = X ∧ (ps.map Prod.snd).sum = Y := by
    induction rs generalizing X Y with
    | nil =>
      simp [total, InCell] at h; simp [assignRoles]; omega
    | cons r rs ih =>
      let p := first (slot t r) (total t rs) X Y
      obtain ⟨a,b⟩ := first_ok (slotTight ht r) (totalTight ht rs) h
      obtain ⟨vp,rp⟩ := (slotSpec ht p r).1 a
      obtain ⟨w,m,s₀,s₁⟩ := ih _ _ b
      rw [step]
      change (∀ q ∈ p::assignRoles t rs (X-p.1) (Y-p.2), valid q) ∧ _ ∧ _ ∧ _
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro q hb; rcases List.mem_cons.mp hb with rfl|hq; exact vp; exact w _ hq
      · simpa only [List.map_cons, List.cons.injEq] using And.intro rp m
      · simp only [List.map_cons,List.sum_cons]; change p.1+_ = X; rw [s₀]; dsimp [p]; omega
      · simp only [List.map_cons,List.sum_cons]; change p.2+_ = Y; rw [s₁]; dsimp [p]; omega
  have eqv : InCell (total t rs) X Y ↔ roleTotals t (rs.count .weak) (rs.count .cross) (rs.count .strong) X Y := by
    rw [total_counted]; rfl
  have buildTable := fun h => build_ok ht rs X Y (eqv.mpr h)
  exact ⟨⟨fun h => eqv.mp (required rs X Y h),fun h => ⟨_,buildTable h⟩⟩,buildTable⟩

theorem anyLabelling {t X Y : ℤ} (ht : 2 ≤ t ∧ t ≤ 9) {r₁ r₂ : List Role}
    (p : r₁.Perm r₂) : history t r₁ X Y ↔ history t r₂ X Y := by
  rw [(roleAllocation ht r₁ X Y).1, (roleAllocation ht r₂ X Y).1]
  simp only [p.count_eq]

end

end ChanLab.Xsec.SectorMigration
