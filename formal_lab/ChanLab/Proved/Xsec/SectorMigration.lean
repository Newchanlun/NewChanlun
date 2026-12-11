module

public import ChanLab.Proved.Xsec.RoleAllocation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # 两个板块均值能确定多少只新晋强股？

固定股票名单、窗口起点、攻克判据及门槛 2 ≤ t ≤ 9。非空名单的未舍入均值乘 N
才是这里的整数总分 X、Y。exactRange 是新晋只数的紧区间；sourceRange 把它接到
逐股攻克历史。witness 按给定只数造一张同股配对表。舍入后的均值须先还原所有兼容的
整数总分，再对有序、合法的总分对取并集。N = 0 时空表的计数有意义，均值没有定义。
只知两总分可将配对表整行换名；0 < c < N 可以改变新晋名单，c = 0 或 N 则名单唯一。
-/

namespace ChanLab.Xsec.SectorMigration

@[expose] public section

def Scored (n c : ℕ) (t X Y : ℤ) (ps : List Row) : Prop :=
  (∀ p ∈ ps, valid p) ∧ ps.length = n ∧ (ps.map Prod.fst).sum = X ∧
    (ps.map Prod.snd).sum = Y ∧ (ps.map (role t)).count .cross = c

def Observed (t : ℤ) (n c : ℕ) (X Y : ℤ) : Prop :=
  ∃ ps, Scored n c t X Y ps

/-- 单期强股数下界。对负分子做向下整除再取负，相当于向上取整。 -/
def low (n t S : ℤ) : ℤ := max 0 (-((n*(t-1)-S)/(10-t)))

/-- 单期强股数上界。 -/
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

/-- 同一旧强股数 h 必须同时适配两期边际，且每只新晋股至少贡献一分净增。 -/
theorem commonOld {t : ℤ} (ht : 2 ≤ t ∧ t ≤ 9) (n c : ℕ) (X Y : ℤ) :
    Observed t n c X Y ↔ (X+c ≤ Y ∧ ∃ h : ℤ,
    (low n t X ≤ h ∧ h ≤ high n t X) ∧ (low n t Y ≤ h+c ∧ h+c ≤ high n t Y)) := by
  have observed_iff {t : ℤ} (ht : 2 ≤ t ∧ t ≤ 9) (n c : ℕ) (X Y : ℤ) :
   Observed t n c X Y ↔ ∃ w h : ℕ, w + c + h = n ∧ roleTotals t w c h X Y := by
    have partition (rs : List Role) :
        rs.count .weak + rs.count .cross + rs.count .strong = rs.length := by
      induction rs with
      | nil => rfl
      | cons r rs ih => cases r <;> simp <;> omega
    constructor
    · rintro ⟨ps,hv,hl,hx,hy,hc⟩
      let rs := ps.map (role t)
      have p := partition rs
      have H := (roleAllocation ht rs X Y).1.mp ⟨ps,hv,rfl,hx,hy⟩
      change rs.count .cross = c at hc
      refine ⟨rs.count .weak,rs.count .strong,?_,by simpa [hc] using H⟩
      simpa [rs,hc,hl] using p
    · rintro ⟨w,h,hn,ha⟩
      let rs := List.replicate w Role.weak ++ List.replicate c Role.cross ++ List.replicate h Role.strong
      have he : roleTotals t (rs.count .weak) (rs.count .cross) (rs.count .strong) X Y := by
        simpa [rs,List.count_replicate,BEq.beq] using ha
      obtain ⟨ps,hv,hm,hx,hy⟩ := (roleAllocation ht rs X Y).1.mpr he
      have l := congrArg List.length hm; simp [rs] at l
      exact ⟨ps,hv,by omega,hx,hy,by rw [hm]; simp [rs,List.count_replicate,BEq.beq]⟩
  rw [observed_iff ht]
  simp_rw [marginal ht]
  constructor
  · rintro ⟨w,h,hn,hc⟩
    have hn' : (n : ℤ) = w+c+h := by exact_mod_cast hn.symm
    simp only [roleTotals] at hc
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
    simp only [roleTotals,hw,hh]
    refine ⟨?_,?_,?_,?_,hg⟩ <;> linarith only [hx,hx',hy,hy']

theorem sharpRange {t : ℤ} (ht : 2 ≤ t ∧ t ≤ 9) (n c : ℕ) (X Y : ℤ) :
    Observed t n c X Y ↔
    low n t X ≤ high n t X ∧ low n t Y ≤ high n t Y ∧
    max 0 (low n t Y - high n t X) ≤ (c : ℤ) ∧
    (c : ℤ) ≤ min (Y-X) (high n t Y - low n t X) := by
  rw [commonOld ht]
  constructor
  · rintro ⟨g,h,hx,hy⟩; omega
  · intro p; refine ⟨by omega,max (low n t X) (low n t Y-c),by omega,by omega⟩

theorem exactRange {t : ℤ} (ht : 2 ≤ t ∧ t ≤ 9) (n c : ℕ) (X Y : ℤ)
    (hx : n ≤ X ∧ X ≤ 9*n) (hy : n ≤ Y ∧ Y ≤ 9*n) :
    Observed t n c X Y ↔ max 0 (low n t Y-high n t X) ≤ (c : ℤ) ∧
       (c : ℤ) ≤ min (Y-X) (high n t Y-low n t X) := by
  have diagonal {t : ℤ} (n : ℕ) (S : ℤ) (hS : n ≤ S ∧ S ≤ 9*n) :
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
  have a := ((sharpRange ht n 0 X X).1 (diagonal n X hx)).1
  have b := ((sharpRange ht n 0 Y Y).1 (diagonal n Y hy)).1
  rw [sharpRange ht]; tauto

theorem bothEnds {t : ℤ} (ht : 2 ≤ t ∧ t ≤ 9) (n : ℕ) (X Y : ℤ)
    (h : n ≤ X ∧ X ≤ Y ∧ Y ≤ 9*n) :
    let lo := max 0 (low n t Y-high n t X)
    let hi := min (Y-X) (high n t Y-low n t X)
    lo ≤ hi ∧ Observed t n lo.toNat X Y ∧ Observed t n hi.toNat X Y := by
  have someCount (t : ℤ) (n : ℕ) (X Y : ℤ) (h : n ≤ X ∧ X ≤ Y ∧ Y ≤ 9*n) :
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
  have ir := fun c => exactRange ht n c X Y (by omega) (by omega)
  obtain ⟨c,hc⟩ := someCount t n X Y h
  obtain ⟨lc,cu⟩ := (ir c).1 hc
  refine ⟨by omega, (ir _).2 (by omega), (ir _).2 (by omega)⟩

def feasible (n c : ℕ) (t X Y : ℤ) : Bool :=
  decide (low n t X ≤ high n t X ∧ low n t Y ≤ high n t Y ∧
    max 0 (low n t Y-high n t X) ≤ (c:ℤ) ∧
    (c:ℤ) ≤ min (Y-X) (high n t Y-low n t X))

def rolesFor (n c : ℕ) (t X Y : ℤ) : List Role :=
  let h := (max (low n t X) (low n t Y-c)).toNat
  List.replicate (n-c-h) .weak ++ List.replicate c .cross ++ List.replicate h .strong

/-- 门槛须在 2…9；可行时返回同一名册逐行的旧、新类别，不可行时返回 none。 -/
def witness (n c : ℕ) (t X Y : ℤ) : Option (List Row) :=
  if feasible n c t X Y then some (assignRoles t (rolesFor n c t X Y) X Y) else none

theorem feasible_iff {t : ℤ} (ht : 2 ≤ t ∧ t ≤ 9) (n c : ℕ) (X Y : ℤ) :
    feasible n c t X Y = true ↔ Observed t n c X Y := by
  simp only [feasible,decide_eq_true_eq]; exact (sharpRange ht n c X Y).symm

theorem witness_ok {t X Y : ℤ} (ht : 2 ≤ t ∧ t ≤ 9) {n c : ℕ} {ps : List Row}
    (hp : witness n c t X Y = some ps) : Scored n c t X Y ps := by
  unfold witness at hp
  split at hp
  next h =>
    simp only [Option.some.injEq] at hp; subst ps
    let H := max (low n t X) (low n t Y-c)
    have tmp := h; simp only [feasible,decide_eq_true_eq] at tmp
    have mx := (marginal (n:=n) (S:=X) (h:=H) ht).1 (by dsimp [H]; omega)
    have my := (marginal (n:=n) (S:=Y) (h:=H+c) ht).1 (by dsimp [H]; omega)
    have he : (H.toNat:ℤ) = H := Int.toNat_of_nonneg mx.1
    have we : ((n-c-H.toNat:ℕ):ℤ) = n-c-H := by omega
    let rs := rolesFor n c t X Y
    have capacity : roleTotals t (n-c-H.toNat : ℕ) c H.toNat X Y := by
      simp only [roleTotals,we,he]
      rcases mx with ⟨_,_,q₁,q₂⟩; rcases my with ⟨_,_,q₃,q₄⟩
      refine ⟨?_,?_,?_,?_,by omega⟩ <;> linarith only [q₁,q₂,q₃,q₄]
    have hc : roleTotals t (rs.count .weak) (rs.count .cross) (rs.count .strong) X Y := by
      simpa [rs,rolesFor,H,List.count_replicate,BEq.beq] using capacity
    obtain ⟨v,m,a,b⟩ := (roleAllocation ht rs X Y).2 hc
    have l := congrArg List.length m
    have lr : rs.length = n := by simp [rs,rolesFor]; dsimp [H] at *; omega
    refine ⟨v, by simpa [lr] using l, a,b,?_⟩
    change ((assignRoles t rs X Y).map (role t)).count .cross = c
    rw [m]; simp [rs,rolesFor,List.count_replicate,BEq.beq]
  next => contradiction

theorem sourceRange {t X Y : ℤ} {n c s a b : ℕ} (ht : 2 ≤ t ∧ t ≤ 9)
    (hs : s ≤ a) (ha : a < b) :
    (∃ hits, Scored n c t X Y (readings s a b hits)) ↔ feasible n c t X Y = true := by
  rw [feasible_iff ht]
  constructor
  · rintro ⟨hits,h⟩; exact ⟨_,h⟩
  · rintro ⟨ps,h⟩
    obtain ⟨hits,e⟩ := (realRows hs ha ps).2 h.1
    exact ⟨hits, e ▸ h⟩

end

end ChanLab.Xsec.SectorMigration
