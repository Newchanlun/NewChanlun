import SectorMigration.Range
import SectorMigration.Event

namespace R2.Move

/-- 按用户给的标签顺序造配对表。仅在总分可行时承诺读回结果。 -/
def build (t : ℤ) : List Role → ℤ → ℤ → List Row
  | [], _, _ => []
  | r::rs, X, Y =>
    let p := first (slot t r) (total t rs) X Y
    p::build t rs (X-p.1) (Y-p.2)

theorem build_ok {t : ℤ} (ht : 2 ≤ t ∧ t ≤ 9) (rs : List Role) (X Y : ℤ)
    (h : InCell (total t rs) X Y) :
    let ps := build t rs X Y
    (∀ p ∈ ps, valid p) ∧ ps.map (role t) = rs ∧
      (ps.map Prod.fst).sum = X ∧ (ps.map Prod.snd).sum = Y := by
  induction rs generalizing X Y with
  | nil =>
    simp [total, InCell] at h; simp [build]; omega
  | cons r rs ih =>
    let p := first (slot t r) (total t rs) X Y
    obtain ⟨a,b⟩ := first_ok (slotTight ht r) (totalTight ht rs) h
    obtain ⟨vp,rp⟩ := (slotSpec ht p r).1 a
    obtain ⟨w,m,s₀,s₁⟩ := ih _ _ b
    change (∀ q ∈ p::build t rs (X-p.1) (Y-p.2), valid q) ∧ _ ∧ _ ∧ _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro q hb; rcases List.mem_cons.mp hb with rfl|hq; exact vp; exact w _ hq
    · simpa only [build,List.map_cons, List.cons.injEq] using And.intro rp m
    · simp only [build,List.map_cons,List.sum_cons]; change p.1+_ = X; rw [s₀]; dsimp [p]; omega
    · simp only [build,List.map_cons,List.sum_cons]; change p.2+_ = Y; rw [s₁]; dsimp [p]; omega

/-- 只观察均值时，给出任一整数 c 的判定，以及造表时应选的旧强股数。 -/
def feasible (n c : ℕ) (t X Y : ℤ) : Bool :=
  decide (low n t X ≤ high n t X ∧ low n t Y ≤ high n t Y ∧
    max 0 (low n t Y-high n t X) ≤ (c:ℤ) ∧
    (c:ℤ) ≤ min (Y-X) (high n t Y-low n t X))

def rolesFor (n c : ℕ) (t X Y : ℤ) : List Role :=
  let h := (max (low n t X) (low n t Y-c)).toNat
  List.replicate (n-c-h) .weak ++ List.replicate c .cross ++ List.replicate h .strong

def witness (n c : ℕ) (t X Y : ℤ) : Option (List Row) :=
  if feasible n c t X Y then some (build t (rolesFor n c t X Y) X Y) else none

theorem feasible_iff {t : ℤ} (ht : 2 ≤ t ∧ t ≤ 9) (n c : ℕ) (X Y : ℤ) :
    feasible n c t X Y = true ↔ Observed t n c X Y := by
  simp only [feasible,decide_eq_true_eq]; exact (sharpRange ht n c X Y).symm

def Scored (n c : ℕ) (t X Y : ℤ) (ps : List Row) : Prop :=
  (∀ p ∈ ps, valid p) ∧ ps.length = n ∧ (ps.map Prod.fst).sum = X ∧
    (ps.map Prod.snd).sum = Y ∧ (ps.map (role t)).count .cross = c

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
    have rt : total t rs = counted t (n-c-H.toNat:ℕ) c H.toNat := by
      rw [total_counted]; simp [rs,rolesFor,H,List.count_replicate,BEq.beq]
    have hc : InCell (total t rs) X Y := by
      rw [rt]; simp only [counted,InCell,we,he]
      rcases mx with ⟨_,_,q₁,q₂⟩; rcases my with ⟨_,_,q₃,q₄⟩
      refine ⟨?_,?_,?_,?_,by omega⟩ <;> linarith only [q₁,q₂,q₃,q₄]
    obtain ⟨v,m,a,b⟩ := build_ok ht rs X Y hc
    have l := congrArg List.length m
    have lr : rs.length = n := by simp [rs,rolesFor]; dsimp [H] at *; omega
    refine ⟨v, by simpa [lr] using l, a,b,?_⟩
    change ((build t rs X Y).map (role t)).count .cross = c
    rw [m]; simp [rs,rolesFor,List.count_replicate,BEq.beq]
  next => contradiction

/-- 两时刻均读真实 grade 的抽象事件表，与同标识类别表的可达性完全相同。 -/
theorem sourceRange {t X Y : ℤ} {n c s a b : ℕ} (ht : 2 ≤ t ∧ t ≤ 9)
    (hs : s ≤ a) (ha : a < b) :
    (∃ hits, Scored n c t X Y (readings s a b hits)) ↔ feasible n c t X Y = true := by
  rw [feasible_iff ht]
  constructor
  · rintro ⟨hits,h⟩; exact ⟨_,h⟩
  · rintro ⟨ps,h⟩
    obtain ⟨hits,e⟩ := (realRows hs ha ps).2 h.1
    exact ⟨hits, e ▸ h⟩

end R2.Move
