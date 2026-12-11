import Mathlib.Order.MinMax
import Mathlib.Order.Bounds.Basic

/-! 成熟窗（已有两次反向确认）的未来实验。一个发布行的源拍记在两端；确认时刻由行在后缀中的位置给出。 -/
namespace Causal
inductive Dir where | up | down deriving DecidableEq, Repr
structure Mark (P : Type) where
  price : P
  tick : Nat
  deriving DecidableEq, Repr
structure State (P : Type) where
  d : Dir
  c : Mark P
  x : Mark P
  b : P
  k : P
  deriving DecidableEq, Repr
structure Row (P : Type) where
  d : Dir
  c : Mark P
  x : Mark P
  core : Option (P × P)
  deriving DecidableEq, Repr

variable {P : Type} [LinearOrder P]
def common (l u : P) := if l ≤ u then some (l,u) else none
def common3 (i j h : P × P) :=
  common (max (max i.1 j.1) h.1) (min (min i.2 j.2) h.2)

theorem triple_up (a b c x : P) :
    common3 (a,b) (c,b) (c,x) = common (max a c) (min b x) := by simp [common3]
theorem triple_down (a b c x : P) :
    common3 (b,a) (b,c) (x,c) = common (max b x) (min a c) := by simp [common3]

def row (s : State P) : Row P :=
  ⟨s.d,s.c,s.x,match s.d with
    | .up => common s.k (min s.b s.x.price)
    | .down => common (max s.b s.x.price) s.k⟩
def turn (s : State P) (z : Mark P) : State P :=
  match s.d with
  | .up => ⟨.down,s.x,z,s.c.price,min s.b s.x.price⟩
  | .down => ⟨.up,s.x,z,s.c.price,max s.b s.x.price⟩

def step (s : State P) (z : Mark P) : Option (Row P) × State P :=
  if z.price = s.x.price then (none,s) else
  if (match s.d with | .up => decide (s.x.price < z.price) | .down => decide (z.price < s.x.price)) then
    (none,{s with x := z})
  else (some (row s),turn s z)

def obs (n : Nat) (s : State P) : List P → List (Option (Row P))
  | [] => []
  | q::qs => let (ev,t) := step s ⟨q,n⟩; ev :: obs (n+1) t qs

def Good (s : State P) : Prop :=
  match s.d with | .up => s.k ≤ s.b | .down => s.b ≤ s.k

/-- 直接读最近两条已完成折线和当前折线的四个顶点；a、b 尚未合并。 -/
structure Corners (P : Type) where
  d : Dir
  a : Mark P
  b : Mark P
  c : Mark P
  x : Mark P

def pack (s : Corners P) : State P :=
  ⟨s.d,s.c,s.x,s.b.price,match s.d with
    | .up => max s.a.price s.c.price | .down => min s.a.price s.c.price⟩
/-- 三条真实非平单调片的时序约束（下行为镜像）。 -/
def Alternates (s : Corners P) : Prop :=
  match s.d with
  | .up => s.a.price < s.b.price ∧ s.c.price < s.b.price ∧ s.c.price < s.x.price
  | .down => s.b.price < s.a.price ∧ s.b.price < s.c.price ∧ s.x.price < s.c.price

theorem pack_good (s : Corners P) (h : Alternates s) : Good (pack s) := by
  cases s with
  | mk d a b c x =>
    cases d <;> simp only [Alternates,pack,Good] at *
    · exact max_le h.1.le h.2.1.le
    · exact le_min h.1.le h.2.1.le

def rawRow (s : Corners P) : Row P :=
  let a := s.a.price; let b := s.b.price; let c := s.c.price; let x := s.x.price
  ⟨s.d,s.c,s.x,match s.d with
    | .up => common3 (a,b) (c,b) (c,x)
    | .down => common3 (b,a) (b,c) (x,c)⟩
def rawStep (s : Corners P) (z : Mark P) : Option (Row P) × Corners P :=
  if z.price = s.x.price then (none,s) else
  if (match s.d with | .up => decide (s.x.price < z.price) | .down => decide (z.price < s.x.price)) then
    (none,{s with x := z})
  else (some (rawRow s),⟨match s.d with | .up => .down | .down => .up,s.b,s.c,s.x,z⟩)
def rawObs (n : Nat) (s : Corners P) : List P → List (Option (Row P))
  | [] => []
  | q::qs => let (ev,t) := rawStep s ⟨q,n⟩; ev :: rawObs (n+1) t qs

theorem one_step (s : Corners P) (z : Mark P) :
    step (pack s) z = ((rawStep s z).1,pack (rawStep s z).2) := by
  cases s with
  | mk d a b c x =>
    rcases lt_trichotomy z.price x.price with h|h|h <;> cases d <;>
      simp_all [pack,step,rawStep,row,turn,rawRow,triple_up,triple_down,
        ne_of_lt,ne_of_gt,not_lt_of_gt]

theorem packed_obs (n : Nat) (s : Corners P) (qs : List P) :
    obs n (pack s) qs = rawObs n s qs := by
  induction qs generalizing s n with
  | nil => rfl
  | cons q qs ih =>
    simp only [obs,rawObs,one_step]
    cases h : rawStep s ⟨q,n⟩ with
    | mk ev t => exact congrArg (ev :: ·) (ih _ _)

section
variable [NoMinOrder P] [NoMaxOrder P]

omit [NoMaxOrder P] in
private theorem below (p q : P) : ∃ z, z < p ∧ z < q := by
  obtain ⟨z,hz⟩ := exists_lt (min p q)
  exact ⟨z,lt_of_lt_of_le hz (min_le_left _ _),lt_of_lt_of_le hz (min_le_right _ _)⟩
omit [NoMinOrder P] in
private theorem above (p q : P) : ∃ z, p < z ∧ q < z := by
  obtain ⟨z,hz⟩ := exists_gt (max p q)
  exact ⟨z,lt_of_le_of_lt (le_max_left _ _) hz,lt_of_le_of_lt (le_max_right _ _) hz⟩

/-- 必要性只用至多两拍，且只能读在线发布行；不查询内部状态。 -/
theorem distinguish₂ (n : Nat) (s t : State P) (hs : Good s) (ht : Good t)
    (same : ∀ qs : List P, qs.length ≤ 2 → obs n s qs = obs n t qs) : s = t := by
  obtain ⟨d,c,x,b,k⟩ := s
  obtain ⟨e,f,y,g,l⟩ := t
  obtain ⟨low,lx,ly⟩ := below x.price y.price
  obtain ⟨hi,xh,yh⟩ := above x.price y.price
  cases d <;> cases e
  case up.down | down.up =>
    have h := same [low] (by simp)
    simp [obs,step,lx,ly,ne_of_lt lx,ne_of_lt ly,not_lt_of_gt lx,not_lt_of_gt ly] at h
  case up.up =>
    have h := same [low] (by simp)
    simp [obs,step,row,ne_of_lt lx,ne_of_lt ly,not_lt_of_gt lx,not_lt_of_gt ly] at h
    obtain ⟨rfl,rfl,_⟩ := h
    obtain ⟨z,hz⟩ := exists_gt (max x.price (max b g))
    have xz : x.price < z := lt_of_le_of_lt (le_max_left _ _) hz
    have bz : b ≤ z := ((le_max_left b g).trans (le_max_right _ _)).trans hz.le
    have gz : g ≤ z := ((le_max_right b g).trans (le_max_right _ _)).trans hz.le
    have hh := same [z,x.price] (by simp)
    simp [Good] at hs ht
    simp [obs,step,row,ne_of_lt xz,ne_of_gt xz,xz,not_lt_of_gt xz,common,
      min_eq_left bz,min_eq_left gz,hs,ht] at hh
    obtain ⟨rfl,rfl⟩ := hh; rfl
  case down.down =>
    have h := same [hi] (by simp)
    simp [obs,step,row,ne_of_gt xh,ne_of_gt yh,not_lt_of_gt xh,not_lt_of_gt yh] at h
    obtain ⟨rfl,rfl,_⟩ := h
    obtain ⟨z,hz⟩ := exists_lt (min x.price (min b g))
    have zx : z < x.price := lt_of_lt_of_le hz (min_le_left _ _)
    have zb : z ≤ b := hz.le.trans ((min_le_right _ _).trans (min_le_left b g))
    have zg : z ≤ g := hz.le.trans ((min_le_right _ _).trans (min_le_right b g))
    have hh := same [z,x.price] (by simp)
    simp [Good] at hs ht
    simp [obs,step,row,ne_of_lt zx,ne_of_gt zx,zx,not_lt_of_gt zx,common,
      max_eq_left zb,max_eq_left zg,hs,ht] at hh
    obtain ⟨rfl,rfl⟩ := hh; rfl

theorem behavior_iff (n : Nat) {s t : State P} (hs : Good s) (ht : Good t) :
    (∀ qs : List P, obs n s qs = obs n t qs) ↔ s = t := by
  constructor
  · intro h; exact distinguish₂ n s t hs ht (fun q _ => h q)
  · rintro rfl q; rfl
theorem raw_quotient (n : Nat) (s t : Corners P) (hs : Alternates s) (ht : Alternates t) :
    (∀ qs : List P, rawObs n s qs = rawObs n t qs) ↔ pack s = pack t := by
  simp only [← packed_obs]
  exact behavior_iff n (pack_good _ hs) (pack_good _ ht)
end
end Causal
#print axioms Causal.raw_quotient
