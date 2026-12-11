import Decision

set_option linter.unusedSimpArgs false

namespace QCert
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
variable {I P : Type} [LinearOrder P]

inductive Side | lo | hi deriving DecidableEq, Repr
inductive Test | lt | le deriving DecidableEq, Repr
structure Query (I : Type) where
  side : Side
  op : Test
  lhs : I
  rhs : I
  deriving DecidableEq, Repr

def price (t : I → Bar P) (s : Side) (i : I) := match s with
  | .lo => (t i).lo | .hi => (t i).hi

def oracle (t : I → Bar P) (q : Query I) : Bool := match q.op with
  | .lt => decide (price t q.side q.lhs < price t q.side q.rhs)
  | .le => decide (price t q.side q.lhs ≤ price t q.side q.rhs)

abbrev C (I A : Type) := Prog (Query I) A
def cmp (s : Side) (op : Test) (i j : I) : C I Bool := Prog.read ⟨s,op,i,j⟩

/-- 闭窗、两端来源拍和用于重读报价的键。通常 I = Fin n，也可直接使用时间键。 -/
structure Key (I : Type) where
  span : Span
  lowAt : Nat
  highAt : Nat
  lo : I
  hi : I
  deriving DecidableEq

def singleton (i : Nat) (j : I) : Key I := ⟨⟨i,i,le_rfl⟩,i,i,j,j⟩

/-- 短路顺序仅属于证书程序；等价依据是纯函数的谓词，而非机器指令轨迹。 -/
def containsQ (a b : Key I) : C I Bool := do
  if ← cmp .lo .le a.lo b.lo then cmp .hi .le b.hi a.hi else pure false

def inclusionQ (a b : Key I) : C I Bool := do
  if ← containsQ a b then pure true else containsQ b a

def mergeQ (d : Dir) (a b : Key I) : C I (Key I) := do
  let l ← match d with
    | .up => cmp .lo .lt a.lo b.lo | .down => cmp .lo .lt b.lo a.lo
  let h ← match d with
    | .up => cmp .hi .lt a.hi b.hi | .down => cmp .hi .lt b.hi a.hi
  pure ⟨a.span.join b.span, if l then b.lowAt else a.lowAt, if h then b.highAt else a.highAt,
    if l then b.lo else a.lo, if h then b.hi else a.hi⟩

def normLoop (i : Nat) (d : Dir) (rev : List (Key I)) (a : Key I) :
    List I → C I (List (Key I))
  | [] => pure (a::rev).reverse
  | j::js => do
    let b := singleton i j
    if ← inclusionQ a b then
      let m ← mergeQ d a b
      normLoop (i+1) d rev m js
    else
      let rise ← cmp .hi .lt a.hi b.hi
      normLoop (i+1) (if rise then .up else .down) (a::rev) b js

def normQ (p : InitIncludePolicy) : List I → C I (List (Key I))
  | [] => pure []
  | j::js => normLoop 1 p.initial [] (singleton 0 j) js

/-- 输出的每一字段须与原实现相合；两端价格通过原始键回读。 -/
structure Fits (t : I → Bar P) (a : Key I) (b : MergedBar P) : Prop where
  span : a.span = b.source
  lowAt : a.lowAt = b.lowAt
  highAt : a.highAt = b.highAt
  lo : (t a.lo).lo = b.range.lo
  hi : (t a.hi).hi = b.range.hi

theorem fit_singleton (t : I → Bar P) (i : Nat) (j : I) :
    Fits t (singleton i j) (.singleton (t j) i) := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem contains_correct {t : I → Bar P} {a b : Key I} {x y : MergedBar P}
    (ha : Fits t a x) (hb : Fits t b y) :
    Prog.run (oracle t) (containsQ a b) = decide (x.range.contains y.range) := by
  simp [containsQ,cmp,oracle,price,ha.lo,hb.lo,ha.hi,hb.hi,Bar.contains]
  split <;> simp_all [oracle,price,ha.hi,hb.hi]

theorem inclusion_correct {t : I → Bar P} {a b : Key I} {x y : MergedBar P}
    (ha : Fits t a x) (hb : Fits t b y) :
    Prog.run (oracle t) (inclusionQ a b) = decide (hasInclusion x.range y.range) := by
  simp only [inclusionQ,Prog.run_bind,contains_correct ha hb,decide_eq_true_eq]
  by_cases h : x.range.contains y.range
  · rw [ite_eq_left h, Prog.run_pure]; exact (decide_eq_true (Or.inl h)).symm
  · rw [ite_eq_right h,contains_correct hb ha]; simp only [hasInclusion,h,false_or]

theorem merge_correct {t : I → Bar P} {a b : Key I} {x y : MergedBar P}
    (d : Dir) (ha : Fits t a x) (hb : Fits t b y) :
    Fits t (Prog.run (oracle t) (mergeQ d a b)) (mergePair d x y) := by
  cases d <;> simp [mergeQ,cmp,oracle,price,ha.lo,hb.lo,ha.hi,hb.hi,mergePair]
  all_goals
    constructor
    · rw [ha.span,hb.span]
    · simp [ha.lowAt,hb.lowAt]
    · simp [ha.highAt,hb.highAt]
    · dsimp; split <;> simp_all [ha.lo,hb.lo,max_eq_left,max_eq_right,min_eq_left,min_eq_right,le_of_lt]
    · dsimp; split <;> simp_all [ha.hi,hb.hi,max_eq_left,max_eq_right,min_eq_left,min_eq_right,le_of_lt]

private theorem snoc_fits {α β : Type} {r : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ r xs ys) {a b} (hab : r a b) : List.Forall₂ r (xs ++ [a]) (ys ++ [b]) := by
  induction h with
  | nil => exact .cons hab .nil
  | cons h _ ih => exact .cons h ih

private theorem reverse_fits {α β : Type} {r : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ r xs ys) : List.Forall₂ r xs.reverse ys.reverse := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => simpa using snoc_fits ih h

theorem loop_correct (t : I → Bar P) (js : List I) (i : Nat) (d : Dir)
    (rev : List (Key I)) (rs : List (MergedBar P)) (a : Key I) (x : MergedBar P)
    (hr : List.Forall₂ (Fits t) rev rs) (ha : Fits t a x) :
    List.Forall₂ (Fits t) (Prog.run (oracle t) (normLoop i d rev a js))
      (klineNormalize.loop i d rs x (js.map t)) := by
  induction js generalizing i d rev rs a x with
  | nil => exact reverse_fits (List.Forall₂.cons ha hr)
  | cons j js ih =>
    have hb := fit_singleton t i j
    have inc := inclusion_correct ha hb
    simp only [normLoop, Prog.run_bind, inc, decide_eq_true_eq, List.map_cons,klineNormalize.loop]
    by_cases h : hasInclusion x.range (t j)
    · simpa [MergedBar.singleton, h] using ih (i+1) d rev rs _ _ hr (merge_correct d ha hb)
    · simpa [cmp,oracle,price,singleton,MergedBar.singleton,h,ha.hi] using
        ih (i+1) (if x.range.hi < (t j).hi then .up else .down) (a::rev) (x::rs) _ _
          (.cons ha hr) hb

theorem normalize_correct (t : I → Bar P) (p : InitIncludePolicy) (js : List I) :
    List.Forall₂ (Fits t) (Prog.run (oracle t) (normQ p js))
      (klineNormalize p (js.map t)) := by
  cases js with
  | nil => exact .nil
  | cons j js => exact loop_correct _ _ _ _ _ _ _ _ .nil (fit_singleton t 0 j)

end QCert
