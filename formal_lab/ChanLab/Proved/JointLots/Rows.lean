module

public import ChanLab.Proved.JointLots.Ten

/-! 一重对应一行。即使手型和目标相同，拆回原表时也须分别交足。 -/

@[expose] public section

namespace ChanLab.JointLots.Ten

inductive Size
  | one | two | three | four
  deriving DecidableEq

open Size

def size : Size → Nat
  | one => 1
  | two => 2
  | three => 3
  | four => 4

/-- 一重用手型和目标手数表示，矩阵存股数。 -/
abbrev Order := Size × Nat

def Row (width : Nat) (r : Order) (xs : List Nat) : Prop :=
  xs.length = width ∧ xs.sum = size r.1 * r.2 ∧ ∀ x ∈ xs, size r.1 ∣ x

def usage (mat : List (List Nat)) (j : Nat) : Nat :=
  (mat.map fun xs => xs.getD j 0).sum

/-- 逐重合手、逐重目标精确、逐拍共同服从实供。 -/
def Realizes (rs : List Order) (ss : List Nat) (mat : List (List Nat)) : Prop :=
  List.Forall₂ (Row ss.length) rs mat ∧ ∀ j, usage mat j ≤ ss.getD j 0

theorem prefix_bound {m : Nat} {r : Order} {xs} (h : Row m r xs) (t : Nat) :
    (xs.take t).sum ≤ size r.1 * r.2 := by
  have z := h.2.1
  rw [← List.take_append_drop t xs, List.sum_append] at z
  omega

/-- 取走一重，沿每一拍留下准确余量。 -/
private inductive Draw (k : Size) : List Nat → Nat → List Nat → List Nat → Prop where
  | nil : Draw k [] 0 [] []
  | cons {s t n x ss xs ts} (eq : size k * x + t = s) (tail : Draw k ss n xs ts) :
      Draw k (s::ss) (x+n) (size k * x::xs) (t::ts)

private theorem see {k ss n xs ts} (h : Draw k ss n xs ts) :
    Row ss.length (k,n) xs ∧ ts.length = ss.length ∧
    ∀ j, xs.getD j 0 + ts.getD j 0 = ss.getD j 0 := by
  induction h with
  | nil => simp [Row,List.getD]
  | @cons s t n x ss xs ts eq _ ih =>
    refine ⟨⟨by simp [ih.1.1],?_,?_⟩,by simp [ih.2.1],?_⟩
    · simp only [List.sum_cons, ih.1.2.1,Nat.mul_add]
    · simp only [List.forall_mem_cons]
      exact ⟨⟨x,rfl⟩,ih.1.2.2⟩
    · rintro (_|j)
      · exact eq
      · simpa only [List.getD_cons_succ] using ih.2.2 j

private theorem draw_row {k ss n xs} (h : Row ss.length (k,n) xs)
    (bound : ∀ j, xs.getD j 0 ≤ ss.getD j 0) : ∃ ts, Draw k ss n xs ts := by
  have pos : 0 < size k := by cases k <;> decide
  induction ss generalizing xs n with
  | nil =>
    have hx : xs = [] := List.eq_nil_of_length_eq_zero h.1
    subst xs
    have hn : n = 0 := Nat.eq_of_mul_eq_mul_left pos (by simpa using h.2.1.symm)
    subst n
    exact ⟨[],.nil⟩
  | cons s ss ih =>
    cases xs with
    | nil => simp [Row] at h
    | cons v xs =>
      obtain ⟨hl,he,hd⟩ := h
      simp only [List.length_cons,Nat.succ.injEq,List.sum_cons,List.forall_mem_cons] at hl he hd
      obtain ⟨x,rfl⟩ := hd.1
      have h0 : size k * x ≤ s := bound 0
      have xn : x ≤ n := Nat.le_of_mul_le_mul_left (by omega) pos
      obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le xn
      rw [Nat.mul_add] at he
      obtain ⟨ts,tail⟩ := ih (n:=w) (xs:=xs)
        ⟨hl,Nat.add_left_cancel he,hd.2⟩ (fun j => by simpa using bound (j+1))
      exact ⟨(s-size k*x)::ts,.cons (Nat.add_sub_of_le h0) tail⟩

/-- 给定一行的手型和手数，只在查询该手型时计入。 -/
def oneRow (k : Size) (n : Nat) (i : Size) := if k = i then n else 0

/-- 把同手型的目标按手数相加。合并只用于计分。 -/
def demand : List Order → Size → Nat
  | [], _ => 0
  | (k,n)::rs, i => oneRow k n i + demand rs i

private def pick (k : Size) (a b c d : Nat) : Nat :=
  match k with
  | one => a
  | two => b
  | three => c
  | four => d

private theorem reserve {k : Size} {ss : List Nat} {a b c d n : Nat}
    (h : Pack ss a b c d) (hn : n ≤ pick k a b c d) :
    ∃ xs ts, Draw k ss n xs ts ∧ Pack ts
      (a-oneRow k n one) (b-oneRow k n two) (c-oneRow k n three) (d-oneRow k n four) := by
  induction h generalizing n with
  | nil =>
    have hz : n = 0 := by cases k <;> simpa [pick] using hn
    subst n
    exact ⟨[],[],.nil,by simp; exact .nil⟩
  | @add ss a b c d s x y z w fit _ ih =>
    let m := min n (pick k x y z w)
    have hm : m ≤ n := Nat.min_le_left _ _
    have hv : m ≤ pick k x y z w := Nat.min_le_right _ _
    have enough : n-m ≤ pick k a b c d := by
      unfold m
      cases k <;> simp only [pick] at hn ⊢ <;> omega
    obtain ⟨xs,ts,r,tail⟩ := ih enough
    have cap : size k*m + (x-oneRow k m one) + 2*(y-oneRow k m two) +
        3*(z-oneRow k m three) + 4*(w-oneRow k m four) ≤ s := by
      cases k <;> simp [size,pick,oneRow] at hv ⊢ <;> omega
    refine ⟨size k*m::xs, (s-size k*m)::ts,?_,?_⟩
    · have row := Draw.cons (t:=s-size k*m) (x:=m) (s:=s) (Nat.add_sub_of_le (by omega)) r
      rw [Nat.add_sub_of_le hm] at row
      exact row
    · have pack := Pack.add (x:=x-oneRow k m one) (y:=y-oneRow k m two)
        (z:=z-oneRow k m three) (w:=w-oneRow k m four) (s:=s-size k*m) (by omega) tail
      cases k <;> simp [pick,oneRow] at hv enough pack ⊢
      all_goals convert pack using 1; omega

private theorem restore {k ss n xs ts a b c d} (row : Draw k ss n xs ts)
    (h : Pack ts a b c d) :
    Pack ss (oneRow k n one+a) (oneRow k n two+b)
            (oneRow k n three+c) (oneRow k n four+d) := by
  induction row generalizing a b c d with
  | nil => simpa [oneRow] using h
  | @cons s t n m ss xs ts eq _ ih =>
    cases h with
    | @add _ a b c d _ x y z w fit tail =>
      have pack := Pack.add (s:=s) (x:=oneRow k m one+x) (y:=oneRow k m two+y)
        (z:=oneRow k m three+z) (w:=oneRow k m four+w)
        (by cases k <;> simp [oneRow,size] at eq ⊢ <;> omega) (ih tail)
      cases k <;> simpa [oneRow,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using pack

/-- 各行可用全部拍，故按手型汇总不改变矩阵是否存在。 -/
theorem grouped (rs : List Order) (ss : List Nat) :
    (∃ mat, Realizes rs ss mat) ↔
    Pack ss (demand rs one) (demand rs two) (demand rs three) (demand rs four) := by
  induction rs generalizing ss with
  | nil =>
    constructor
    · intro h
      clear h
      change Pack ss 0 0 0 0
      induction ss with
      | nil => exact .nil
      | cons s ss ih =>
        exact Pack.add (x:=0) (y:=0) (z:=0) (w:=0) (by omega) ih
    · intro _
      exact ⟨[],.nil,fun j => Nat.zero_le _⟩
  | cons r rs ih =>
    obtain ⟨k,n⟩ := r
    simp only [demand]
    constructor
    · rintro ⟨mat,rows,bound⟩
      cases rows with
      | @cons _ xs _ mat row rest =>
        simp only [usage,List.map_cons,List.sum_cons] at bound
        obtain ⟨ts,h⟩ := draw_row row (fun j => by specialize bound j; omega)
        obtain ⟨_,hl,eq⟩ := see h
        apply restore h
        apply (ih ts).mp
        refine ⟨mat,hl.symm ▸ rest,?_⟩
        intro j
        unfold usage
        specialize eq j
        specialize bound j
        omega
    · intro h
      have supply : n ≤ pick k (oneRow k n one + demand rs one)
          (oneRow k n two + demand rs two) (oneRow k n three + demand rs three)
          (oneRow k n four + demand rs four) := by cases k <;> simp [pick,oneRow]
      obtain ⟨xs,ts,chosen,p⟩ := reserve h supply
      simp only [Nat.add_sub_cancel_left] at p
      obtain ⟨mat,rows,bound⟩ := (ih ts).mpr p
      obtain ⟨row,hl,eq⟩ := see chosen
      refine ⟨xs::mat,.cons row (hl ▸ rows),?_⟩
      intro j
      rw [← eq j]
      exact Nat.add_le_add_left (bound j) _

/-- 计分时可合并同手型。存在量词只取一次，见证仍逐重、逐拍以股记账。 -/
theorem matrix_iff (rs : List Order) (ss : List Nat) :
    (∃ mat, Realizes rs ss mat) ↔
    Fits ss (demand rs one) (demand rs two) (demand rs three) (demand rs four) :=
  (grouped rs ss).trans (exact_ten ss _ _ _ _)

end ChanLab.JointLots.Ten
