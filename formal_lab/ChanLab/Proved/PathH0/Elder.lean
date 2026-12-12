module

public import Mathlib.Data.List.Count
public import Mathlib.Order.MinMax

/-! 路径图的相邻边在两端较高值处出现。以最后出现的边为接缝，左右两侧先各留一个分量。 -/

@[expose] public section

namespace ChanLab.PathH0

/-- 叶按时间顺序排列。内部节点表示连接左右相邻子路径的那条边。 -/
inductive Tree (P : Type) where
  | pt (p : P)
  | link (l r : Tree P)

namespace Tree

variable {P : Type}

def path : Tree P → List P
  | .pt x => [x]
  | .link l r => l.path ++ r.path

def first : Tree P → P
  | .pt x => x
  | .link l _ => l.first

def last : Tree P → P
  | .pt x => x
  | .link _ r => r.last

theorem endpoints (t : Tree P) :
    t.path.head? = some t.first ∧ t.path.getLast? = some t.last := by
  induction t with
  | pt => simp [path, first, last]
  | link l r hl hr => simp [path, first, last, List.head?_append, List.getLast?_append, hl.1, hr.2]

variable [LinearOrder P]

def lo : Tree P → P
  | .pt x => x
  | .link l r => min l.lo r.lo

def hi : Tree P → P
  | .pt x => x
  | .link l r => max l.hi r.hi

theorem extrema (t : Tree P) :
    t.lo ∈ t.path ∧ t.hi ∈ t.path ∧ ∀ x ∈ t.path, t.lo ≤ x ∧ x ≤ t.hi := by
  induction t with
  | pt => simp [lo, hi, path]
  | link l r hl hr =>
    simp only [lo, hi, path, List.mem_append]
    refine ⟨?_, ?_, ?_⟩
    · rcases le_total l.lo r.lo with h | h
      · rw [min_eq_left h]; exact Or.inl hl.1
      · rw [min_eq_right h]; exact Or.inr hr.1
    · rcases le_total l.hi r.hi with h | h
      · rw [max_eq_right h]; exact Or.inr hr.2.1
      · rw [max_eq_left h]; exact Or.inl hl.2.1
    · rintro x (h|h)
      · obtain ⟨a,b⟩ := hl.2.2 x h
        exact ⟨(min_le_left _ _).trans a, b.trans (le_max_left _ _)⟩
      · obtain ⟨a,b⟩ := hr.2.2 x h
        exact ⟨(min_le_right _ _).trans a, b.trans (le_max_right _ _)⟩

/-- 每个接缝达到本段最高值，因此能在两侧内部合并之后处理，允许同高。 -/
def Valid : Tree P → Prop
  | .pt _ => True
  | .link l r => l.Valid ∧ r.Valid ∧ max l.hi r.hi = max l.last r.first

/-- 记录正长有限条。两半合并时较晚出生者死亡，较早者继续存活；最后的本质条不进入列表。 -/
def bars : Tree P → List (P × P)
  | .pt _ => []
  | .link l r =>
    let b := max l.lo r.lo
    let d := max l.hi r.hi
    (if b < d then [(b,d)] else []) ++ l.bars ++ r.bars

/-- 从右往左在笛卡尔树左脊插入。排序对象为边，不是极值点。 -/
def put (x : P) : Tree P → Tree P
  | .pt y => .link (.pt x) (.pt y)
  | .link l r => if max l.hi r.hi ≤ x then .link (.pt x) (.link l r) else .link (l.put x) r

theorem put_spec (x : P) (t : Tree P) (ht : t.Valid) :
    (t.put x).Valid ∧ (t.put x).path = x :: t.path ∧ (t.put x).first = x ∧
    (t.put x).last = t.last ∧ (t.put x).hi = max x t.hi := by
  induction t with
  | pt => simp [put, Valid, path, first, last, hi]
  | link l r hl _ =>
    obtain ⟨a,b,c⟩ := ht
    obtain ⟨hp,hw,ha,hf,hm⟩ := hl a
    rw [put]
    split
    · rename_i h
      have hx := ((l.extrema.2.2 l.first (List.mem_of_mem_head? (by simp [l.endpoints.1]))).2.trans
                    (le_max_left l.hi r.hi)).trans h
      have he : max l.last r.first ≤ x := c ▸ h
      simp [Valid, first, last, path, hi, a, b, c, max_eq_left hx, max_eq_left he]
    · rename_i h
      have d : max (max x l.hi) r.hi = max l.hi r.hi := by
        rw [max_assoc, max_eq_right (le_of_not_ge h)]
      simp only [Valid, first, last, path, hi, hp, b, ha, hf, hw, hm, List.cons_append,
                 d, c, true_and, and_true]
      rw [max_eq_right (c ▸ le_of_not_ge h : x ≤ max l.last r.first)]

/-- 首点与任意尾列确定一棵有效树。调用方无需先删去同价点。 -/
def build : P → List P → Tree P
  | x, [] => .pt x
  | x, y::ys => (build y ys).put x

theorem spans (x : P) (xs : List P) :
    (build x xs).Valid ∧ (build x xs).path = x :: xs := by
  induction xs generalizing x with
  | nil => simp [build, Valid, path]
  | cons y ys ih =>
    obtain ⟨h,e⟩ := ih y
    have a := put_spec x _ h
    exact ⟨a.1, a.2.1.trans (by rw [e])⟩

end Tree
end ChanLab.PathH0
