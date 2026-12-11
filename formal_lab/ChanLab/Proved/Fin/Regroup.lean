module

public import ChanLab.Proved.Fin.Regroup.Search

/-! 两拍正价、固定有效数量；可先点名，也可在看见编制后取名。逐边读实际子／父报价。 -/

@[expose] public section

namespace ChanLab.Fin.Regroup
variable {I K : Type} [LinearOrder I] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- 取实际分割中含此股的孩子；覆盖性给存在，不交性给唯一。 -/
def Split.child {S : Finset I} (p : Split S) {i : I} (hi : i∈S) : {C // C∈p.parts ∧ i∈C} :=
  let cs := p.parts.filter (i∈·)
  have ne : cs.Nonempty := by
    obtain ⟨B,hB,ib⟩ := p.cover hi
    exact ⟨B,Finset.mem_filter.mpr ⟨hB,ib⟩⟩
  let b := firstPart cs ne
  ⟨b.val,Finset.mem_filter.mp b.property⟩

structure Hop (I : Type) where
  parent : Finset I
  child : Finset I
  nonempty : child.Nonempty
  proper : child ⊂ parent

/-- 从根到名字 i 的所有父子边，顺序与树一致；单叶返回空列。 -/
def Tree.chain (i : I) : {S : Finset I} → Tree S → i∈S → List (Hop I)
  | _, .leaf _, _ => []
  | S, .node p kids, hi =>
    let c := p.child hi
    ⟨S,c.val,p.alive c.property.1,p.proper c.property.1⟩ :: chain i (kids c.val c.property.1) c.property.2

theorem Tree.chain_iff (ok : Finset I → Finset I → Prop) (i : I) {S : Finset I} (t : Tree S) (hi : i∈S) :
    t.route ok i ↔ ∀ e∈t.chain i hi, ok e.parent e.child := by
  induction t with
  | leaf j => simp [Tree.route,Tree.chain,Finset.mem_singleton.mp hi]
  | @node S p kids ih =>
    let c := p.child hi
    change (∃ B, ∃ h : B∈p.parts, i∈B ∧ ok S B ∧ _) ↔
      ∀ e∈(⟨S,c.val,p.alive c.property.1,p.proper c.property.1⟩ : Hop I) :: _, _
    simp only [List.forall_mem_cons]
    constructor
    · rintro ⟨B,hB,ib,gain,more⟩
      obtain rfl := p.unique hB c.property.1 ib c.property.2
      exact ⟨gain,(ih _ _ c.property.2).mp more⟩
    · rintro ⟨gain,more⟩
      exact ⟨_,c.property.1,c.property.2,gain,(ih _ _ c.property.2).mpr more⟩

structure EdgeQuotes (I K : Type) where
  parent : Finset I
  child : Finset I
  parentStart : K
  parentFinish : K
  childStart : K
  childFinish : K

def EdgeQuotes.atStart (q : EdgeQuotes I K) := q.childStart / q.parentStart
def EdgeQuotes.atFinish (q : EdgeQuotes I K) := q.childFinish / q.parentFinish

/-- 每组除数在两拍固定，组间可不同；除数为一时直接用期初、期末金额。 -/
def Hop.read (e : Hop I) (m : Market I K) (d : Finset I → K) : EdgeQuotes I K :=
  ⟨e.parent,e.child,m.mass e.parent / d e.parent,m.value e.parent / d e.parent,
    m.mass e.child / d e.child,m.value e.child / d e.child⟩

omit [LinearOrder I] in
theorem Hop.quotes_iff (e : Hop I) (m : Market I K) (d : Finset I → K) (hd : ∀ s, 0 < d s) (k : Mode) :
    cmp k (e.read m d).atStart (e.read m d).atFinish ↔ edge m k e.parent e.child := by
  have hp := e.nonempty.mono e.proper.le
  have pv : 0 < m.value e.parent := Finset.sum_pos (fun j _ => mul_pos (m.hu j) (m.hf j)) hp
  have h := Market.quoteEdge (b₁ := m.value e.child / d e.child)
    (div_pos (m.massPos hp) (hd e.parent)) (div_pos pv (hd e.parent))
    (div_pos (m.massPos e.nonempty) (hd e.child))
  rw [m.divisor hp (hd e.parent),m.divisor e.nonempty (hd e.child)] at h
  cases k
  · exact h.1
  · exact h.2

def readEdges (m : Market I K) (d : Finset I → K) {S : Finset I} (t : Tree S) (i : I) (hi : i∈S) :=
  (t.chain i hi).map (fun e => e.read m d)

theorem readEdges_iff (m : Market I K) (d : Finset I → K) (hd : ∀ s, 0 < d s)
    (k : Mode) {S : Finset I} (t : Tree S) (i : I) (hi : i∈S) :
    path m k t i ↔ ∀ q∈readEdges m d t i hi, cmp k q.atStart q.atFinish := by
  rw [path,Tree.chain_iff _ _ t hi]
  simp only [readEdges,List.forall_mem_map]
  exact forall_congr' fun e => forall_congr' fun _ => (e.quotes_iff m d hd k).symm

/-- 取名和读边共用同一棵树；依名字的线性序返回首名，不比较最高涨幅。 -/
def readWinner? (m : Market I K) (d : Finset I → K) (k : Mode) {S : Finset I} (t : Tree S) :
    Option (I × List (EdgeQuotes I K)) :=
  match h : chooseOne m k t with
  | none => none
  | some i => some (i,readEdges m d t i (chosen m k t h).1)

theorem readWinner?_spec (m : Market I K) (d : Finset I → K) (hd : ∀ s, 0 < d s)
    (k : Mode) {S : Finset I} (t : Tree S) {i : I} {qs : List (EdgeQuotes I K)}
    (h : readWinner? m d k t = some (i,qs)) :
    chooseOne m k t = some i ∧ path m k t i ∧
      ∃ hi : i∈S, qs = readEdges m d t i hi ∧ ∀ q∈qs, cmp k q.atStart q.atFinish := by
  unfold readWinner? at h
  split at h
  · contradiction
  · rename_i j hj
    cases h
    have p := chosen m k t hj
    exact ⟨hj,p.2,p.1,rfl,(readEdges_iff m d hd k t _ p.1).mp p.2⟩

instance cmpDec (k : Mode) (a b : K) : Decidable (cmp k a b) := by
  cases k <;> dsimp [cmp] <;> infer_instance

/-- 对已点名的成分按同一严格／弱语义分别算“至少一种”和“每种编制”。 -/
def namedBounds (m : Market I K) (k : Mode) (S : Finset I) (i : I) (_hi : i∈S) : Bool × Bool :=
  (decide (S={i} ∨ cmp k (m.rate S) (m.gross i)),
   decide (∀ j∈S, j≠i → cmp k (m.gross j) (m.rate S)))

theorem namedBounds_spec (m : Market I K) (k : Mode) {S : Finset I} (i : I) (hi : i∈S) :
    ((namedBounds m k S i hi).1 = true ↔ ∃ t : Tree S, path m k t i) ∧
    ((namedBounds m k S i hi).2 = true ↔ ∀ t : Tree S, path m k t i) := by
  simp only [namedBounds,decide_eq_true_eq,existsIff m k hi,allIff m k hi,rivals,and_self,iff_self]

end ChanLab.Fin.Regroup
