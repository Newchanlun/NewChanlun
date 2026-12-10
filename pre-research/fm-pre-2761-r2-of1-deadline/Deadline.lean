import Spliced

open Chan.Defs Chan.Defs.Limits R2.CanonDeep R2.StreamDepth R2.UniversalStream
open FinOF1.Quote FinOF1.Spliced Scratch.WF1M9RevLive
namespace FinOF1
set_option linter.unusedSimpArgs false
def delayed (m H : Nat) : InfPath ℚ := fun i =>
  if i < m+2 then x i else if i < m+3+H then q m H (i-(m+1)) else x (i-H)
abbrev row (k:Nat) (s:InfPath ℚ) (n:Nat) := reader.val.confirmedOn k (prefixOf s n)
def nextId (k j:Nat) := ((idAt k j).first,(idAt k j).stop)

theorem prefix_eq (m H:Nat) : prefixOf (delayed m H) (m+2)=lead m := by
  change vlist _ _=vlist _ _
  apply List.ext_getElem (by simp);intro i hi _
  simp only [vl_len] at hi;simp [delayed,hi]

theorem fullPrefix (m H r:Nat) : prefixOf (delayed m H) (m+3+H+r)=slow m H r := by
  change vlist _ _=_
  rw [vlAdd (m+3+H) r,show m+3+H=(m+2)+(H+1) by omega,vlAdd (m+2) (H+1)]
  change (prefixOf (delayed m H) (m+2) ++ _) ++ _=_
  rw [prefix_eq]
  unfold slow
  congr 2
  · apply List.ext_getElem (by simp [fill]);intro j hj _
    simp only [vl_len] at hj
    simp [fill,delayed,show ¬m+2+j<m+2 by omega,show m+2+j<m+3+H by omega,
      show m+2+j-(m+1)=j+1 by omega]
  · funext j
    simp [rest,delayed,show ¬m+2+(H+1)+j<m+2 by omega,show ¬m+2+(H+1)+j<m+3+H by omega,
      show m+2+(H+1)+j-H=m+3+j by omega]

theorem after (m H k n:Nat) (hn:m+3+H≤n) :
   row k (delayed m H) n = row k x (n-H) := by
  let r:=n-(m+3+H)
  have e:n=m+3+H+r:=by dsimp [r];omega
  change reader.val.confirmedOn k (prefixOf _ n)=_
  rw [e,fullPrefix,actual,show m+3+H+r-H=m+3+r by omega]
theorem xChanges (i:Nat):x i≠x (i+1) := by
  have he: (edge 0 i).2 = (edge 0 (i+1)).1 := (seam 0 (i+2) i (by omega)).1
  change (edge 0 i).1 ≠ (edge 0 (i+1)).1
  rw [←he];exact strict 0 (i+1) i (by omega)
theorem noFlats (m H i:Nat) : delayed m H i ≠ delayed m H (i+1) := by
  have inj : Function.Injective (q m H) := (qStrict m H).elim StrictMono.injective StrictAnti.injective
  have atQ (j:Nat) (lo:m+1≤j) (hi:j≤m+2+H) : delayed m H j = q m H (j-(m+1)) := by
    by_cases eq:j=m+1
    · subst j;simp [delayed,q,curve0]
    · simp [delayed,show ¬j<m+2 by omega,show j<m+3+H by omega]
  by_cases hi:i<m+1
  · simpa [delayed,show i<m+2 by omega,show i+1<m+2 by omega] using xChanges i
  by_cases bound:i<m+2+H
  · rw [atQ i (by omega) (by omega),atQ (i+1) (by omega) (by omega)]
    exact fun h=> absurd (inj h) (by omega)
  by_cases endp:i=m+2+H
  · subst i
    rw [atQ _ (by omega) (by omega),show m+2+H-(m+1)=H+1 by omega]
    simp [delayed,q,curveEnd,show ¬m+2+H+1<m+2 by omega,show ¬m+2+H+1<m+3+H by omega,
       show m+2+H+1-H=m+2+1 by omega,xChanges]
  · simpa [delayed,show ¬i<m+2 by omega,show ¬i+1<m+2 by omega,
       show ¬i<m+3+H by omega,show ¬i+1<m+3+H by omega,show i+1-H=(i-H)+1 by omega] using xChanges (i-H)

theorem widthMin (k:Nat) : 9 ≤ width k := by
  induction k with | zero=>decide | succ k h=>rw [width_next];omega
theorem justAfter (k j:Nat) : row k x (clock k j+1)=ids k j := by
  rw [row,tableEveryPrefix];congr 1
  simp only [clock]; rw [show width k*j+2+1-2=width k*j+1 by omega]
  simp [Nat.mul_add_div (by have := width_pos k;omega : 0<width k),
    Nat.div_eq_of_lt (by have:=widthMin k;omega : 1<width k)]

def witness (k j H:Nat) := delayed (width k*j) H
theorem started (k j H:Nat) : prefixOf (witness k j H) (clock k j)=prefixOf x (clock k j) :=
  prefix_eq _ _
theorem fixedRow (k j H:Nat) (hj:0<j) :
    row k (witness k j H) (clock k j)=ids k j := by
  unfold row;rw [started];exact readsAt k j hj
theorem quiet (k j H h:Nat) (hj:0<j) (hh:h≤H) :
 row k (witness k j H) (clock k j+h)=ids k j := by
  let y:=witness k j H
  have hb : row k y (clock k j + H+1)=ids k j := by
    change row k (delayed (width k*j) H) _ = _
    rw [after _ _ _ _ (by unfold clock;omega),show clock k j+H+1-H=clock k j+1 by omega,justAfter]
  have lo:=pairsHistory (prefixMono y (by omega : clock k j≤clock k j+h)) k
  have hi:=pairsHistory (prefixMono y (by omega : clock k j+h≤clock k j+H+1)) k
  change row k y _ <+: row k y _ at lo hi
  rw [fixedRow k j H hj] at lo
  rw [hb] at hi
  exact hi.eq_of_length_le lo.length_le

theorem nextExactly (k j H n:Nat) :
 nextId k j ∈ row k (witness k j H) n ↔ clock k (j+1)+H≤n := by
  let m:=width k*j
  have clk : clock k (j+1)=m+width k+2 := by simp [m,clock,Nat.mul_add]
  have h9:=widthMin k
  change nextId k j ∈ row k (delayed m H) n ↔ _
  by_cases h:m+3+H≤n
  · rw [after _ _ _ _ h];unfold nextId
    rw [firstPublication];omega
  · have post := after m H k (m+3+H) (by omega)
    have he : m+3+H-H=m+3 := by omega
    rw [he] at post
    have sub := pairsHistory (prefixMono (delayed m H) (by omega : n≤m+3+H)) k
    change row k _ n <+: row k _ (m+3+H) at sub
    rw [post] at sub
    constructor
    · intro mem
      have seen := (firstPublication k j (m+3)).mp (sub.subset mem);omega
    · omega

theorem productive (m H l N:Nat) :
 ∃ n, N ≤ (row l (delayed m H) n).length := by
  let a:=max (m+3) (clock l (N+1))
  refine ⟨a+H,?_⟩
  rw [after _ _ _ _ (by dsimp [a];omega),Nat.add_sub_cancel]
  have hpre:=pairsHistory (prefixMono x (by dsimp [a];omega : clock l (N+1)≤a)) l
  change row l x _ <+: row l x _ at hpre
  have llen := hpre.length_le
  rw [row,readsAt l (N+1) (by omega),vl_len] at llen
  omega

/-- 固定第 j 个块刚刚首次发布的前缀后，才给出剩余逐笔预算 H；见证无限延拓在所有层仍有活性。 -/
theorem deadline (k j:Nat) (hj:0<j) :
 ∀ H, ∃ y:InfPath ℚ,
  prefixOf y (clock k j) = prefixOf x (clock k j) ∧
  row k y (clock k j) = ids k j ∧
  (∀ h≤H,row k y (clock k j+h)=ids k j) ∧
  (∀ n,nextId k j ∈ row k y n ↔ clock k (j+1)+H≤n) ∧
  (∀ i,y i ≠ y (i+1)) ∧ (∀ l N,∃ n,N≤(row l y n).length) := by
 intro H
 exact ⟨witness k j H,started _ _ _,fixedRow _ _ _ hj,fun h hh=>quiet k j H h hj hh,
    nextExactly k j H,noFlats _ _,productive _ _⟩
#print axioms deadline
end FinOF1
