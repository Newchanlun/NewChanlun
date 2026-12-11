import BoundConsumer
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Base Chan.Defs.Order Chan.Defs.Path Chan.Defs.Limits
open Chan.Proofs.CanonicalTower R2.CanonDeep R2.StreamDepth R2.Nested R2.ND
open R2.Delayed R2.Whole R2.WholeDeep R2.LivePair R2.AllDepth R2.Bounded
namespace Joint
abbrev Tape := Nat → ℚ
def base := Case92.two.tape
/-- q 为已收笔数，索引 q−1。第1105笔才分支，并在该笔结算。 -/
def spine (up : Bool) (j : Nat) : ℚ := if j<1104 then base j else if up then 145 else 139
inductive Stock | a | b | c | d deriving DecidableEq,Repr
inductive Sector | west | east deriving DecidableEq,Repr
def sector : Stock → Sector | .a | .b => .west | _ => .east
inductive Node | root | group (s : Sector) | single (name : Stock) deriving DecidableEq,Repr
def shift : Node → ℚ
| .root => 60 | .group .west => 20 | .group .east => 100
| .single .a => 0 | .single .b => 40 | .single .c => 80 | .single .d => 120
def leaf (up : Bool) (name : Stock) (j : Nat) := spine up j + shift (.single name)
def grp (up : Bool) (s : Sector) (j : Nat) : ℚ := match s with
  | .west => (leaf up .a j + leaf up .b j)/2
  | .east => (leaf up .c j + leaf up .d j)/2
def tape (up : Bool) : Node → Tape
| .single name => leaf up name | .group s => grp up s
| .root => fun j => (grp up .west j + grp up .east j)/2
theorem compilePrice (z : Bool) (a : Node) (j : Nat) : tape z a j = spine z j + shift a := by
  cases a with
  | root => simp [tape,grp,leaf,shift];ring
  | group s => cases s <;> simp [tape,grp,leaf,shift] <;> ring
  | single s => rfl

theorem positive (z : Bool) (a : Node) (j : Nat) : 0<tape z a j := by
  rw [compilePrice]
  have c : 0≤shift a := by cases a with
    | root => decide
    | group s => cases s <;> decide
    | single s => cases s <;> decide
  have b : 0 < base j := by
    obtain ⟨i,eq⟩:=Case92.deck101 j;change 0<Case92.two.tape j
    rw [eq]; positivity
  unfold spine;split <;> first | linarith | split <;> linarith

def move (c : ℚ) (e : R2.Bounded.Edges) : R2.Bounded.Edges := fun j => ((e j).1+c,(e j).2+c)
theorem moveLink (c : ℚ) {u v : R2.Bounded.Edges} (h : Link u v) : Link (move c u) (move c v) := by
  intro i;obtain ⟨f,hf,go⟩:=h i
  let g : OrderEmb ℚ ℚ := ⟨fun p=>f.apply p + c,fun a b=>(add_le_add_iff_right c).trans (f.le_iff a b)⟩
  exact ⟨g,fun j hj => by simp only [move,hf j hj];rfl,by simp only [move,go];rfl⟩

def sys (c : ℚ) : System 2 where
  layer k := move c (Case92.two.layer k)
  join0 := by intro i; change _+c=_+c; rw [Case92.two.join0 i]
  sign0 := signOfLink (moveLink c (Case92.two.cell 0 (by decide)))
  cell k hk := moveLink c (Case92.two.cell k hk)

theorem pre (z : Bool) (a : Node) (q : Nat) (hq : q≤1104) (j : Nat) (hj : j<q) :
    tape z a j=(sys (shift a)).tape j := by
  rw [compilePrice];simp only [spine,ite_eq_left (lt_of_lt_of_le hj hq)];rfl

def Saved (x : Tape) (q k i : Nat) : Prop := i<(readHistory (prefixOf x q) k).length
theorem saved_iff (z : Bool) (a : Node) {q k i : Nat} (hq : q≤1104) (hk : k<2) :
    Saved (tape z a) q k i ↔ deadline (k+1) (i+1) ≤ q := by
  have eq := causal q (pre z a q hq) k
  have he := (sys (shift a)).first q k i hk
  unfold Saved; rw [finiteBook] at he ⊢
  simpa only [R2.AllDepth.book,eq] using he

/-- 从当拍实际送达的 stage 取两本子账、同一父账和三道原始闭段坐标。 -/
def Source (x : Tape) (q k i l m r : Nat) : Prop :=
  Saved x q k i ∧ ∃ s,current x q k=some s ∧ OnBooks s k i ∧
    s.raw[21*i]?=some l ∧ s.raw[21*i+10]?=some m ∧ s.raw[21*i+21]?=some r

theorem source (z : Bool) (a : Node) {q k i : Nat} (hq : q≤1104) (hk : k<2)
    (h : Saved (tape z a) q k i) :
    Source (tape z a) q k i (21^k*(21*i)) (21^k*(21*i+10)) (21^k*(21*i+21)) := by
  let A:=sys (shift a)
  have hs := (A.first q k i hk).mpr ((saved_iff z a hq hk).mp h)
  obtain ⟨cur,book,l,m,r,_⟩:= A.rereads q k i hk hs
  have eq := causal q (pre z a q hq) k
  exact ⟨h,_,by simpa only [current,eq] using cur,book,l,m,r⟩

def ratio (z : Bool) (x y : Node) (j : Nat) := tape z x j / tape z y j
def rises (z : Bool) (x y : Node) (q : Nat) : Prop := ratio z x y (q-2)<ratio z x y (q-1)
def Eligible (z : Bool) (q : Nat) (s : Stock) :=
  let g := Node.group (sector s); let a := Node.single s
  2≤q ∧ Saved (tape z .root) q 1 1 ∧ Saved (tape z g) q 1 1 ∧
  Saved (tape z a) q 0 51 ∧ Saved (tape z a) q 1 1 ∧ rises z g .root q ∧ rises z a g q

theorem ticks : base 1102=136 ∧ base 1103=142 ∧ base 1104=139 := by decide +kernel

theorem address (z : Bool) (s : Stock) : Eligible z 1104 s ↔ s=.a := by
  simp only [Eligible,saved_iff z _ (by decide : 1104≤1104) (by decide : 1<2),
    saved_iff z _ (by decide : 1104≤1104) (by decide : 0<2)]
  cases s <;> norm_num [rises,ratio,compilePrice,sector,shift,spine,ticks.1,ticks.2.1,deadline]

theorem waiting (z : Bool) (s : Stock) : ¬Eligible z 1103 s := by
  intro h
  have ha: deadline 2 2 ≤ 1103 := (saved_iff z .root (by decide) (by decide)).mp h.2.1
  revert ha;decide +kernel

#print axioms address
#print axioms source
#print axioms waiting
end Joint
