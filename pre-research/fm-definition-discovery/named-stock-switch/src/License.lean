import Independent
open Joint Chan.Defs.Limits R2.AllDepth
namespace Switch
-- 保留已审下支直到第1108笔；第1109笔四股各涨一元，再持平。逐级等权。
def quote (n : Node) (j : Nat) := tape false n j + (if j<1108 then 0 else 1)
def hist (q : Nat) : History := fun n=>prefixOf (quote n) q
theorem oldHist (q : Nat) (hq : q≤1108) : hist q=history false q := by
  funext n
  unfold hist history prefixOf;congr 1;funext j
  simp [quote,show j.val<1108 by omega]
theorem stillWeighted (j : Nat) :
    quote (.group .east) j=(quote (.single .c) j+quote (.single .d) j)/2 ∧
    quote (.group .west) j=(quote (.single .a) j+quote (.single .b) j)/2 ∧
    quote .root j=(quote (.group .west) j+quote (.group .east) j)/2 := by
  simp only [quote,compilePrice,shift];constructor
  · ring
  · constructor <;> ring
theorem previousPrice (n : Node) (q : Nat) : (hist (q+1) n).getLast?=some (quote n q) := by
  unfold hist prefixOf;rw [List.ofFn_succ'];simp

private theorem before (n : Node) (j : Nat) (h : j<1105) :
    tape false n j=(Joint.sys (shift n)).tape j := by
  by_cases lt : j<1104
  · exact pre false n 1104 le_rfl j lt
  · have eq:j=1104:=by omega
    subst j;rw [compilePrice];change (139:ℚ)+shift n=base 1104+shift n
    rw [ticks.2.2]

-- 逐格证两层整张原发布表相同，不只比较最后读到的块号。
theorem unchanged (n : Node) (k : Nat) (hk : k<2) :
    readHistory (hist 1105 n) k=readHistory (hist 1104 n) k := by
  have ar (q : Nat) (hq : q≤1105) :
      readHistory (hist q n) k=R2.LivePair.ids (count q (k+1)) := by
    rw [oldHist q (by omega)]
    change readHistory (prefixOf (tape false n) q) k=_
    have e := causal q (fun j hj => before n j (lt_of_lt_of_le hj hq)) k
    rw [finiteBook];change (run k _).saved=_
    rw [e];exact (finiteBook (Joint.sys (shift n)).tape q k).symm.trans ((Joint.sys (shift n)).actual q k hk)
  rw [ar 1105 (by decide),ar 1104 (by decide)]
  interval_cases k <;> rfl

theorem noOldLicense (s : Stock) : instructions (hist 1105) s=⟨none,none⟩ := by
  have drop : (hist 1105 (.single s)).dropLast=hist 1104 (.single s) := by
    rw [oldHist 1105 (by decide),oldHist 1104 (by decide),prev false _ 1104]
  have H (k i : Nat) (hk : k<2) : freshBlock (hist 1105 (.single s)) k i=false := by
    unfold freshBlock;rw [drop,unchanged _ k hk];simp
  simp [instructions,H 0 51 (by decide),H 1 1 (by decide)]

structure Permit where
  seen : Nat
  src : Stock
  dst : Stock
  deriving DecidableEq,Repr
-- 另约一个公开合同：发现唯一异名后可开一项持续委托，先完成旧义务，再实卖实买。
-- 此处只准许换股，不假定后续会成交；原双发布许可仍按原合同读。
def mandate (old : Stock) (h : History) : Option Permit :=
  match paths h with
  | [s] => if old=s then none else some ⟨(h .root).length,old,s⟩
  | _ => none
theorem lenH (q : Nat) (n : Node) : (hist q n).length=q := by simp [hist,prefixOf]
theorem getH (q : Nat) (n : Node) (j : Nat) (hj : j<q) : (hist q n)[j]! = quote n j := by
  simp [hist,prefixOf,getElem!_pos,hj]
theorem mandateAt (q : Nat) (s t : Stock) (p : paths (hist q)=[t]) (ne : s≠t) :
    mandate s (hist q)=some ⟨q,s,t⟩ := by simp [mandate,p,ne,lenH]
def ad : Permit := ⟨1105,.a,.d⟩
def da : Permit := ⟨1109,.d,.a⟩
theorem firstPermit : paths (hist 1105)=[.d] ∧ mandate .a (hist 1105)=some ad := by
  have path : paths (hist 1105)=[.d] := (oldHist 1105 (by decide)) ▸ nextPaths false
  exact ⟨path,mandateAt _ _ _ path (by decide)⟩

private theorem kept (n : Node) {k i : Nat} (h : Saved (tape false n) 1104 k i) {q : Nat} (le : 1104≤q) :
    i<(readHistory (hist q n) k).length := by
  have p : Saved (quote n) 1104 k i := by
    change i<(readHistory (hist 1104 n) k).length
    rw [oldHist 1104 (by decide)];exact h
  exact accrued _ le p
private theorem at9 (s : Stock) : EligibleH (hist 1109) s ↔ s=.a := by
  have lo (n : Node) := kept n (levelsArrive false n).2.2 (q:=1109) (by decide)
  have hi (n : Node) := kept n (levelsArrive false n).1.2 (q:=1109) (by decide)
  simp only [EligibleH,lenH,hi,lo,true_and,show 2≤1109 by decide,
    getH 1109 _ 1107 (by decide),getH 1109 _ 1108 (by decide)]
  cases s <;> norm_num [quote,compilePrice,spine,shift,sector]
theorem secondPermit : paths (hist 1109)=[.a] ∧ mandate .d (hist 1109)=some da := by
  have p : paths (hist 1109)=[.a] := by simp [paths,at9]
  exact ⟨p,mandateAt _ _ _ p (by decide)⟩

#print axioms unchanged
#print axioms noOldLicense
#print axioms secondPermit
end Switch
