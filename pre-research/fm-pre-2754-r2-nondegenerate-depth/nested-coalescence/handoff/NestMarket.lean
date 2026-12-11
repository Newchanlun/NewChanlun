import NestInput
import Mathlib.Data.Nat.Log
open R2.CanonDeep
namespace R2.Nested
/-- 每条首尾不同的父边作同一仿射替换；从第二笔起追加，缝处不重复价。 -/
def fillTail (a:ℚ) : List ℚ→List ℚ
| []=>[]
| b::bs=>refine a b ++ fillTail b bs
def fill : List ℚ→List ℚ
| []=>[]
| a::as=>a::fillTail a as

theorem fill_eq (q:List ℚ) : expand q=fill q := by
 cases q with
 | nil=>rfl
 | cons a as=>
   change a::(((a::as).zip as).flatMap _)=a::fillTail a as
   apply congrArg (List.cons a)
   induction as generalizing a with | nil=>rfl | cons b bs ih=>simp only [List.zip_cons_cons,List.flatMap_cons,fillTail,ih]

theorem fillMon {q r:List ℚ} (h:q<+:r): fill q <+: fill r:=by
 obtain ⟨tail,rfl⟩:=h
 cases q with
 | nil=>exact List.nil_prefix
 | cons a as=>
   apply (List.prefix_cons_inj a).mpr
   induction as generalizing a with
   | nil=>exact List.nil_prefix
   | cons b bs ih=>
     obtain ⟨t,et⟩:=ih b
     refine ⟨t,?_⟩
     change (refine a b ++ fillTail b bs) ++ t=refine a b ++ fillTail b (bs ++ tail)
     rw [List.append_assoc,et];rfl

def iterateFill : Nat→List ℚ→List ℚ
| 0,q=>q
| n+1,q=>iterateFill n (fill q)
theorem iterMon (d:Nat) {q r:List ℚ} (h:q<+:r):iterateFill d q <+:iterateFill d r:=by
 induction d generalizing q r with | zero=>exact h | succ n ih=>exact ih (fillMon h)
def amplitude (d:Nat):ℚ:=(31/4)^d
def history (d:Nat):=iterateFill d [100,100+amplitude d]

theorem nestedHist (d:Nat) : history d <+: history (d+1):=by
 apply iterMon
 let amp:=amplitude (d+1)
 change [100,100+amplitude d] <+: 100::fillTail 100 [100+amp]
 have r:100+((100+amp)-100)*8/62=100+amplitude d:=by dsimp [amp,amplitude];rw [pow_succ];ring
 change [100,100+amplitude d] <+: 100::(100+((100+amp)-100)*8/62)::_
 rw [r];exact List.prefix_append _ _
theorem histMon {d e:Nat} (h:d≤e) : history d <+: history e :=by
 induction h with | refl=>rfl | step h ih=>exact ih.trans (nestedHist _)

theorem sizeTail (a:ℚ) (q:List ℚ) : (fillTail a q).length=21*q.length:=by
 induction q generalizing a with
 | nil=>rfl
 | cons b bs ih=>simp [fillTail,refine,ih,shape,Nat.mul_add]
theorem pointCount (d:Nat) (q:List ℚ) (n:Nat) (h:q.length=n+1) : (iterateFill d q).length=21^d*n+1:=by
 induction d generalizing q n with
 | zero=>simp [iterateFill,h]
 | succ d ih=>
   cases q with
   | nil=>simp at h
   | cons a as=>
     have l:as.length=n:=by simpa using h
     have m:(fill (a::as)).length=21*n+1:=by simp [fill,sizeTail,l]
     rw [iterateFill,ih _ _ m,pow_succ];ring
theorem histLen (d:Nat) : (history d).length=21^d+1:=by simpa [history] using pointCount d [100,100+amplitude d] 1 rfl

/-- 取足以覆盖第 i 笔的对数深度，不展开第 i 级指数长的路径。 -/
def depthFor (i:Nat) := Nat.log 21 i + 1
def theTick (i:Nat) := ((history (depthFor i))[i]?).getD 100
theorem marketConsistent (d:Nat) : vlist (21^d+1) theTick=history d := by
 apply List.ext_getElem (by simp [histLen])
 intro i hi hi'
 have fit:i<(history (depthFor i)).length:=by
   have small:=Nat.lt_pow_succ_log_self (b:=21) (by decide) i
   rw [histLen]; unfold depthFor;omega
 simp only [vl_get,theTick,List.getElem?_eq_getElem fit,Option.getD_some]
 rcases Nat.le_total (depthFor i) d with le|le
 · exact (histMon le).getElem fit
 · exact ((histMon le).getElem hi').symm
#print axioms fill_eq
#print axioms nestedHist
#print axioms marketConsistent
end R2.Nested
