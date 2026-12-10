import Binary
import Mathlib.Data.Nat.ModEq
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec Chan.Proofs.KlineBasics Chan.Proofs.PenInvariantsBase
namespace R2.Binary
abbrev adj (a b:K):Prop:=a.range.strictUp b.range ∨ a.range.strictDown b.range
theorem nextBit (a b:K) (h:adj a b):a.range.lo.val+b.range.lo.val=1 ∧ a.range.hi=a.range.lo ∧ b.range.hi=b.range.lo:=by
 rcases h with u|v
 · obtain ⟨a0,a1,b0,b1⟩:=strictRise u;simp [a0,a1,b0,b1]
 · obtain ⟨b0,b1,a0,a1⟩:=strictRise v;simp [a0,a1,b0,b1]
theorem sharp (a b c:K) (ab:adj a b) (bc:adj b c):
 classifyTriple a.range b.range c.range=some .top ∨ classifyTriple a.range b.range c.range=some .bottom:=by
 rcases ab with ab|ab <;> rcases bc with bc|bc
 · obtain ⟨_,_,l,_⟩:=strictRise ab;obtain ⟨h,_,_,_⟩:=strictRise bc;simp_all
 · have no:¬b.range.strictUp c.range:=fun z=>lt_asymm bc.1 z.1
   exact Or.inl (by unfold classifyTriple;rw [ite_eq_left ab,ite_eq_right no,ite_eq_left bc])
 · have no:¬a.range.strictUp b.range:=fun z=>lt_asymm ab.1 z.1
   have no':¬b.range.strictDown c.range:=fun z=>lt_asymm bc.1 z.1
   exact Or.inr (by unfold classifyTriple;rw [ite_eq_right no,ite_eq_left ab,ite_eq_right no',ite_eq_left bc])
 · obtain ⟨h,_,_,_⟩:=strictRise ab;obtain ⟨_,_,l,_⟩:=strictRise bc;simp_all
theorem indices (i:Nat) (xs:List K) (ch:xs.IsChain adj):
 (scanFractalsFrom i xs).map LocalFractal.first=List.range' i (xs.length-2):=by
 match xs with
 | [] | [_] | [_,_]=>rfl
 | a::b::c::t=>
   have ⟨ab,rest⟩:=List.isChain_cons_cons.mp ch
   have ⟨bc,_⟩:=List.isChain_cons_cons.mp rest
   rw [scanHead, List.map_append,indices (i+1) _ rest]
   have sh:=sharp a b c ab bc
   simp only [window3,scanFractalsFrom,List.length_cons]
   split <;> simp_all <;> rfl
termination_by xs.length
theorem values (a:K) (t:List K) (ch:(a::t).IsChain adj) (i:Nat) (hi:i<(a::t).length):
 ((a::t)[i]).range.lo.val=(a.range.lo.val+i)%2:=by
 induction i with
 | zero=>simp [Nat.mod_eq_of_lt a.range.lo.isLt]
 | succ j ih=>
   have prev:=ih (by omega)
   have e:=List.isChain_iff_getElem.mp ch j hi
   have z:=(nextBit _ _ e).1
   omega
theorem parity (xs:List K) (ch:xs.IsChain adj) (a b:Fr) (ma:a∈scanLocalFractals xs) (mb:b∈scanLocalFractals xs):
 a.kind=b.kind ↔ a.first%2=b.first%2:=by
 cases xs with
 | nil=>simp [scanLocalFractals,scanFractalsFrom] at ma
 | cons x t=>
   have ga:=List.getElem?_eq_some_iff.mp (scanLocalFractals_bars_getElem? _ ma).2.1
   have gb:=List.getElem?_eq_some_iff.mp (scanLocalFractals_bars_getElem? _ mb).2.1
   have a' :=values x t ch a.center ga.1;rw [ga.2,(rigid a).1] at a'
   have b' :=values x t ch b.center gb.1;rw [gb.2,(rigid b).1] at b'
   constructor
   · intro eq
     have e:(x.range.lo.val+a.center)%2=(x.range.lo.val+b.center)%2:=by rw [←a',←b',eq]
     exact Nat.ModEq.add_right_cancel' 1 (Nat.ModEq.add_left_cancel' _ e)
   · intro e
     have ep : Nat.ModEq 2 (x.range.lo.val+a.center) (x.range.lo.val+b.center):=(Nat.ModEq.add_right 1 e).add_left _
     have bit:kbit a.kind=kbit b.kind:=a'.trans (Eq.trans (show (x.range.lo.val+a.center)%2=(x.range.lo.val+b.center)%2 from ep) b'.symm)
     exact (show Function.Injective kbit from by intro p q eq;cases p <;> cases q <;> simp_all [kbit]) bit
end R2.Binary
