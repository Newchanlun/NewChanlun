import Future
import Mathlib.Tactic.Ring
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec Chan.Proofs.PenInvariantsBase
namespace R2.Future
universe u
variable {P:Type u} [LinearOrder P]
def acceptsBox (l h:P):Option (Bar P)→Bool
 | none=>true
 | some b=>decide (l≤b.lo ∧ b.hi≤h)
theorem acceptsIff (l h:P) (o:Option (Bar P)):acceptsBox l h o=true ↔ boxOK l h o:=by cases o <;> simp [acceptsBox,boxOK,covers]
def yes (a b:Key P):Bool:=
 let l:=min (extreme a) (extreme b)
 let h:=max (extreme a) (extreme b)
 decide (a.kind≠b.kind ∧ 4≤a.age.val+b.age.val ∧ (if a.kind=.bottom then a.mid.strictUp b.mid else b.mid.strictUp a.mid)) &&
 acceptsBox l h a.box && acceptsBox l h b.box
def query (cut:Nat) (tail:List (K P)) (b:Fr P):Key P:=
 ⟨b.kind,b.middle.range,cap (b.center-cut),(tail.take (b.center-cut+1)).foldl wrap none⟩
theorem qe (cut:Nat) (tail:List (K P)) (b:Fr P):extreme (query cut tail b)=b.extreme:=by cases e:b.kind <;> simp [extreme,query,LocalFractal.extreme,e]
theorem queryEq (k:Key P) (cut:Nat) (tail:List (K P)) (b:Fr P):
 yes k (query cut tail b)=true ↔ Test k (b.center-cut) (tail.take (b.center-cut+1)) b:=by
 unfold yes;dsimp only;rw [qe];unfold Test;dsimp only
 simp only [Bool.and_eq_true,decide_eq_true_eq,acceptsIff]
 simp only [query,boxFold]
 have g:4≤k.age.val+(cap (b.center-cut)).val ↔ 4≤k.age.val+(b.center-cut):=by change 4≤k.age.val+min (b.center-cut) 4 ↔ _;omega
 simp only [g]
 have z:∀ l h:P,boxOK l h none:=by simp [boxOK]
 simp only [z,true_and]
 tauto
theorem rect (pol:InitIncludePolicy) (h:List (Bar P)) (pre tail:List (K P)) (eq:norm pol h=pre++tail)
 (a b:Fr P) (ma:a∈scanLocalFractals (norm pol h)) (mb:b∈scanLocalFractals (norm pol h))
 (ia:a.center≤pre.length) (ib:pre.length≤b.center):
 decide (ValidPenPair oldPenRule (norm pol h) a b)=yes (atCut pre a) (query pre.length tail b):=by
 apply Bool.eq_iff_iff.mpr
 rw [decide_eq_true_eq,queryEq];exact edge pol h pre tail eq a b ma mb ia ib
def keyCode (a:Key P):Bool × (P×P) × Fin 5 × Option (P×P):=
 (decide (a.kind=.top),(a.mid.lo,a.mid.hi),a.age,a.box.map (fun b=>(b.lo,b.hi)))
theorem keyInj:Function.Injective (keyCode (P:=P)):=by
 intro a b eq
 rcases a with ⟨ak,⟨al,ah,_⟩,ag,ao⟩;rcases b with ⟨bk,⟨bl,bh,_⟩,bg,bo⟩
 cases ak <;> cases bk <;> cases ao <;> cases bo <;> simp_all [keyCode]
 all_goals rename_i x y;cases x;cases y;simp_all
instance [Finite P]:Finite (Key P):=Finite.of_injective keyCode keyInj
theorem slots (n:Nat):Nat.card (Key (Fin n))≤10*(n*n)*(1+n*n):=by
 have h:=Nat.card_le_card_of_injective (keyCode (P:=Fin n)) keyInj
 simp [Nat.card_eq_fintype_card] at h
 convert h using 1; ring
#print axioms rect
#print axioms slots
end R2.Future
