import BoundFlow
import Bound92Geom
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center Chan.Defs.Order Chan.Defs.Path Chan.Defs.Limits
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws ChanLab.Tower
open R2.CanonDeep R2.StreamDepth R2.Nested R2.ND R2.Delayed R2.Whole R2.WholeDeep R2.LivePair
open R2.Directional R2.Interval R2.AllDepth
namespace R2.Bounded
set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
structure Wheel (d:Nat) extends System d where
 period : Nat
 positive : 0<period
 even : period%2=0
 cycle : ∀i,layer 0 (i+period)=layer 0 i
 band : ∀i,100≤(layer 0 i).1 ∧ (layer 0 i).1≤191

def linear (e:E) (hne:e.1≠e.2) : OrderEmb ℚ ℚ :=
 .strict (fun x=>e.1+|e.2-e.1|/11*x) (by
   intro a b lt
   have pos : 0 < abs (e.2-e.1) := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
   exact add_lt_add_right (mul_lt_mul_of_pos_left lt (div_pos pos (by norm_num))) _)
def scales (w:Edges) (S:PriceSign w) (i:Nat) := linear (w i) (strictOfSign S (i+1) i (by omega))
theorem linearEnds {w:Edges} (S:PriceSign w) (i:Nat) : w i=parent (scales w S i) (negCell i) := by
 have a:=S i
 by_cases e:i%2=0
 · simp only [e,ite_true] at a
   apply Prod.ext
   · simp [parent,scales,linear,OrderEmb.strict,px,negCell,e,show rank 0=0 from rfl]
   · simp [parent,scales,linear,OrderEmb.strict,px,negCell,e,show rank 21=11 from rfl,abs_of_pos (sub_pos.mpr a)]
 · simp only [e,ite_false] at a
   apply Prod.ext
   · simp [parent,scales,linear,OrderEmb.strict,px,negCell,e,show rank 0=0 from rfl]
   · simp [parent,scales,linear,OrderEmb.strict,px,negCell,e,show rank 21=11 from rfl,abs_of_neg (sub_neg.mpr a)]
theorem rankBand : ∀j:Fin 21,0≤rank j.val ∧ rank j.val≤11 := by decide +kernel
theorem subBand {w u:Edges} (L:Link w u) (J:Joined u) (B:∀i,100≤(u i).1 ∧ (u i).1≤191) (n:Nat) :
 100≤(w n).1 ∧ (w n).1≤191 := by
 let i:=n/21;let r:=n%21
 have idx:n=21*i+r:=by dsimp [i,r];omega
 have rr:r<21:=Nat.mod_lt _ (by decide)
 obtain ⟨F,c,P⟩:=L i
 have top:=B i;have bot:=B (i+1)
 rw [←J i] at bot
 rw [P] at top bot
 rw [idx,c _ rr]
 have mono:Monotone F.apply:=fun _ _ h=>(F.le_iff _ _).mpr h
 obtain ⟨a,b⟩:=rankBand ⟨r,rr⟩
 dsimp only at a b
 cases z:negCell i
 · simp only [imageEdge,parent,z,px,Bool.false_eq_true,ite_false,show rank 0=0 from rfl,show rank 21=11 from rfl] at *
   exact ⟨top.1.trans (mono a),(mono b).trans bot.2⟩
 · simp only [imageEdge,parent,z,px,ite_true,show rank 0=0 from rfl,show rank 21=11 from rfl] at *
   exact ⟨bot.1.trans (mono (neg_le_neg b)),(mono (neg_le_neg a)).trans top.2⟩
namespace Wheel
def zero : Wheel 0 := {
 layer:=fun _=>Case92.sky
 join0:=Case92.skyJoin
 sign0:=by intro i;by_cases e:i%2=0 <;> norm_num [Case92.sky,e]
 cell:=by omega
 period:=2
 positive:=by decide
 even:=rfl
 cycle:=by intro i;simp [Case92.sky]
 band:=by intro i;by_cases e:i%2=0 <;> norm_num [Case92.sky,e] }
def grow {d:Nat} (A:Wheel d) : Wheel (d+1) :=
 let u:=A.layer 0
 let F:=scales u A.sign0
 let w:=chopped F
 let L:Link w u:=choppedLink F u (linearEnds A.sign0)
 { layer:=fun k=>match k with | 0=>w | k+1=>A.layer k
   sign0:=signOfLink L
   join0:=joinOfLink L A.join0
   cell:=by intro k hk;cases k with
            | zero=>exact L
            | succ k=>exact A.cell k (by omega)
   period:=21*A.period
   positive:=Nat.mul_pos (by decide) A.positive
   even:=by have :=A.even;omega
   cycle:=by intro i; apply chartChop F A.even _ i
             intro j;dsimp [F,scales,u]
             simp only [A.cycle]
   band:=subBand L A.join0 A.band }
def family : (d:Nat)→Wheel d | 0=>zero | d+1=>(family d).grow
theorem size (d:Nat) : (family d).period=2*21^d := by
 induction d with
 | zero=>rfl
 | succ d ih=>change 21*(family d).period=_;rw [ih,pow_succ];ring
def priceset {d:Nat} (A:Wheel d) := vlist A.period A.toSystem.tape
theorem contains {d:Nat} (A:Wheel d) (i:Nat) : A.toSystem.tape i ∈ A.priceset := by
 have eq:=congrArg Prod.fst (cycleMod A.positive A.cycle i)
 have lt:i%A.period<A.period:=Nat.mod_lt _ A.positive
 exact List.mem_ofFn.mpr ⟨⟨i%A.period,lt⟩,eq.symm⟩
end Wheel
end R2.Bounded
