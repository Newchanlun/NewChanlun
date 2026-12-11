import BandExit
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec Chan.Proofs.KlineBasics Chan.Proofs.PenInvariantsBase R2.Future R2.TernObs T3Local
namespace Mixed
structure Pin (old:List (K F)) (a b:Fr F):Prop where
  am:a∈scanLocalFractals old
  bm:b∈scanLocalFractals old
  ceiling:mark b=top
  pre:beforeChoice (rawEdge oldPenRule old) (scanLocalFractals old) none a b=none
  prefer:preferChoice .preferEarlier (rawEdge oldPenRule old) (scanLocalFractals old) none a b=none
  inner:midChoice (rawEdge oldPenRule old) (scanLocalFractals old) a b=none
  fixedSecond:∀x∈scanLocalFractals old, ¬(penPivots.preferPivot .preferEarlier x b=true ∧ rawEdge oldPenRule old a x=true)

theorem noMove {old a b} (pin:Pin old a b) (post:List (K F)) (x:Fr F) (mem:x∈scanLocalFractals (old++post)):
    ¬(penPivots.preferPivot .preferEarlier x b=true ∧ rawEdge oldPenRule (old++post) a x=true):=by
  rintro ⟨pr,ed⟩
  have early:x.first<b.first:=by
    have no:=cannotBeat x b (.inr pin.ceiling)
    simp only [penPivots.preferPivot,no,Bool.false_or,Bool.and_eq_true,ite_true,decide_eq_true_eq] at pr
    exact pr.2
  obtain ⟨extra,sc,late⟩:=suffixScan old post
  rcases List.mem_append.mp (sc ▸ mem) with m|m
  · apply pin.fixedSecond _ m ⟨pr,?_⟩
    apply decide_eq_true;apply (validPenPair_congr_take oldPenRule (old++post) old old.length a x (by simp) ?_).mp (of_decide_eq_true ed)
    have le:=centerBound 0 old x m;simp at le;omega
  · have lo:=late x m
    have hi:=centerBound 0 old b pin.bm;simp at hi
    unfold LocalFractal.center at lo hi;omega

theorem slotPin {old a b} (p:Pin old a b) (post:List (K F)) (tail:Path) (k:Option Path):
    slot .preferEarlier (rawEdge oldPenRule (old++post)) (scanLocalFractals (old++post)) none a b tail k=k:=by
  rw [stableSlotRaw _ _ _ _ _ _ _ p.am p.bm]
  change slot .preferEarlier (rawEdge oldPenRule old) (scanLocalFractals old) none a b tail k=k
  simp only [slot,p.pre,p.prefer,p.inner]
theorem fixedPair {old a b} (p:Pin old a b) (post:List (K F)) (c:Fr F) (t out:Path)
    (rep:repairAt oldPenRule .preferEarlier (old++post) none (a::b::c::t)=some out):
    ∃tail,out=a::b::tail:=by
  rw [repairAt,fullSlot,slotPin p] at rep
  obtain ⟨v,hv,rfl⟩:=Option.map_eq_some_iff.mp rep
  rw [fullSlot] at hv
  let e:=rawEdge oldPenRule (old++post)
  let ds:=scanLocalFractals (old++post)
  have no:preferChoice .preferEarlier e ds (some a) b c=none:=by
    apply List.find?_eq_none.mpr;intro x m yes
    simp only [Option.all_some,Bool.and_eq_true] at yes
    exact noMove p post x m yes.1
  simp only [slot,beforeChoice,Option.isNone_some,Bool.false_eq_true,ite_false] at hv
  rw [no] at hv
  cases mi:midChoice e ds b c with
  | none=>rw [show midChoice (rawEdge oldPenRule (old++post)) (scanLocalFractals (old++post)) b c=none from mi] at hv
          obtain ⟨w,_,rfl⟩:=Option.map_eq_some_iff.mp hv;exact ⟨_,rfl⟩
  | some pair=>obtain ⟨i,j⟩:=pair;rw [show midChoice (rawEdge oldPenRule (old++post)) (scanLocalFractals (old++post)) b c=some (i,j) from mi] at hv
               cases hv;exact ⟨_,rfl⟩

def Front (a b:Fr F) (xs:Path):Prop:=∃c t,xs=a::b::c::t
def Prefix (a b:Fr F) (w:Path):Prop:=Front a b w.reverse
theorem prefixUp (a b x:Fr F) (w:Path) (pr:Prefix a b w):Prefix a b (x::w):=by
  obtain ⟨c,t,eq⟩:=pr;exact ⟨c,t++[x],by simp [eq]⟩
theorem embedSize {xs ys:Path} (e:Emb xs ys):xs.length≤ys.length:=by
  induction e with
  | nil=>simp
  | keep _ _ ih=>simpa only [List.length_cons,Nat.add_le_add_iff_right] using ih
  | skip _ ih=>simp only [List.length_cons];omega
theorem saturatedFront {old a b} (p:Pin old a b) (post:List (K F)) (n:Nat) (xs:Path)
    (yes:Front a b xs):
    Front a b (penPivots.saturatePivots .preferEarlier (rawEdge oldPenRule (old++post)) (scanLocalFractals (old++post)) n xs):=by
  induction n generalizing xs with
  | zero=>exact yes
  | succ n ih=>
    rw [penPivots.saturatePivots];split
    · exact yes
    · rename_i ys rep
      obtain ⟨c,t,rfl⟩:=yes
      obtain ⟨r,eq⟩:=fixedPair p post c t ys rep
      have len:=embedSize (repairEmbed _ _ _ _ _ _ rep);rw [eq] at len ⊢
      apply ih
      cases r with
      | nil=>simp at len
      | cons d tail=>exact ⟨d,tail,rfl⟩
#print axioms saturatedFront
end Mixed
