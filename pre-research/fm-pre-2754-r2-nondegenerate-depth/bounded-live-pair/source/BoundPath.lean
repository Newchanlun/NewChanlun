import BoundTile
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center Chan.Defs.Order Chan.Defs.Path Chan.Defs.Limits
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws ChanLab.Tower
open R2.CanonDeep R2.StreamDepth R2.Nested R2.ND R2.Delayed R2.Whole R2.WholeDeep R2.LivePair
open R2.Directional R2.Interval R2.AllDepth
namespace R2.Bounded
set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
def chopped (F:Nat→OrderEmb ℚ ℚ) (j:Nat) : E :=
 imageEdge (F (j/21)) (negCell (j/21)) (j%21)
theorem chopAt (F:Nat→OrderEmb ℚ ℚ) (i j:Nat) (lt:j<21) :
 chopped F (21*i+j)=imageEdge (F i) (negCell i) j := by
 simp [chopped,Nat.mul_add_div (by decide : 0<21),Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt]
theorem choppedLink (F:Nat→OrderEmb ℚ ℚ) (u:Edges) (eq:∀i,u i=parent (F i) (negCell i)) :
 Link (chopped F) u := fun i=>⟨F i,chopAt F i,eq i⟩

def PriceSign (w:Edges) := ∀i,if i%2=0 then (w i).1<(w i).2 else (w i).2<(w i).1
def Joined (w:Edges) := ∀i,(w i).2=(w (i+1)).1
theorem side (j:Fin 21) : if j.val%2=0 then rank j.val<rank (j.val+1) else rank (j.val+1)<rank j.val := by
 have h : ∀r:Fin 21, if r.val%2=0 then rank r.val<rank (r.val+1) else rank (r.val+1)<rank r.val := by decide +kernel
 exact h j
theorem imageSign (F:OrderEmb ℚ ℚ) (i r:Nat) (hr:r<21) :
 let e:=imageEdge F (negCell i) r
 if (21*i+r)%2=0 then e.1<e.2 else e.2<e.1 := by
 have mono:StrictMono F.apply:=fun a b h=>lt_iff_not_ge.mpr (fun e=>not_le_of_gt h ((F.le_iff _ _).mp e))
 have s:=side ⟨r,hr⟩
 dsimp only at s
 by_cases a:i%2=0 <;> by_cases b:r%2=0
 · have z:(21*i+r)%2=0:=by omega
   simpa [imageEdge,px,negCell,a,b,z,mono.lt_iff_lt] using s
 · have z:(21*i+r)%2≠0:=by omega
   simpa [imageEdge,px,negCell,a,b,z,mono.lt_iff_lt] using s
 · have z:(21*i+r)%2≠0:=by omega
   simpa [imageEdge,px,negCell,a,b,z,mono.lt_iff_lt] using s
 · have z:(21*i+r)%2=0:=by omega
   simpa [imageEdge,px,negCell,a,b,z,mono.lt_iff_lt] using s
theorem signOfLink {w u:Edges} (L:Link w u) : PriceSign w := by
 intro n
 obtain ⟨F,tile,_⟩:=L (n/21)
 generalize hi:n/21=i at *
 generalize hr:n%21=r at *
 have eq:n=21*i+r:=by omega
 have fit:r<21:=by omega
 rw [eq,tile _ fit];exact imageSign F i r fit
theorem joinOfLink {w u:Edges} (L:Link w u) (J:Joined u) : Joined w := by
 intro n
 let i:=n/21;let r:=n%21
 have idx:n=21*i+r:=by dsimp [i,r];omega
 have hr:r<21:=Nat.mod_lt _ (by decide)
 obtain ⟨F,c,P⟩:=L i
 rw [idx,c _ hr]
 by_cases last:r=20
 · obtain ⟨G,g,Q⟩:=L (i+1)
   rw [show 21*i+r+1=21*(i+1)+0 by omega,g _ (by decide)]
   have eq:=J i;rw [P,Q] at eq
   simpa only [last,imageEdge,parent] using eq
 · rw [Nat.add_assoc,c _ (by omega : r+1<21)];rfl
theorem strictOfSign {w:Edges} (S:PriceSign w) (n:Nat) : Strict w n := by
 intro i _;have h:=S i;split at h
 · exact h.ne
 · exact h.ne'
theorem seamOf {w:Edges} (S:PriceSign w) (J:Joined w) (n:Nat) : Seam w n := by
 intro i _;refine ⟨J i,?_⟩
 have h:=S i;have h':=S (i+1)
 by_cases a:i%2=0
 · have b:(i+1)%2≠0:=by omega
   simp only [a,b,ite_true,ite_false] at h h'
   simp [orient,h,not_lt.mpr h'.le]
 · have b:(i+1)%2=0:=by omega
   simp only [a,b,ite_true,ite_false] at h h'
   simp [orient,not_lt.mpr h.le,h']
theorem baseGeo {w:Edges} (S:PriceSign w) (J:Joined w) (m:Nat) :
 Stage.bottom (closedTicks (prefixOf (prices w) (m+2)))=st w m 1 := by
 have eq:=ticks_path w (strictOfSign S) (seamOf S J) m
 unfold Stage.bottom st
 congr 1
 rw [eq]
 apply List.ext_getElem (by simp [R2.CanonDeep.marks,items])
 intro i _ _;simp [R2.CanonDeep.marks]

/-- 把同一递增价格尺用在上涨边与下跌边，方向由上层实段给出。 -/
def chart (a:ℚ) (g:OrderEmb ℚ ℚ) (d:Bool) : OrderEmb ℚ ℚ :=
 if d then .strict (fun x=>a-g.apply (-x)) (by
   intro x y h
   have mono:StrictMono g.apply:=fun _ _ lt=>lt_iff_not_ge.mpr (fun e=>not_le_of_gt lt ((g.le_iff _ _).mp e))
   exact sub_lt_sub_left (mono (neg_lt_neg h)) _)
 else .strict (fun x=>a+g.apply x) (fun _ _ lt=>add_lt_add_right (lt_iff_not_ge.mpr (fun e=>not_le_of_gt lt ((g.le_iff _ _).mp e))) _)

theorem chartChop (F:Nat→OrderEmb ℚ ℚ) {P:Nat} (even:P%2=0) (cycle:∀i,F (i+P)=F i) (j:Nat) :
 chopped F (j+21*P)=chopped F j := by
 have en:(j+21*P)/21=j/21+P:=by omega
 have slot:(j+21*P)%21=j%21:=by omega
 have odd:negCell (j/21+P)=negCell (j/21):=by unfold negCell;congr 2;omega
 simp only [chopped,en,slot,cycle,odd]
end R2.Bounded
