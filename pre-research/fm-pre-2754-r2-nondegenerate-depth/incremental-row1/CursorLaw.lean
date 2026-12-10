import Events
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Order Chan.Proofs.CanonicalTower
open ChanLab.Tower R2.CanonDeep R2.RowZero Scratch.WF1M9RevLive
namespace R2.RowOne
variable {P:Type} [LinearOrder P]
/-- 批量投影所需要的最小计数不变式；不存在于运行结构体。 -/
def Fit (xs:List (Seg P)) (s:Cursor P) : Prop :=
 (∀ j∈marksOf s,j≤xs.length) ∧
 ∀ b u,s.pending=some (b,u)→ ∃ pre,xs=pre++b ∧ s.off=pre.length
def front (s:Cursor P) (a:Seg P) : Option (Seg P) := do
 let (b,_) ← s.pending
 let v:=b++[a]
 BlockRule.coarsen v 0 v.length .firstSegment
theorem coarsenTail (pre:List (Seg P)) (b:List (Seg P)) (a:Seg P) :
 BlockRule.coarsen (pre++(b++[a])) pre.length (pre.length+(b++[a]).length) .firstSegment =
 BlockRule.coarsen (b++[a]) 0 (b++[a]).length .firstSegment := by
 unfold BlockRule.coarsen
 simp [List.extract_eq_take_drop]
theorem stepFit (K:Option Nat) {xs:List (Seg P)} {s:Cursor P} (h:Fit xs s) (a:Seg P):
 let t:=feed K s a
 Fit (xs++[a]) t ∧
 ((t.off=s.off ∧ marksOf t=marksOf s) ∨
  (s.off<t.off ∧ t.off=(xs++[a]).length ∧ marksOf t=marksOf s++[t.off] ∧
    ∃ c,front s a=some c ∧ BlockRule.coarsen (xs++[a]) s.off t.off .firstSegment=some c)) := by
 dsimp only
 have old:∀x∈marksOf s,x≤(xs++[a]).length:=by intro x hx;have:=h.1 x hx;simp;omega
 cases pp:s.pending with
 | none=>
   rw [feed,pp];exact ⟨⟨old,by intro b u hb;rw [pp] at hb;contradiction⟩,Or.inl ⟨rfl,rfl⟩⟩
 | some cell=>
   rcases cell with ⟨b,u⟩
   obtain ⟨pre,eq,of⟩:=h.2 b u pp
   have len:s.off+(b++[a]).length=(xs++[a]).length:=by simp [eq,of]
   rw [feed,pp];dsimp only;split
   · have mk:marksOf (⟨s.off+(b++[a]).length,s.off::s.startsRev,some ([],none)⟩:Cursor P)=
        marksOf s++[s.off+(b++[a]).length]:=by simp [marksOf]
     obtain ⟨c,hc⟩:=coarsen_exists (b++[a]) CoarseDirPolicy.firstSegment (show 0<(b++[a]).length by simp) (le_refl _)
     refine ⟨⟨?_,?_⟩,Or.inr ⟨by simp,len,mk,c,?_,?_⟩⟩
     · intro j hj;rw [mk,len] at hj;rcases List.mem_append.mp hj with hm|hm
       · exact old j hm
       · simpa using le_of_eq (List.mem_singleton.mp hm)
     · intro b' u' hp;change some ([],none)=some (b',u') at hp;simp at hp
       exact ⟨xs++[a],by simp [←hp.1],len⟩
     · simpa [front,pp] using hc
     · change BlockRule.coarsen (xs++[a]) s.off (s.off+(b++[a]).length) _=some c
       rw [eq,of,List.append_assoc,coarsenTail];exact hc
   · split
     · exact ⟨⟨old,by intro b u hb;contradiction⟩,Or.inl ⟨rfl,rfl⟩⟩
     · refine ⟨⟨old,?_⟩,Or.inl ⟨rfl,rfl⟩⟩
       intro b' u' hp;change some (b++[a],_)=some (b',u') at hp
       have e:b++[a]=b':=(Prod.mk.inj (Option.some.inj hp)).1
       exact ⟨pre,by simp [eq,←e],of⟩
theorem fitStart : Fit ([]:List (Seg P)) start := by
 constructor
 · simp [marksOf,start]
 · intro b u h;change some ([],none)=some (b,u) at h;simp at h
   exact ⟨[],by simp [←h.1],rfl⟩
theorem fitScan (K:Option Nat) (xs:List (Seg P)) : Fit xs (scan K xs) := by
 induction xs using List.reverseRecOn with
 | nil=>exact fitStart
 | append_singleton xs a ih=>simpa [scan,List.foldl_append] using (stepFit K ih a).1
theorem pairsSnoc (p:List Nat) (x y:Nat) :
 pairs (p++[x,y])=pairs (p++[x])++[(x,y)] := by
 induction p with
 | nil=>rfl
 | cons a p ih=>
   cases p with
   | nil=>rfl
   | cons b p=>exact congrArg (List.cons (a,b)) ih
theorem marksPairs (s:Cursor P) (j:Nat):pairs (marksOf s++[j])=pairs (marksOf s)++[(s.off,j)] := by
 simp only [marksOf,List.reverse_cons,List.append_assoc,List.singleton_append]
 exact pairsSnoc _ _ _
end R2.RowOne
