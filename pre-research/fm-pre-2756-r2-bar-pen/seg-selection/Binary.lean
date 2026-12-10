import Consume
import TwoPrices
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec Chan.Proofs.KlineBasics Chan.Proofs.PenInvariantsBase
namespace R2.Binary
abbrev F:=Fin 2
abbrev K:=MergedBar F
abbrev Fr:=LocalFractal F
abbrev B:=Bar F
def kbit (k:FractalKind):Nat:=if k=.top then 1 else 0
theorem strictRise {a b:B} (h:a.strictUp b):a.lo=0 ∧ a.hi=0 ∧ b.lo=1 ∧ b.hi=1:=by
 rcases h with ⟨l,r⟩
 change a.lo.val<b.lo.val at l;change a.hi.val<b.hi.val at r
 have := b.lo.isLt;have :=b.hi.isLt
 refine ⟨Fin.ext ?_,Fin.ext ?_,Fin.ext ?_,Fin.ext ?_⟩ <;> simp only [Fin.val_zero, Fin.val_one] <;> omega
theorem topShape (a b c:B) (e:classifyTriple a b c=some .top):
 a.strictUp b ∧ c.strictUp b:=by
 unfold classifyTriple at e;split at e <;> split at e <;> try contradiction
 all_goals split at e <;> simp_all [Bar.strictDown,Bar.strictUp]
theorem botShape (a b c:B) (e:classifyTriple a b c=some .bottom):
 b.strictUp a ∧ b.strictUp c:=by
 unfold classifyTriple at e;split at e <;> split at e <;> try contradiction
 all_goals split at e <;> simp_all [Bar.strictDown,Bar.strictUp]
theorem rigid (f:Fr):f.middle.range.lo.val=kbit f.kind ∧ f.middle.range.hi.val=kbit f.kind ∧ f.extreme.val=kbit f.kind:=by
 have h:=f.shape
 cases e:f.kind with
 | top=>rw [e] at h;have q:=strictRise (topShape _ _ _ h).1;simp [kbit,LocalFractal.extreme,e,q.2.2]
 | bottom=>rw [e] at h;have q:=strictRise (botShape _ _ _ h).1;simp [kbit,LocalFractal.extreme,e,q.1,q.2.1]
def pv (k:FractalKind):F:=if k=.top then 1 else 0
theorem rigidEq (f:Fr):f.middle.range.lo=pv f.kind ∧ f.middle.range.hi=pv f.kind ∧ f.extreme=pv f.kind:=by
 have ⟨l,h,x⟩:=rigid f
 refine ⟨Fin.ext ?_,Fin.ext ?_,Fin.ext ?_⟩ <;> cases e:f.kind <;> simp_all [pv,kbit]
theorem noBetter (x y:Fr):penPivots.betterExtreme x y=false:=by
 have a:=(rigidEq x).2.2;have b:=(rigidEq y).2.2
 cases e:x.kind <;> cases f:y.kind <;> simp [penPivots.betterExtreme,a,b,e,f,pv]
theorem eqKind (x y:Fr):penPivots.equalExtreme x y=decide (x.kind=y.kind):=by
 have a:=(rigidEq x).2.2;have b:=(rigidEq y).2.2
 cases e:x.kind <;> cases f:y.kind <;> simp [penPivots.equalExtreme,a,b,e,f,pv]
theorem noRewind (e:Fr→Fr→Bool) (x:Fr) (s:List (PenPivotCluster F)):penPivots.rewindPivots e x s=none:=by
 cases s with
 | nil=>rfl
 | cons a t=>rw [penPivots.rewindPivots.eq_def];simp [noBetter]
abbrev Normal (pol:InitIncludePolicy) (h:List B):=klineNormalize pol h
theorem rawTime (pol:InitIncludePolicy) (h:List B) (a b:Fr)
 (ma:a∈scanLocalFractals (Normal pol h)) (mb:b∈scanLocalFractals (Normal pol h)) (ab:a.first<b.first):
 a.extremeAt < b.extremeAt:=by
 let xs:=Normal pol h
 have geta:= (scanLocalFractals_bars_getElem? _ ma).2.1
 have getb:= (scanLocalFractals_bars_getElem? _ mb).2.1
 have m₁:=List.mem_of_getElem? geta
 have m₂:=List.mem_of_getElem? getb
 have src:xs.Pairwise (fun p q=>p.source.last<q.source.first):=by
   let : Trans (fun (p q:K)=>p.source.last<q.source.first) (fun (p q:K)=>p.source.last<q.source.first) (fun (p q:K)=>p.source.last<q.source.first):=⟨fun {_ b _} f g=>lt_trans (lt_of_lt_of_le f b.source.ordered) g⟩
   apply List.isChain_iff_pairwise.mp
   · exact (klineNormalize_source_chain pol h).imp (fun {_ _} eq=>by omega)
 have early:=List.pairwise_iff_getElem.mp src a.center b.center (List.getElem?_eq_some_iff.mp geta).1 (List.getElem?_eq_some_iff.mp getb).1 (by unfold LocalFractal.center;omega)
 rw [(List.getElem?_eq_some_iff.mp geta).2,(List.getElem?_eq_some_iff.mp getb).2] at early
 have l₁:=(klineNormalize_lowAt pol h a.middle m₁).2.1;have h₁:=(klineNormalize_highAt pol h a.middle m₁).2.1
 have l₂:=(klineNormalize_lowAt pol h b.middle m₂).1;have h₂:=(klineNormalize_highAt pol h b.middle m₂).1
 cases e:a.kind <;> cases f:b.kind <;> simp [LocalFractal.extremeAt,e,f] <;> omega
theorem binaryEdge (pol:InitIncludePolicy) (h:List B) (a b:Fr)
 (ma:a∈scanLocalFractals (Normal pol h)) (mb:b∈scanLocalFractals (Normal pol h)):
 ValidPenPair oldPenRule (Normal pol h) a b ↔ a.kind ≠ b.kind ∧ a.first+4≤b.first:=by
 constructor
 · rintro ⟨k,_,m,_⟩;exact ⟨k,by change a.first+1+4≤b.first+1 at m;omega⟩
 · rintro ⟨ne,le⟩
   obtain ⟨al,ah,ax⟩:=rigidEq a;obtain ⟨bl,bh,bx⟩:=rigidEq b
   refine ⟨ne,by omega,by change a.first+1+4≤b.first+1;omega,?_,?_,by simp [oldPenRule],?_⟩
   · have z:=rawTime pol h a b ma mb (by omega);change a.extremeAt+1+0≤b.extremeAt;omega
   · cases e:a.kind <;> cases f:b.kind <;> simp_all [pv,Bar.strictUp]
   · apply List.all_eq_true.mpr;intro x _
     simp only [Bool.and_eq_true,decide_eq_true_eq]
     have lo (y:F):(0:F)≤y:=Fin.zero_le _
     have hi (y:F):y≤(1:F):=by change y.val≤1;have:=y.isLt;omega
     cases e:a.kind <;> cases f:b.kind <;> simp_all [pv] <;> (change x.range.hi.val≤1; have := x.range.hi.isLt; omega)
end R2.Binary
