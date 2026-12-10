import Gate
import Dominance
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future
namespace R2.TernObs
def bottom:V:=(.bottom,0)
def top:V:=(.top,2)
def Twin (a b:V):Prop:=(a=bottom ∧ b=top) ∨ (a=top ∧ b=bottom)
def Both (xs:List V):Prop:=bottom∈xs.drop 2 ∧ top∈xs.drop 2
theorem liveOfBoth (xs:List V) (ch:xs.IsChain Geo) (has:Both xs):live xs:=by
 match xs with
 | []|[_]=>simp [Both] at has
 | a::b::rest=>
   have h:= (zones (List.isChain_cons_cons.mp ch).1).1
   change bottom∈rest ∧ top∈rest at has
   cases k:a.1
   · exact ⟨bottom,has.1,by simp [hit,bottom,k,dir,advances];exact decide_eq_true (by simpa [zone,k] using h)⟩
   · exact ⟨top,has.2,by simp [hit,top,k,dir,advances];exact decide_eq_true (by simpa [zone,k] using h)⟩
theorem embMember {xs ys:List (Fr F)} (z:Fr F) (m:z∈xs) (en:Emb xs ys):∃v∈ys,Dom z v:=by
 induction en with
 | nil=>simp at m
 | keep d h ih=>
   rcases List.mem_cons.mp m with rfl|mem
   · exact ⟨_,by simp,d⟩
   · obtain ⟨v,hv,dv⟩:=ih mem;exact ⟨v,by simp [hv],dv⟩
 | skip _ ih=>obtain ⟨v,hv,dv⟩:=ih m;exact ⟨v,by simp [hv],dv⟩
theorem embTail {xs ys:List (Fr F)} (en:Emb xs ys):Emb xs.tail ys.tail:=by
 cases en with
 | nil=>exact .nil _
 | keep _ h=>exact h
 | skip h=>
   cases h with
   | nil=>exact .nil _
   | keep _ h=>exact .skip h
   | skip h=>
     exact .skip (leftTail h)
where
 leftTail {xs ys:List (Fr F)} (em:Emb xs ys): Emb xs.tail ys:=by
  induction em with
  | nil=>exact .nil _
  | keep _ h _=>exact .skip h
  | skip _ ih=>exact .skip ih
theorem embMem2 {xs ys:List (Fr F)} {x:Fr F} (h:Emb xs ys) (mem:x∈xs.drop 2):∃y∈ys.drop 2,Dom x y:=by
 have e:=embTail (embTail h)
 have tail2 (ls:List (Fr F)):ls.tail.tail=ls.drop 2:=by cases ls with | nil=>rfl | cons x t=>cases t <;> rfl
 simpa [tail2] using embMember x (by simpa [tail2] using mem) e
theorem preserveExt {x y:Fr F} (dom:Dom x y) (p:V) (out:p=bottom ∨ p=top) (m:mark x=p):mark y=p:=by
 obtain ⟨k,price⟩:=dom
 rcases out with rfl|rfl
 · change (x.kind,x.extreme)=(FractalKind.bottom,0) at m;obtain ⟨k₁,v⟩:=Prod.mk.inj m
   have h:y.extreme≤0:=by simpa [k₁,v] using price
   exact Prod.ext (k.symm.trans k₁) (le_antisymm h (Fin.zero_le _))
 · change (x.kind,x.extreme)=(FractalKind.top,2) at m;obtain ⟨k₁,v⟩:=Prod.mk.inj m
   have h:(2:F)≤y.extreme:=by simpa [k₁,v] using price
   exact Prod.ext (k.symm.trans k₁) (le_antisymm (by change y.extreme.val≤2;have:=y.extreme.isLt;omega) h)
theorem embBoth {xs ys:List (Fr F)} (emb:Emb xs ys) (bs:Both (xs.map mark)):Both (ys.map mark):=by
 have mem (p:V) (outer:p=bottom ∨ p=top) (h:p∈(xs.map mark).drop 2):p∈(ys.map mark).drop 2:=by
   rw [←List.map_drop] at h ⊢
   obtain ⟨x,m,eq⟩:=List.mem_map.mp h;obtain ⟨y,mem,d⟩:=embMem2 emb m
   exact List.mem_map.mpr ⟨y,mem,preserveExt d p outer eq⟩
 exact ⟨mem _ (Or.inl rfl) bs.1,mem _ (Or.inr rfl) bs.2⟩
theorem shieldBoth {s:st F} {a:Fr F×List (Fr F)} {b:C F} {old:st F}
 (shield:Anchored a b old s) (pair:Twin (mark a.1) (mark b.first.1)) (deep:2≤old.length):Both (spine s).reverse:=by
 obtain ⟨front,alt,rfl⟩:=shield
 simp only [spine,List.map_append,List.map_cons,List.reverse_append,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append,Both]
 have pre:2≤(List.map (fun c:C F=>mark c.first.1) old).reverse.length:=by simpa using deep
 rw [List.drop_append_of_le_length pre]
 rcases pair with ⟨p,q⟩|⟨p,q⟩ <;> simp [p,q]
theorem cannotBeat (x a:Fr F) (out:mark a=bottom ∨ mark a=top):penPivots.betterExtreme x a=false:=by
 rcases out with m|m
 · obtain ⟨k,v⟩:=Prod.mk.inj m
   have h:¬x.extreme<(0:F):=not_lt_of_ge (Fin.zero_le _)
   simp [penPivots.betterExtreme,k,v,h]
 · obtain ⟨k,v⟩:=Prod.mk.inj m
   have h:¬(2:F)<x.extreme:=by change ¬2<x.extreme.val;have:=x.extreme.isLt;omega
   simp [penPivots.betterExtreme,k,v,h]
def Locked (s:st F):Prop:=∃a b old,Anchored a b old s ∧ Twin (mark a.1) (mark b.first.1) ∧ 2≤old.length
def base (pol:InitIncludePolicy) (h:List (Bar F)):=stack oldPenRule ((norm pol h).dropLast)
theorem allSuffixes (pol:InitIncludePolicy) (tie:PenTiePolicy) (h:List (Bar F)) (lock:Locked (base pol h)) (u:List (Bar F)):
 (segView 3 pol ⟨oldPenRule,tie⟩ .main (h++u)).isEmpty=false:=by
 obtain ⟨a,b,old,now,pair,size⟩:=lock
 let bars:=norm pol (h++u)
 obtain ⟨_,extra,_,_,ext,_⟩:=useRaw pol h u
 have protect:Anchored a b old (stack oldPenRule bars):=by
   rw [ext];apply foldAnchored _ extra a b old _ now
   intro x _;rcases pair with ⟨ap,bp⟩|⟨ap,bp⟩
   · exact ⟨cannotBeat _ _ (.inl ap),cannotBeat _ _ (.inr bp)⟩
   · exact ⟨cannotBeat _ _ (.inr ap),cannotBeat _ _ (.inl bp)⟩
 have keep:=shieldBoth protect pair size
 rw [←anchorSpine _ (actual oldPenRule bars)] at keep
 have sat:Emb (R2.Wipe.anchor (stack oldPenRule bars)) (penPivots oldPenRule bars tie):=satEmbed _ _ _ _ _
 have geom:=Chan.Proofs.PenBridge.penPivots_isChain_validPenPair oldPenRule bars tie
 have c:((penPivots oldPenRule bars tie).map mark).IsChain Geo:=(List.isChain_map _).mpr (geom.imp (fun {_ _} h=>geo h))
 have gate:=(trueGate oldPenRule bars tie).mpr (liveOfBoth _ c (embBoth sat keep))
 simpa only [segView,List.isEmpty_map] using gate
#print axioms allSuffixes
end R2.TernObs
