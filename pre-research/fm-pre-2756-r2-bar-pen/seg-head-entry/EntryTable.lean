import HeadLabels
import Mathlib.Data.Fintype.List
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs
namespace R2.Head
universe u v
variable {A:Type u} {P:Type u} [LinearOrder P] {S:Type v}
def Same (a b:List A):Prop:=∀f:A→Bool,a.find? f=b.find? f
def put [DecidableEq A] (xs:List A) (x:A):List A:=if x∈xs then xs else xs++[x]
theorem appendOld (x:A) (xs:List A) (mem:x∈xs) (f:A→Bool):xs.find? f=(xs++[x]).find? f:=by
 rw [List.find?_append];cases a:xs.find? f with
 | none=>have hm:=List.find?_eq_none.mp a x mem;simp [hm]
 | some v=>rfl
theorem putExact [DecidableEq A] (xs:List A) (x:A):Same (put xs x) (xs++[x]):=by
 intro f;unfold put;split
 · exact appendOld x xs ‹_› f
 · rfl
theorem putNodup [DecidableEq A] (xs:List A) (x:A) (ok:xs.Nodup):(put xs x).Nodup:=by
 unfold put;split
 · exact ok
 · exact List.nodup_append.mpr ⟨ok,by simp,by simp;intro a ha eq;exact ‹x∉xs› (eq ▸ ha)⟩
def squeeze [DecidableEq A] (xs:List A):List A:=xs.foldl put []
theorem squeezeAux [DecidableEq A] (xs start:List A) (nodup:start.Nodup):
 (xs.foldl put start).Nodup ∧ Same (xs.foldl put start) (start++xs):=by
 induction xs generalizing start with
 | nil=>exact ⟨nodup,fun f=>by simp⟩
 | cons x t ih=>
   have r:=ih (put start x) (putNodup _ _ nodup)
   refine ⟨r.1,fun f=>?_⟩
   rw [List.foldl_cons,r.2,List.find?_append,putExact start x f]
   rw [←List.find?_append];simp
theorem squeezeLaw [DecidableEq A] (xs:List A):(squeeze xs).Nodup ∧ Same (squeeze xs) xs:=by
 simpa [squeeze] using squeezeAux xs [] (by simp)
abbrev Row (P:Type u) [LinearOrder P] (S:Type v):=Key P × Option S
abbrev Table (P:Type u) [LinearOrder P] (S:Type v):={xs:List (Row P S)//xs.Nodup}
instance [Finite P] [Finite S]:Finite (Table P S):=by
 classical
 let := Fintype.ofFinite (Row P S)
 exact Finite.of_fintype _
def tab [DecidableEq S] (xs:List (Row P S)):Table P S:=⟨squeeze xs,(squeezeLaw _).1⟩
def obs (p:Key P):L P:=(p.kind,extreme p)
theorem obsCut (pre:List (K P)) (x:Fr P):obs (atCut pre x)=mark x:=Prod.ext rfl (ex _ _)
def picture (pre:List (K P)) (rs:List (Node P S)):List (Row P S):=rs.map (fun z=>(atCut pre z.1,z.2.own))
def grow (b:Bar P) (k:Key P):Key P:=
 {k with age:=cap (k.age.val+1),box:=some (k.box.elim b (mergeBox · b))}
def pushBar [DecidableEq S] (t:Table P S) (b:Bar P):Table P S:=tab (t.1.map (fun z=>(grow b z.1,z.2)))
def birth (k:FractalKind) (b:Bar P):Key P:=⟨k,b,0,none⟩
def request (k:FractalKind) (b:Bar P):Key P:=⟨k,b,0,some b⟩
def disk [DecidableEq S] (t:Table P S) (k:FractalKind) (b:Bar P) (o:Option S):Table P S:=⟨put t.1 (birth k b,o),putNodup _ _ t.2⟩
def eligibleRow (q:Key P) (k:L P) (z:Row P S):Bool:=(obs z.1=k && yes z.1 q) && z.2.isSome
def br (tab:List (Row P S)) (q:Key P) (k:L P):Option S:=(tab.find? (eligibleRow q k)).bind Prod.snd
def readTag (m:Reader P S) (t:Table P S) (k:FractalKind) (b:Bar P):Tag P S:=
 let q:=request k b
 let g:=br t.1 q
 ⟨(t.1.find? (fun z=>yes z.1 q)).map (fun y=>m.add (resolve m (obs y.1) y.2 g) (obs q)), g,obs q⟩
theorem growSame (t:Table P S) (pre:List (K P)) (rs:List (Node P S)) (early:∀z∈rs,z.1.center≤pre.length)
 (sim:Same t.1 (picture pre rs)) [DecidableEq S] (b:K P):
 Same (pushBar t b.range).1 (picture (pre++[b]) rs):=by
 let shift:=fun z:Row P S=>(grow b.range z.1,z.2)
 have eq: (picture pre rs).map shift=picture (pre++[b]) rs:=by
   unfold picture;rw [List.map_map];apply List.map_congr_left
   intro z hz;simp only [Function.comp_apply,shift];rw [app _ _ _ (early z hz)];rfl
 intro f
 change (squeeze (t.1.map shift)).find? f=_
 rw [(squeezeLaw _).2,←eq,List.find?_map,List.find?_map,sim]
theorem birthAt (pre:List (K P)) (x:Fr P) (eq:x.center=pre.length):atCut pre x=birth x.kind x.middle.range:=by simp [atCut,birth,eq,cap]
theorem diskSame [DecidableEq S] (t:Table P S) (pre:List (K P)) (rs:List (Node P S)) (sim:Same t.1 (picture pre rs)) (x:Fr P) (tag:Tag P S) (eq:x.center=pre.length):
 Same (disk t x.kind x.middle.range tag.own).1 (picture pre (rs++[(x,tag)])):=by
 intro f;unfold disk;rw [putExact,List.find?_append,sim];simp [picture,List.find?_append,birthAt pre x eq]
#print axioms squeezeLaw
end R2.Head
