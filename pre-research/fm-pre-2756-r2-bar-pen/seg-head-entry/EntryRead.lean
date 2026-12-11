import EntryTable
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs
namespace R2.Head
universe u v
variable {A:Type u} {B:Type v} {P:Type u} [LinearOrder P] {S:Type v}
theorem mappedFirst (xs:List A) (g:A→B) (p:B→Bool) (q:A→Bool) (ok:∀x∈xs,p (g x)=q x):
 (xs.map g).find? p=(xs.find? q).map g:=by
 rw [List.find?_map];congr 1
 simpa using (sameFind xs [] (p∘g) q ok (by simp))
theorem central (tail:List (K P)) (b:Fr P) (pre:List (K P)) (atB:b.center=pre.length) (head:tail.head?=some b.middle):
 query pre.length tail b=request b.kind b.middle.range:=by
 cases tail with
 | nil=>contradiction
 | cons c t=>cases head; simp [query,request,atB,cap,wrap]
theorem observe (m:Reader P S) (t:Table P S) (rs:List (Node P S)) (pre:List (K P)) (b:Fr P) (f:Fr P→Bool)
 (inv:Same t.1 (picture pre rs)) (eq:∀z∈rs,yes (atCut pre z.1) (request b.kind b.middle.range)=f z.1):
 readTag m t b.kind b.middle.range=build m rs f (mark b):=by
 let q:=request b.kind b.middle.range
 let lift:=fun z:Node P S=>(atCut pre z.1,z.2.own)
 have mm:obs q=mark b:=by cases k:b.kind <;> simp [q,obs,mark,request,extreme,k,LocalFractal.extreme]
 have g:br t.1 q=backup rs f:=by
   funext k;unfold br backup
   rw [inv];change ((rs.map lift).find? _).bind _=_
   rw [mappedFirst rs lift _ (eligible k f) (by intro z hz;simp only [eligibleRow,eligible,lift,obsCut,eq _ hz,q])]
   cases rs.find? (eligible k f) <;> rfl
 unfold readTag build;change Tag.mk (((t.1.find? (fun z=>yes z.1 q)).map _)) (br t.1 q) (obs q)=_
 rw [g,mm,inv];change Tag.mk ((((rs.map lift).find? _).map _)) _ _=_
 rw [mappedFirst rs lift _ (fun z=>f z.1) (by intro z hz;exact eq _ hz)]
 cases rs.find? (fun z=>f z.1) with
 | none=>rfl
 | some y=>simp only [Option.map_some,lift,obsCut]
theorem rawObserve (m:Reader P S) (pol:InitIncludePolicy) (h:List (Bar P)) (pre rest:List (K P)) (b:Fr P)
 (rs:List (Node P S)) (t:Table P S) (inv:Same t.1 (picture pre rs)) (whole:norm pol h=pre++rest)
 (here:b.center=pre.length) (centralBar:rest.head?=some b.middle) (scan:b∈scanLocalFractals (norm pol h))
 (old:∀z∈rs,z.1∈scanLocalFractals (norm pol h) ∧ z.1.center≤pre.length):
 readTag m t b.kind b.middle.range = build m rs (fun a=>decide (ValidPenPair oldPenRule (norm pol h) a b)) (mark b):=by
 apply observe _ _ _ _ _ _ inv;intro z hz
 have zz:= (rect pol h pre rest whole z.1 b (old _ hz).1 scan (old _ hz).2 here.ge).symm
 rw [central rest b pre here centralBar] at zz;exact zz
#print axioms rawObserve
end R2.Head
