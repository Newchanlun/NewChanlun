import Branch
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec
namespace R2.Future.Real
abbrev F:=Fin 3
abbrev B:=Bar F
def pt (x:F):B:=⟨x,x,le_rfl⟩
def pre:List B:=(((List.range 20).map (fun i=>pt (if i%2=0 then 2 else 1)))++[pt 0]).set 3 (pt 0)
def bs:=norm ⟨.up⟩ (pre++[pt 1])
def data:=scanLocalFractals bs
def orig:=data.filter (fun x=>x.center<15)
def first:=data.filter (fun x=>15≤x.center && x.center≤18)
def extra:=data.filter (fun x=>18<x.center)
def st0:=walk oldPenRule bs [] orig
def st1:=walk oldPenRule bs st0 first
def st2:=walk oldPenRule bs st1 extra
def headTrace (s:st F):=s.map fun c=>(c.first.1.center,c.first.1.extreme.val)
#eval (first.map (fun x=>(x.center,x.extreme.val)),extra.map (fun x=>(x.center,x.extreme.val)),headTrace st0,headTrace st1,headTrace st2)
def check (r:PenRule) (v:List (K F)) (cut:Nat) (seen:List (Fr F)) (s:st F) (depth:Nat):Bool:=
 match s with
 | a::b::t=>
   let y:=a.first.1
   let o:=b.first.1
   decide (a.laterRev=[] ∧ y∈seen ∧ o∈scanLocalFractals v ∧ o.center<cut ∧ ValidPenPair r v o y ∧ depth=t.length+1) &&
   seen.all (fun z=>decide (z∈scanLocalFractals v ∧ cut≤z.center ∧ z.center≤y.center))
 | _=>false
theorem checked (r:PenRule) (v:List (K F)) (cut:Nat) (seen:List (Fr F)) (s:st F) (d:Nat) (ok:check r v cut seen s d=true):Visit r v cut seen s d:=by
 match s with
 | []|[_]=>simp [check] at ok
 | a::b::t=>
   rcases a with ⟨⟨y,back⟩,alt⟩
   simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
   obtain ⟨⟨rfl,ym,om,lt,ed,depth⟩,order⟩:=ok
   exact ⟨b.first.1,y,back,b,t,ym,om,lt,order,ed,⟨rfl,rfl⟩,rfl,depth⟩
set_option maxRecDepth 7000
theorem checkOne:check oldPenRule bs 15 first st1 3=true:=by decide +kernel
theorem checkTwo:check oldPenRule bs 15 (first++extra) st2 2=true:=by decide +kernel
theorem parserPath:orig++first++extra=data ∧ stack oldPenRule bs=st2 ∧
 (segView 3 ⟨.up⟩ ⟨oldPenRule,.preferEarlier⟩ .main pre).isEmpty=false ∧
 (segView 3 ⟨.up⟩ ⟨oldPenRule,.preferEarlier⟩ .main (pre++[pt 1])).isEmpty=true:=by
 have partition:orig++first++extra=data:=by decide +kernel
 refine ⟨partition,?_,by decide +kernel⟩
 change data.foldl _ []=extra.foldl _ (first.foldl _ (orig.foldl _ []))
 rw [←List.foldl_append,←List.foldl_append,←List.append_assoc,partition]
theorem actualVisit:Visit oldPenRule bs 15 first st1 3 ∧ Descends oldPenRule bs 15 first st1 3 [extra]:=
 ⟨checked _ _ _ _ _ _ checkOne,2,by decide,checked _ _ _ _ _ _ checkTwo,trivial⟩
theorem paid:Loss oldPenRule bs 15 first extra st1 ∧ (prices first).card < (prices (first++extra)).card:=by
 have l:=crossingLoss oldPenRule bs 15 first extra st1 3 actualVisit.1 (by decide +kernel)
 exact ⟨l,by decide +kernel⟩
theorem noOldRange (e:Fr F→Fr F→Bool) (t:List (Fr F)) (s:st F) (a b:C F) (o:Fr F) (old:st F)
 (ed:ValidPenPair oldPenRule bs o a.first.1) (share:Shared o b.first.1)
 (ends:o.extreme=2 ∧ a.first.1.extreme=0) (now:Anchored a.first b old s):
 Anchored a.first b old (t.foldl (penPivots.stepPivots e) s):=by
 apply corridor oldPenRule bs _ o _ _ _ _ _ ed share now
 intro x _;unfold Between;rw [ends.1,ends.2]
 rw [min_eq_right (by decide : (0:F)≤2),max_eq_left (by decide : (0:F)≤2)]
 exact ⟨Fin.zero_le _,by change x.extreme.val≤2;have:=x.extreme.isLt;omega⟩
def whole (s:st F):Bool:=match s with
 | a::b::_=>decide (ValidPenPair oldPenRule bs b.first.1 a.first.1 ∧ b.first.1.extreme=2 ∧ a.first.1.extreme=0 ∧ a.first.1.center=20 ∧ b.first.1.center=8)
 | _=>false
theorem wholeData (s:st F) (ok:whole s=true):∃a b l,s=a::b::l ∧
 ValidPenPair oldPenRule bs b.first.1 a.first.1 ∧ b.first.1.extreme=2 ∧ a.first.1.extreme=0 ∧ a.first.1.center=20 ∧ b.first.1.center=8:=by
 match s with
 | []|[_]=>simp [whole] at ok
 | a::b::t=>exact ⟨a,b,t,rfl,by simpa only [whole,decide_eq_true_eq] using ok⟩
def sealed:=pre++[pt 1,pt 2]
theorem gridProtected:∃a b l,st2=a::b::l ∧ a.first.1.center=20 ∧ b.first.1.center=8 ∧
 ∀u:List B,Anchored a.first b l (stack oldPenRule (norm ⟨.up⟩ (sealed++u))):=by
 obtain ⟨a,b,l,eq,ed,hi,lo,ia,ib⟩:=wholeData st2 (by decide +kernel)
 refine ⟨a,b,l,eq,ia,ib,?_⟩
 intro u
 have root:(norm ⟨.up⟩ sealed).dropLast=bs:=by decide +kernel
 obtain ⟨_,extra,_,_,z,_⟩:=useRaw ⟨.up⟩ sealed u
 rw [z,root,parserPath.2.1,eq];unfold walk
 exact noOldRange _ extra _ _ _ b.first.1 _ ed ⟨rfl,rfl⟩ ⟨hi,lo⟩ ⟨[],a.laterRev,by cases a;rfl⟩
#print axioms parserPath
#print axioms gridProtected
#print axioms actualVisit
#print axioms paid
end R2.Future.Real
