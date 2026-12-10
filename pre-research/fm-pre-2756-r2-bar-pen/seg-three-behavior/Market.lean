import TernaryBelt
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future
namespace R2.TernObs.Market
abbrev B:=Bar F
def A:B:=⟨0,0,by decide⟩
def B01:B:=⟨0,1,by decide⟩
def C1:B:=⟨1,1,by decide⟩
def D:B:=⟨1,2,by decide⟩
def E:B:=⟨2,2,by decide⟩
def h:List B:=[E,C1,E,C1,E,C1,A,E,A,D,B01]
def h':List B:=h.drop 2
def t:List B:=[E,A,D,A,E,A,C1]
def bs(u:List B):=norm ⟨.up⟩ u
def piv (u:List B):=penPivots oldPenRule (bs u) .preferEarlier
def rawSt (u:List B):=stack oldPenRule (bs u)
def anc (u:List B):=R2.Wipe.anchor (rawSt u)
def stamp (f:Fr F):= (f.center,f.extreme.val)
def penRows (u:List B):=(piv u).map stamp
def anchorRows (u:List B):=(anc u).map stamp
def blank (u:List B):=(segView 3 ⟨.up⟩ ⟨oldPenRule,.preferEarlier⟩ .main u).isEmpty
def mergeAge (n:Nat) (k:K F):= (k.range,n-k.source.first,n-k.source.last,n-k.lowAt,n-k.highAt)
def fAge (n:Nat) (f:Fr F):=(f.kind,n-f.first,mergeAge n f.left,mergeAge n f.middle,mergeAge n f.right)
def fullAge(u:List B):=(rawSt u).map fun fl=>
 (members fl).map fun m=>(fAge u.length m.1,m.2.map (fAge u.length))
def modes(u:List B):=(anc u).map mark
def win(u:List B):=(piv u).map mark
def ac(u:List B):=judge (modes u)
set_option maxRecDepth 9000
#eval (anchorRows h,penRows h,anchorRows h',penRows h',anchorRows (h++t),penRows (h++t),anchorRows (h'++t),penRows (h'++t))
theorem fork:
 h.drop 2=h' ∧ fullAge h=fullAge h' ∧ penRows h=penRows h' ∧ penRows h=[(2,2),(6,0)] ∧
 blank h=true ∧ blank h'=true ∧ fullAge (h++t)=fullAge (h'++t) ∧
 ac (h++t)=false ∧ ac (h'++t)=false ∧
 penRows (h++t)=[(2,2),(6,0),(11,2),(16,0)] ∧
 penRows (h'++t)=[(4,0),(9,2),(14,0)] ∧ blank (h++t)=false ∧ blank (h'++t)=true:=by
 repeat' apply And.intro
 all_goals rfl
def chosen(u:List B):=penPivots.penRepair .preferEarlier (rawEdge oldPenRule (bs u)) (scanLocalFractals (bs u)) none (anc u)
theorem forkRepair:
 let u:=h++t
 let u':=h'++t
 let pre:=beforeChoice (rawEdge oldPenRule (bs u)) (scanLocalFractals (bs u)) none
   ((anc u)[0]'(by decide +kernel)) ((anc u)[1]'(by decide +kernel))
 pre.map (fun (a,b)=>(a.center,b.center))=some (2,6) ∧ chosen u=some (piv u) ∧ chosen u'=none:=by decide +kernel
def crossB:List V→Bool
 | a::b::t=>decide (Twin a b) || crossB (b::t)
 | _=>false
theorem crossOk (w:List V) (ok:crossB w=true):Crossing w:=by
 match w with
 | []|[_]=>simp [crossB] at ok
 | a::b::t=>simp only [crossB,Bool.or_eq_true,decide_eq_true_eq] at ok
            rcases ok with now|then'
            · exact ⟨[],a,b,t,rfl,now⟩
            · obtain ⟨l,x,y,q,eq,twin⟩:=crossOk _ then';exact ⟨a::l,x,y,q,by simp [eq],twin⟩
termination_by w.length
def rich:List B:=C1::(List.range 23).map (fun i=>if i%2=0 then A else E)
def richBlank (u:List B):Prop:=(blank (rich++u))=false
theorem marketAbsorbs (u:List B):richBlank u:=
 allSuffixes ⟨.up⟩ .preferEarlier rich (crossLock _ (crossOk _ (by decide +kernel))) u
theorem realSeparation:Distinguishes blank h h':=⟨t,by decide +kernel⟩
#print axioms realSeparation
#print axioms fork
#print axioms forkRepair
#print axioms marketAbsorbs
end R2.TernObs.Market
