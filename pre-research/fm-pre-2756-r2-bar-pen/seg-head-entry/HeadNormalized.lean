import HeadBridge
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs
namespace R2.Head
universe u v
variable {P:Type u} [LinearOrder P] {S:Type v} [DecidableEq S]
abbrev NSite (P:Type u) [LinearOrder P] (S:Type v):=Site P S × Memo P S
def normPlus (m:Reader P S) (s:NSite P S) (b:Bar P):NSite P S×List (Tag P S):=
 let z:=normStep m s.1 b;((z.1,z.2.foldl ins s.2),z.2)
def startPlus:NSite P S:=(initSite,nilMemo)
theorem simPlus (m:Reader P S) (s:NSite P S) (bs:List (Bar P)):
 play (normPlus m) s bs=let z:=play (normStep m) s.1 bs;((z.1,z.2.foldl ins s.2),z.2):=by
 induction bs generalizing s with
 | nil=>cases s;rfl
 | cons b l ih=>simp only [play,normPlus,ih,List.foldl_append]
def stream (pol:InitIncludePolicy) (h:List (Bar P)):KlineState P:=(klineMachine pol).run h
def sealedValues (k:KlineState P):List (Bar P):=k.doneRev.reverse.map MergedBar.range
def plug (s:NSite P S) (pending:Option (Bar P)) (dir:Dir):Enriched P S:=(⟨s.1,pending,dir⟩,s.2)
theorem projected (m:Reader P S) (pol:InitIncludePolicy) (h:List (Bar P)):
 (play (estep m) (estart pol) h).1=let k:=stream pol h
   plug (play (normPlus m) startPlus (sealedValues k)).1 (k.pending.map MergedBar.range) k.dir:=by
 simp only [sim,estart,online,project,simPlus,startPlus,plug,stream,sealedValues]
/-- 假设只约束规范值字、待封区间与方向。不同的原根价格、数量和源区间都可实现同一值字。 -/
theorem normalizedPump [Finite P] [Finite S] (m:Reader P S) (w:List (Bar P)):
 ∃i j:Nat,i<j ∧ ∀ (n:Nat) (p:InitIncludePolicy) (x y z:List (Bar P)) (pre post:List (Bar P)),
 sealedValues (stream p x)=pre++repeatWord w (i+n)++post →
 sealedValues (stream p y)=pre++repeatWord w (j+n)++post →
 (stream p x).pending.map MergedBar.range=(stream p y).pending.map MergedBar.range →
 (stream p x).dir=(stream p y).dir →
 play (estep m) (play (estep m) (estart p) x).1 z =
 play (estep m) (play (estep m) (estart p) y).1 z:=by
 obtain ⟨i,j,lt,eq⟩:=uniformPump (normPlus m) w
 refine ⟨i,j,lt,?_⟩
 intro n p x y z pre post hx hy hp hd
 have matchPost:=congrArg Prod.fst (eq (play (normPlus m) startPlus pre).1 n post)
 simp only [projected,hx,hy,joinPlay,hp,hd,matchPost]
#print axioms normalizedPump
end R2.Head
