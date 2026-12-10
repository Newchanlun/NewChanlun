import FractalProof
import Edge
open Chan.Defs Chan.Defs.Order Chan.Defs.Base Chan.Defs.Path
namespace Chan.Exec
universe u
variable {P:Type u} [LinearOrder P]
def relation (r:PenRule) (xs:List (MergedBar P)):Edge P:=fun a b=>decide (ValidPenPair r xs a b)
def stackOf (p:PenExecParams) (xs:List (MergedBar P)) (l:List (LocalFractal P)):=
 l.foldl (penPivots.stepPivots (relation p.rule xs)) []
def GoodPen (p:PenExecParams) (s:PenState P):Prop:=
 GoodF s.fractal ∧ s.folded=s.fractal.settledRev.length ∧
 ∀ xs,closed s.fractal.kline <+: xs → s.stack=stackOf p xs s.fractal.settledRev.reverse
theorem pInit (policy:InitIncludePolicy) (p:PenExecParams):GoodPen p (PenState.init (P:=P) policy) :=
 ⟨fGoodInit _,rfl,fun _ _=>rfl⟩
theorem prefixAgree {α:Type u} {c xs ys:List α} (hx:c<+:xs) (hy:c<+:ys):
 xs.take c.length=ys.take c.length:=by
 obtain ⟨a,rfl⟩:=hx;obtain ⟨b,rfl⟩:=hy;simp
theorem pStep (p:PenExecParams) (s:PenState P) (b:Bar P) (h:GoodPen p s):GoodPen p (s.step p b):=by
 obtain ⟨fg,n,stk⟩:=h
 let t:=s.fractal.step b
 let news:=newWindows s.fractal b
 have front:t.settledRev=news.reverse++s.fractal.settledRev:=congrArg FractalState.settledRev (fChange _ _)
 have kg:t.kline=s.fractal.kline.step b:=congrArg FractalState.kline (fChange _ _)
 have ht:GoodF t:=fGoodStep _ b fg
 have rev:t.settledRev.reverse=s.fractal.settledRev.reverse++news:=by rw [front];simp
 have delta:(t.settledRev.take (t.settledRev.length-s.folded)).reverse=news:=by rw [front,n];simp
 change GoodF t ∧ t.settledRev.length=t.settledRev.length ∧ _
 refine ⟨ht,rfl,?_⟩
 intro xs hx
 change closed t.kline<+:xs at hx
 have old:closed s.fractal.kline<+:closed t.kline:=by rw [kg];exact kClosedPrefix _ _
 have agree:=prefixAgree (kVisible ht.2) hx
 change ((t.settledRev.take (t.settledRev.length-s.folded)).reverse).foldl (penPivots.stepPivots (relation p.rule t.kline.read)) s.stack = stackOf p xs t.settledRev.reverse
 rw [delta,rev,stackOf,List.foldl_append,stk xs (old.trans hx)]
 apply foldRight;intro x xm a
 apply decide_eq_decide.mpr
 apply validPenPair_congr_take p.rule _ _ _ a x agree
 have part:x∈s.fractal.settledRev.reverse++news:=List.mem_append_right _ xm
 rw [←rev,ht.1] at part
 simpa using centerBound 0 _ x part
theorem pRead (p:PenExecParams) (s:PenState P) (h:GoodPen p s):s.read p=parsePens p.rule s.fractal.kline.read p.tie:=by
 obtain ⟨fg,n,st⟩:=h
 have seen:=st s.fractal.kline.read (kVisible fg.2)
 have full:=fRead fg
 have tail:s.fractal.read.drop s.folded=endWindow s.fractal.kline.read.reverse:=by
   rw [n,readTail];simp
 have entire:((s.fractal.read.drop s.folded).foldl
       (penPivots.stepPivots (relation p.rule s.fractal.kline.read)) s.stack)=
       stackOf p s.fractal.kline.read s.fractal.read:=by
   rw [tail,seen,readTail];simp only [stackOf,List.foldl_append]
 have piv:s.pivots p=penPivots p.rule s.fractal.kline.read p.tie:=by
   let finish (l:List (LocalFractal P)) (stack:List (PenPivotCluster P)):=
     penPivots.saturatePivots p.tie (relation p.rule s.fractal.kline.read) l (2*l.length^2+1)
       ((stack.head?.map (fun c=>(c.first.1::c.first.2).reverse)).getD [])
   exact congrArg₂ finish full (entire.trans (congrArg (stackOf p s.fractal.kline.read) full))
 unfold PenState.read parsePens;rw [piv];rfl
theorem pRun (policy:InitIncludePolicy) (p:PenExecParams) (h:List (Bar P)):
 let s:=(penMachine policy p).run h
 s.fractal=(fractalMachine policy).run h ∧ GoodPen p s := by
 induction h using List.reverseRecOn with
 | nil=>exact ⟨rfl,pInit ..⟩
 | append_singleton h b ih=>
   obtain ⟨old,g⟩:=ih
   simp only [Machine.run,List.foldl_append,List.foldl_cons,List.foldl_nil] at old g ⊢
   constructor
   · exact congrArg (fun t:FractalState P=>t.step b) old
   · exact pStep p _ b g
theorem penMachine_refines (policy : InitIncludePolicy) (p : PenExecParams) :
    Refines (penMachine (P := P) policy p) (fun h => parsePens p.rule (klineNormalize policy h) p.tie) := by
 intro h
 obtain ⟨eq,g⟩:=pRun policy p h
 obtain ⟨eqk,_⟩:=fRun policy h
 have v:=pRead p _ g
 have kb:=klineMachine_refines (P:=P) policy h
 change KlineState.read ((klineMachine policy).run h)=_ at kb
 rw [eq,eqk,kb] at v;exact v
#print axioms penMachine_refines
end Chan.Exec
