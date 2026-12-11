import Evidence
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs R2.TernObs.Market R2.Head.Checked
namespace Phase.Pump
abbrev S:=Mixed.DState×Nat
def project (k:KlineState F):S:=(Mixed.pc k,Mixed.count k)
def delta (d:Mixed.DState) (b:B):Nat:=match d.pending with
  | none=>0 | some a=>if hasInclusion a b then 0 else win d.lag2 d.lag1 a
def go (s:S) (b:B):S:=(Mixed.warmStep s.1 b,s.2+delta s.1 b)
theorem projectStep (k:KlineState F) (b:B):project (k.step b)=go (project k) b:=by
  apply Prod.ext (Mixed.warmProject k b)
  rcases k with ⟨r,p,d,n⟩;cases p with
  | none=>simp [project,Mixed.count,KlineState.step,go,delta,Mixed.pc]
  | some a=>
    by_cases inc:hasInclusion a.range b
    · simp [project,Mixed.count,KlineState.step,go,delta,Mixed.pc,inc]
    · simp [project,Mixed.count,KlineState.step,go,delta,Mixed.pc,inc]
      simpa only [List.reverse_cons] using snocSize r a
theorem projectMany (k:KlineState F) (u:List B):
    project (u.foldl KlineState.step k)=u.foldl go (project k):=by
  induction u generalizing k with
  | nil=>rfl
  | cons b t ih=>rw [List.foldl_cons,List.foldl_cons,←projectStep];apply ih
def finalN (s:S):Nat:=s.2+s.1.pending.elim 0 (win s.1.lag2 s.1.lag1)
theorem showN (k:KlineState F) (p:k.pending=none→k.doneRev=[]):
    (scanLocalFractals k.read).length=finalN (project k):=by
  rcases k with ⟨r,pen,d,n⟩;cases pen with
  | none=>have z:r=[]:=p rfl;subst r;rfl
  | some a=>exact snocSize r a
theorem rawCount (u:List B):
    (scanLocalFractals (norm pol (Slack.seed++u))).length=finalN (u.foldl go (geoD 0,36)):=by
  let k:=R2.Head.stream pol Slack.seed
  have after:u.foldl KlineState.step k=R2.Head.stream pol (Slack.seed++u):=by
    simp only [R2.Head.stream,Machine.run,List.foldl_append,k];rfl
  have initial:project k=(geoD 0,36):=by decide +kernel
  have pn:project (R2.Head.stream pol (Slack.seed++u))=u.foldl go (geoD 0,36):=by
    rw [←after,projectMany,initial]
  rw [←pn,←showN (R2.Head.stream pol (Slack.seed++u)) (R2.Head.sane pol (Slack.seed++u))]
  rw [show (R2.Head.stream pol (Slack.seed++u)).read=norm pol (Slack.seed++u) from klineMachine_refines pol _]
theorem periodic (m n:Nat):
   (R2.Head.repeatWord Evidence.block m).foldl go (geoD 0,n)=(geoD 0,n+10*m):=by
  induction m with
  | zero=>rfl
  | succ k ih=>rw [R2.Head.repeatWord,List.foldl_append,ih]
               change (geoD 0,(n+10*k)+10)=(geoD 0,n+10*(k+1))
               rw [Nat.mul_succ,Nat.add_assoc]
theorem parameters (m:Nat):
    let n:=fun u=>(scanLocalFractals (norm pol (Slack.seed++u))).length
    n (Evidence.w m)=41+10*m ∧ n (Evidence.w m++[A])=42+10*m:=by
  dsimp only
  simp only [rawCount,Evidence.w,List.foldl_append,periodic]
  change 36+10*m+5=41+10*m ∧ 36+10*m+6=42+10*m
  omega
theorem quiet (m:Nat):
    Mixed.out (Mixed.stateAt pol Slack.seed (Evidence.w m))=true ∧
    Mixed.out (Mixed.stateAt pol Slack.seed (Evidence.w m++[A]))=true:=by
  have bk:Evidence.block.foldl Mixed.next .one=.one:=by decide +kernel
  have all:(R2.Head.repeatWord Evidence.block m).foldl Mixed.next .one=.one:=by
    induction m with
    | zero=>rfl
    | succ k ih=>simp only [R2.Head.repeatWord,List.foldl_append,ih,bk]
  have ini:Mixed.encode (Mixed.startAt pol Slack.seed)=.one:=by decide +kernel
  simp only [Evidence.w,Mixed.stateAt,List.foldl_append,ini,all];decide
#print axioms parameters
#print axioms quiet
end Phase.Pump
