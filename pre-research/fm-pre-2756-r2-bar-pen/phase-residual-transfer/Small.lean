import Counter
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs R2.TernObs.Market R2.Head.Checked
namespace Phase
inductive M | a (r:Fin 5) | c (r:Fin 5) | upper | two | sink
  deriving DecidableEq,Repr
def active (r:Fin 5):Bool:=decide (r.val<2)
def high (q:M) (r:Fin 5):M:=if active r then q else .sink
def output:M→Bool
  | .a r | .c r=>active r
  | .sink=>false
  | _=>true
def step (q:M) (b:B):M:=match q with
  | .sink=>.sink
  | .a r=>if b=C1 then .c (bump r 1) else if b=D then high .upper (bump r 1)
      else if b=R2.TernObs.Market.E then high .two (bump r 1) else .a r
  | .c r=>if b=A then .a (bump r 1) else if b=wide ∨ b=D then high .upper r
      else if b=R2.TernObs.Market.E then high .two r else .c r
  | .upper=>if b=A ∨ b=B01 then .sink else if b=R2.TernObs.Market.E then .two else .upper
  | .two=>if b.hi≤1 then .sink else .two
def geoD (i:Fin 5):Mixed.DState:=
  let (a,b,c,d):B×B×B×Alt.Dir:=match i.val with
    | 0=>(C1,A,C1,.up) | 1=>(A,C1,A,.down)
    | 2=>(C1,A,D,.up) | 3=>(A,C1,R2.TernObs.Market.E,.up)
    | _=>(C1,A,R2.TernObs.Market.E,.up)
  ⟨some a,some b,some c,d,false⟩
def code (i r:Fin 5):M:=
  let n:=peek (geoD i,r)
  match i.val with
  | 0=>.c n | 1=>.a n | 2=>high .upper n | _=>high .two n
def Fits (s:CountState) (q:M):Prop:=
   (∃i:Fin 5,s.1=geoD i ∧ q=code i s.2) ∨ (Mixed.read s.1=false ∧ q=.sink)
instance (s:CountState) (q:M):Decidable (Fits s q):=inferInstanceAs (Decidable (_ ∨ _))
def check (i r:Fin 5) (b:B):Bool:=decide (Fits (advance (geoD i,r) b) (step (code i r) b))
theorem rows (i r:Fin 5):Mixed.alpha.all (check i r)=true:=by revert i r;decide +kernel
theorem rowRead (i r:Fin 5):predict (geoD i,r)=output (code i r):=by revert i r;decide +kernel
theorem nextFits {s q} (f:Fits s q) (b:B) (p:Mixed.Plain s.1) (m:Mixed.mature s.1=true):
    Fits (advance s b) (step q b):=by
  rcases s with ⟨d,r⟩
  rcases f with ⟨i,e,eq⟩|⟨dead,rfl⟩
  · change d=geoD i at e;subst d;subst q
    exact of_decide_eq_true (List.all_eq_true.mp (rows i r) b (Mixed.alphabet b))
  · right;refine ⟨?_,rfl⟩
    have z:Mixed.encode d=.live:=by simp [Mixed.encode,dead]
    change Mixed.read (Mixed.feed d b)=false
    rw [←Mixed.readQ,Mixed.masked d b p m,z];rfl
theorem outFits {s q} (f:Fits s q):predict s=output q:=by
  rcases s with ⟨d,r⟩
  rcases f with ⟨i,e,eq⟩|⟨dead,rfl⟩
  · change d=geoD i at e;subst d;subst q;exact rowRead _ _
  · simp only [predict,dead,Bool.false_and,output]
def start:M:=.c 2
theorem allWords (u:List B):predict (word u)=output (u.foldl step start):=by
  have go (v:List B) (s:CountState) (q:M) (f:Fits s q) (p:Mixed.Plain s.1) (m:Mixed.mature s.1=true):
      Fits (v.foldl advance s) (v.foldl step q):=by
    induction v generalizing s q with
    | nil=>exact f
    | cons x t ih=>
        exact ih (advance s x) (step q x) (nextFits f x p m) (Mixed.geometryFeed _ x p) (Mixed.stayMature _ x m)
  exact outFits (go u init start (by left;exact ⟨0,by decide +kernel,rfl⟩)
    (Mixed.pStart _ _) (Mixed.matureDeep _ _ seedDeep.depth))
def qs:List M:=((List.finRange 5).map M.a)++((List.finRange 5).map M.c)++[.upper,.two,.sink]
theorem full (q:M):q∈qs:=by cases q <;> simp [qs]
def forecast (q:M) (u:List B):Bool:=output (u.foldl step q)
def pulseTests:List (List B):=[[],[A,C1],[C1,A],[C1],[B01],[A,C1,A],[C1,A,C1]]
def rep:M→List B
  | .c r=>pts ([8,4,0,6,2][r.val]!) A C1
  | .a r=>pts ([3,9,5,1,7][r.val]!) A C1
  | .upper=>pts 4 A C1++[D]
  | .two=>pts 4 A C1++[R2.TernObs.Market.E]
  | .sink=>[wide]
theorem reachable (q:M):(rep q).foldl step start=q:=by cases q with
  | a r=>revert r;decide +kernel
  | c r=>revert r;decide +kernel
  | _=>decide +kernel
def sig (q:M):List Bool:=pulseTests.map (forecast q)
theorem inj (q t:M) (e:sig q=sig t):q=t:=by
  have h:qs.all (fun x=>qs.all (fun y=>decide (sig x=sig y → x=y)))=true:=by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h q (full q)) t (full t)) e
theorem futureEq (q t:M):(∀u,forecast q u=forecast t u) ↔ q=t:=by
  constructor
  · intro h;apply inj;apply List.map_congr_left;intro u _;exact h u
  · rintro rfl _;rfl
#print axioms allWords
#print axioms futureEq
end Phase
