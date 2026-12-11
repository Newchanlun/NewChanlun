import Geometry
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs R2.TernObs.Market R2.Head.Checked
namespace Mixed
inductive Q | zero | one | upper | two | live deriving DecidableEq, Repr
def encode (s:DState):Q:=
  if !read s then .live else if s.pending=some A then .zero
  else if s.pending=some R2.TernObs.Market.E then .two else if s.pending=some D then .upper else .one
def out (q:Q):Bool:=decide (q≠.live)
def next (q:Q) (b:B):Q:=match q with
  | .live=>.live
  | .zero=>if b.hi≤1 then (if b.lo=1 then .one else .zero)
           else if b=wide then .zero else if b=D then .upper else .two
  | .one=>if b=A then .zero else if b=wide ∨ b=D then .upper else if b=R2.TernObs.Market.E then .two else .one
  | .upper=>if b.hi≤1 ∧ b.lo=0 then .live else if b=R2.TernObs.Market.E then .two else .upper
  | .two=>if b.hi≤1 then .live else .two
theorem readQ (s:DState):out (encode s)=read s:=by
  cases r:read s <;> simp only [encode,r,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true]
  · rfl
  · repeat' first | split | rfl
def rowOK (a b c:B) (d:Dir) (flag:Bool):Bool:=
  let s:DState:=⟨some a,some b,some c,d,flag⟩
  alpha.all fun v=>decide (encode (feed s v)=next (encode s) v)
def certified (a:B):Bool:=alpha.all fun b=>
  if a.strictUp b ∨ b.strictUp a then alpha.all fun c=>
    if b.strictUp c then rowOK a b c .up false && rowOK a b c .up true
    else if c.strictUp b then rowOK a b c .down false && rowOK a b c .down true else true
  else true
set_option maxHeartbeats 2000000
theorem rows:alpha.all certified=true:=by decide +kernel
theorem masked (s:DState) (v:B) (g:Plain s) (mat:mature s=true):encode (feed s v)=next (encode s) v:=by
  rcases s with ⟨r,q,p,d,flag⟩
  cases r with
  | none=>contradiction
  | some a=>cases q with
    | none=>contradiction
    | some b=>cases p with
      | none=>contradiction
      | some c=>
        have h:=List.all_eq_true.mp (List.all_eq_true.mp rows a (alphabet a)) b (alphabet b)
        have ok:=g.2.2.1 a rfl b rfl;rw [ite_eq_left ok] at h
        have z:=List.all_eq_true.mp h c (alphabet c)
        have dir:=g.2.2.2 b rfl c rfl
        have f:rowOK a b c d flag=true:=by
          cases d with
          | up=>change b.strictUp c at dir;rw [ite_eq_left dir] at z;cases flag with | false=>exact (Bool.and_eq_true _ _).mp z |>.1 | true=>exact (Bool.and_eq_true _ _).mp z |>.2
          | down=>
            change c.strictUp b at dir
            have nd:¬ b.strictUp c:=fun h=>lt_asymm h.1 dir.1
            rw [ite_eq_right nd,ite_eq_left dir] at z
            cases flag with | false=>exact (Bool.and_eq_true _ _).mp z |>.1 | true=>exact (Bool.and_eq_true _ _).mp z |>.2
        exact of_decide_eq_true (List.all_eq_true.mp f v (alphabet v))

theorem compact (u:List B) (s:DState) (g:Plain s) (m:mature s=true):
    encode (u.foldl feed s)=u.foldl next (encode s):=by
  induction u generalizing s with
  | nil=>rfl
  | cons x t ih=>simp only [List.foldl_cons];rw [←masked s x g m];exact ih _ (geometryFeed _ _ g) (stayMature _ _ m)

theorem five (p:InitIncludePolicy) (h:List B) (a b:Fr F) (cert:Waiting p h a b) (u:List B):
    bit p .preferEarlier (h++u)=out (u.foldl next (encode (startAt p h))):=by
  rw [waitingMachine _ _ _ _ cert,←readQ,compact u _ (pStart p h) (matureFrom cert.pin)]
#print axioms five
end Mixed
