import Edges
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs
namespace Phase.Fold
abbrev X:=Fr F
abbrev C:=PenPivotCluster F
abbrev St:=List C
abbrev E:=X→X→Bool
def singleton (a:X) (c:C):C:=⟨(a,c.first.1::c.first.2),[]⟩
def attach (s:C) (a:X) (prev:C):C:={s with laterRev:=(a,prev.first.1::prev.first.2)::s.laterRev}
theorem linkHead (e:E) (p:C) (a:X) (yes:e p.first.1 a=true):
    penPivots.linkPivot e (some p) a=some (a,p.first.1::p.first.2):=by
  simp [penPivots.linkPivot,yes]
/-- 用原生 stepPivots 证明一个五候选块；较老栈、两个帧的前驱列表均不设上界。 -/
theorem block (e:E) (p:C) (tail:St) (a u v w z b:X)
    (du:u.kind≠a.kind) (dw:w.kind≠a.kind) (db:b.kind≠a.kind)
    (nv:penPivots.equalExtreme v a=true) (nz:penPivots.equalExtreme z a=true)
    (eu:e a u=false) (ew:e a w=false) (vw:e v w=false)
    (pv:e p.first.1 v=true) (pz:e p.first.1 z=true) (ab:e a b=true)
    (ru:penPivots.betterExtreme u p.first.1=false) (rw:penPivots.betterExtreme w p.first.1=false):
    let c:=singleton a p
    let s:=c::p::tail
    let cv:=attach c v p
    let full:=attach cv z p
    let go:=penPivots.stepPivots e
    go s u=s ∧ go s v=cv::p::tail ∧ go (cv::p::tail) w=cv::p::tail ∧
    go (cv::p::tail) z=full::p::tail ∧
    go (full::p::tail) b=singleton b full::full::p::tail:=by
  dsimp only
  have miss1:penPivots.linkPivot e (some (singleton a p)) u=none:=by
    simp [penPivots.linkPivot,singleton,eu]
  have miss2:penPivots.linkPivot e (some (attach (singleton a p) v p)) w=none:=by
    simp [penPivots.linkPivot,singleton,attach,ew,vw]
  have kept (c:C) (x:X) (other:x.kind≠c.first.1.kind)
      (fail:penPivots.linkPivot e (some c) x=none)
      (weak:penPivots.betterExtreme x p.first.1=false):
      penPivots.stepPivots e (c::p::tail) x=c::p::tail:=by
    have re:penPivots.rewindPivots e x (p::tail)=none:=by cases tail <;> simp [penPivots.rewindPivots,weak]
    have neq:penPivots.equalExtreme x c.first.1=false:=by simp [penPivots.equalExtreme,other]
    simp [penPivots.stepPivots,neq,other,fail,re]
  have attached (c:C) (x:X) (equal:penPivots.equalExtreme x c.first.1=true) (ex:e p.first.1 x=true):
      penPivots.stepPivots e (c::p::tail) x=attach c x p::p::tail:=by
    simp [penPivots.stepPivots,equal,linkHead e p x ex,attach]
  have pushed (c:C) (x:X) (other:x.kind≠c.first.1.kind) (ex:e c.first.1 x=true):
      penPivots.stepPivots e (c::p::tail) x=singleton x c::c::p::tail:=by
    have neq:penPivots.equalExtreme x c.first.1=false:=by simp [penPivots.equalExtreme,other]
    simp [penPivots.stepPivots,neq,other,linkHead e c x ex,singleton]
  exact ⟨kept _ u du miss1 ru,attached _ v nv pv,kept _ w dw miss2 rw,attached _ z nz pz,pushed _ b db ab⟩
#print axioms block
end Phase.Fold
