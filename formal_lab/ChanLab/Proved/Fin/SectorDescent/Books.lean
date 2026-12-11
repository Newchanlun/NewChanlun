module

public import ChanLab.Proved.Fin.SectorDescent.Walk
public import ChanLab.Proved.Fin.Xidx.TwoCenters

/-! 在既有 Xidx 解析与停窗处读实选枢身份，不读核价或两枢相对位置。 -/

@[expose] public section

namespace ChanLab.Fin.SectorDescent
open Chan.Defs.Base ChanLab.Base.SegmentCut
variable {m : Nat}

/-- 两窗各自实选的段窗、覆盖有向段及有序 Z 成员。 -/
def xidxBooks (v : Tape (Fin m)) : List CenterId × List CenterId :=
  let xs := (List.finRange m).map v
  let ss := Xidx.parse xs
  (selectRows ss (Xidx.stop xs .full), selectRows ss (Xidx.stop xs .ended))

def XidxSettings (s : PassSpec m) : Prop :=
  s.init = ⟨.up⟩ ∧ s.rule = oldPenRule ∧ s.tie = .preferEarlier ∧ s.cfg = .main ∧ s.start = 0

theorem xidxBooks_eq (s : PassSpec m) (hs : XidxSettings s) (v : Tape (Fin m)) :
    xidxBooks v = ((s.nativeSig v).full,(s.nativeSig v).ended) := by
  obtain ⟨hp,hr,ht,hc,hn⟩ := hs
  simp only [PassSpec.nativeSig,hp,hr,ht,hc,hn,xidxBooks,Xidx.stop,Xidx.parse,Xidx.trace,Xidx.pens,List.map_map]
  rfl

/-- 不必证明任何中间节点曾验票，沿实际返回路径读取 Xidx 两窗实选成员。 -/
theorem walk_xidxBooks {N : Type} (s : PassSpec m) (hs : XidxSettings s)
    (v : N → Tape (Fin m)) (t : Tree N) (ha : t.All (fun a => s.Accept (v a))) :
    Tree.follows (fun u => xidxBooks (u.quote v) = xidxBooks (t.quote v)) t (Tree.walk s v t) :=
  Tree.walk_readout s v t ha xidxBooks (fun q => (q.full,q.ended)) (fun u _ => xidxBooks_eq s hs u)

end ChanLab.Fin.SectorDescent
