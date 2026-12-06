import ChanExplore.AbsorbProof

namespace FM33.Absorb.B
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
variable {P : Type _} [LinearOrder P]

/-- 当前确认笔的闭区间包含下一同向笔时，跨过夹笔，更新止分型再试。 -/
def sweep (a : Pen P) : List (Pen P) → Cut P
  | _::b::bs =>
    if a.range.contains b.range then
      match splice? a b with
      | some g => let c := sweep g bs; ⟨c.head, c.extra+2⟩
      | none => ⟨a,0⟩
    else ⟨a,0⟩
  | _ => ⟨a,0⟩

/-- 在第 j 笔做第二次并入；同时返回该次净删笔数，以回填原顶点坐标。 -/
def edit : Nat → List (Pen P) → List (Pen P) × Nat
  | _, [] => ([],0)
  | 0, a::as => let c := sweep a as; (c.apply as,c.extra)
  | j+1, a::as => let (bs,e) := edit j as; (a::bs,e)

/-- xs 从原分界后首笔的下一笔算起；c 是冻结的首笔处方。 -/
def reduceB (c : Cut P) (kind : Option SegTermKind) (k : Nat) (xs : List (Pen P)) :=
  if kind = some .noGap then edit (k-c.extra) (c.apply xs)
  else (c.apply xs,0)

/-- pos 将当前笔列的顶点位置映回原始笔列。两处收缩各在越过该笔时生效。 -/
def shift (pos : Nat → Nat) (n e j h : Nat) (v : Nat) :=
  pos (n + v + (if 0 < v then e else 0) + (if j < v then h else 0))

def rowAt (pos : Nat → Nat) (r : Row P) : Row P :=
  {r with seg := {r.seg with firstPen := pos 0}, endVertex := pos r.endVertex}

def walkB (pos : Nat → Nat) (ps : List (Pen P)) : Nat → List (Row P)
  | 0 => []
  | fuel+1 =>
    match winner 0 0 ps with
    | none => (openRow 0 0 ps).toList.map (rowAt pos)
    | some w =>
      let k := w.row.confirmIdx.getD 0
      let (qs,h) := reduceB w.cut w.row.seg.endedBy k (ps.drop (w.size+1))
      rowAt pos w.row :: walkB (shift pos w.size w.cut.extra (k-w.cut.extra) h) qs fuel

def traceB (pens : List (Pen P)) (start : Nat) :=
  let ps := pens.drop start
  walkB (start+·) ps ps.length

end FM33.Absorb.B
