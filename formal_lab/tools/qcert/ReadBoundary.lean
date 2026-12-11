import ChanLab.Proved.Base.QueryCertificate
import ChanLab.Proved.Fin.Xidx.TwoCenters

/-! 把同一张票交给两条带，各自从恢复的笔表走到技术段和实选中枢。 -/
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Order Chan.Defs.Center ChanLab.Base.QueryCertificate
open ChanLab.Fin.Xidx (point pens fullBranch branch)
open ChanLab.Signal (greedyCenters)

private def braid : List Int → List Int
  | [] => []
  | a::as => 4*a :: ((a::as).zip as).flatMap (fun (u,v) =>
      [4*u+3*(v-u),4*u+(v-u),4*v])

private def market (controls : List Int) : List ℚ := Id.run do
  let a::b::rest := braid controls | return []
  let legs := (a::b::rest).zip (b::rest)
  let body := legs.flatMap fun (u,v) => (List.range 4).map (fun j => 4*u + (v-u)*j)
  let last := legs.getLast!
  return ((4*a+(if a<b then 1 else -1)) :: body ++
    [4*last.2,4*last.2+(if last.1<last.2 then -1 else 1)]).map (fun v => (v : ℚ))

private def label : Option RelPos → String
  | none => "非恰好两枢"
  | some .expansionUp => "向上扩展"
  | some .expansionDown => "向下扩展"
  | some .separatedUp => "上涨"
  | some .separatedDown => "下跌"
  | some .coresOverlap => "核重叠"

private def readOne {n : Nat} (name : String) (xs : List ℚ) (l : Receipt n) : IO (List (Dir × Span)) := do
  let bars := xs.map point
  let p : InitIncludePolicy := ⟨.up⟩
  let some log := (if h : n = bars.length then some (h ▸ l) else none : Option (Receipt bars.length))
    | throw (IO.userError "窗口不等长")
  let some ps := consumePens p oldPenRule bars log | throw (IO.userError "拒收笔票")
  let some segs := consumeSegments p oldPenRule .main 0 bars log | throw (IO.userError "无法解析目标段")
  let ss := segs.items
  let zs := greedyCenters .maxExt ss 0 ss.length
  let windows := zs.map fun z => (z.start,z.stop,z.a.source.first,z.cover.getLast?.map (·.source.last))
  let hi := ps.head?.map (·.range.hi)
  let relation := branch ss ss.length
  unless ps == pens xs && relation == fullBranch xs do
    throw (IO.userError "与目标原生入口不同")
  IO.println s!"{name}：{xs.length} 拍，{ps.length} 笔，首笔上沿 {repr hi}，{ss.length} 段；实选 {repr windows}，分支 {label relation}"
  return ps.map nativeRow

def main : IO Unit := do
  let a := market [5,23,8,27,9,40,29,46,28,49]
  let b := market [5,12,8,15,11,18,14,21,17,25]
  let some ticket := issuePens ⟨.up⟩ oldPenRule (a.map point) | throw (IO.userError "参考带域外")
  let ra ← readOne "A" a ticket
  let rb ← readOne "B" b ticket
  unless ra == rb do throw (IO.userError "两带的有向源跨度不同")
  IO.println s!"同一张票；{ra.length} 个有向源跨度逐项相等。"
