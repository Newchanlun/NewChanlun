from pathlib import Path
import shutil
s=Path('small')
shutil.copytree('baseline',s,dirs_exist_ok=True)
def edit(name, fn):
 p=s/('Chan/Defs/'+name+'.lean');p.write_text(fn(p.read_text()))
def basic(t):
 t=t.replace('  source : Span\n','  source : Span\n  entry : P\n  exit : P\n')
 t=t.replace('dualBar s.range, s.source⟩','dualBar s.range, s.source, OrderDual.toDual s.entry, OrderDual.toDual s.exit⟩').replace('mapBarEmb f s.range, s.source⟩','mapBarEmb f s.range, s.source, f.apply s.entry, f.apply s.exit⟩')
 pos=t.index('/-- 反序')
 return t[:pos]+'''/-- 帧价格的观测方向；平端取起笔。 -/
def Seg.priceDir (s : Seg P) : Dir :=
  if s.entry < s.exit then .up else if s.exit < s.entry then .down else s.dir

'''+t[pos:]
edit('Alt/Basic',basic)
edit('Level/Rule',lambda t:t.replace('tail.foldl (fun source s => source.join s.source) a.source⟩','tail.foldl (fun source s => source.join s.source) a.source,\n        a.entry, ((a :: tail).getLast (by simp)).exit⟩'))
def segment(t):
 t=t.replace('tail.foldl (fun span p => span.join p.source) s.a.source⟩','tail.foldl (fun span p => span.join p.source) s.a.source,\n    s.a.start.pivot.extreme, ((s.c :: s.more).getLast (by simp)).stop.pivot.extreme⟩')
 t=t.replace('⟨d, r, span⟩','⟨d, r, span, (if d = .up then r.lo else r.hi), (if d = .up then r.hi else r.lo)⟩')
 t=t.replace('(alternateRanges s.dir ((s :: ss).map (fun x => (x.range, x.source)))).1',"""(go s.dir (s :: ss)).1
where
  go (d : Dir) : List (Seg P) → { seq : AltSeq P // ∀ x ∈ seq.items.head?, x.dir = d }
    | [] => ⟨⟨[], .nil⟩, by simp⟩
    | x :: xs =>
      let ⟨⟨tail, chain⟩, headDir⟩ := go d.flip xs
      let y := { x with dir := d }
      ⟨⟨y :: tail, by
        cases tail with
        | nil => exact List.isChain_singleton _
        | cons t ts =>
          have hh := headDir t (by simp)
          exact List.isChain_cons_cons.mpr ⟨by change d ≠ t.dir; rw [hh]; cases d <;> decide, chain⟩⟩, by simp [y]⟩""")
 return t
edit('Base/Segment',segment)
edit('Signal/Phase',lambda t:t.replace('  directed : match s.dir', '  bound : entry = s.entry ∧ exit = s.exit\n  directed : match s.priceDir'))
def divergence(t):
 return t.replace('s.dir == side && ahead','s.priceDir == side && ahead').replace('a.dir == side && progresses','a.priceDir == side && progresses').replace('s.dir == side.flip && decide (overlaps','s.priceDir == side.flip && decide (overlaps')
edit('Dynamics/Divergence',divergence)
