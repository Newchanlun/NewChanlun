from pathlib import Path
import json
records=json.loads(Path('build/samples.json').read_text())
def val(v):return str(v) if v>=0 else f'({v})'
s=['import Chan.Defs.Base.Instance','open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order',
   'set_option maxRecDepth 8000','set_option maxHeartbeats 800000',
   'private def sig (p : Pen Int) : Nat × Nat × Int × Int × Nat × Nat := (p.start.pivot.first, p.stop.pivot.first, p.start.pivot.extreme, p.stop.pivot.extreme, p.start.pivot.extremeAt, p.stop.pivot.extremeAt)']
uniq={}
for i,(raw,mode,r,late,expected) in enumerate(records):
    key=str(raw)
    if key not in uniq:
        n=len(uniq); uniq[key]=n
        s.append(f'private def input{n} : List (Bar Int) := ['+', '.join(f'⟨{val(l)}, {val(h)}, by decide⟩' for l,h in raw)+']')
    n=uniq[key]
    bs=f'(klineNormalize ⟨.{ {"上":"up","下":"down"}[mode]}⟩ input{n})' if mode!='直' else f'(input{n}.mapIdx fun i b => MergedBar.singleton b i)'
    rule=['oldPenRule','newPenRule','sixBarPenRule','(disjointFractalPenRule newPenRule)','(disjointFractalPenRule oldPenRule)'][r]
    tie='preferLater' if late else 'preferEarlier'
    exp='['+', '.join('('+', '.join(str(v) for v in row)+')' for row in expected)+']'
    s.append(f'example : (parsePens {rule} {bs} .{tie}).map sig = {exp} := by decide +kernel')
s+=['#eval IO.println "内核对拍通过：'+str(len(records))+' 组全笔位置与极值"']
Path('scripts/Samples.lean').write_text('\n'.join(s)+'\n')

