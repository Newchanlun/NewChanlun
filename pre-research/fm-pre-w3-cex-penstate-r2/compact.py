from min_times import min_times
from pathlib import Path
import re
s=Path('shortest.log').read_text().splitlines()
out=[]
for mode in (0,1):
    row=[x for x in s if x.startswith('短证 '+str(mode)+' ')][-1]
    xs=[list(map(int,x.split(','))) for x in row.split(':')[1].split()]
    ranks=sorted({x[0] for x in xs})
    ds=[]
    for i,(v,l,h) in enumerate(xs):
        at=0 if not 0<i<len(xs)-1 else h if v>max(xs[i-1][0],xs[i+1][0]) else l if v<min(xs[i-1][0],xs[i+1][0]) else 0
        ds.append((ranks.index(v), at))
    out.append(min_times(ds))
data=['def fs : List (Nat × Nat) :=','  '+str(out[0]),'def es : List (Nat × Nat) :=','  '+str(out[1])]
header='''import Chan.Defs.Base.Pen
namespace ChanTest.PenTransitionCounterexamples
open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
'''
helpers='''
def bars (dual : Bool) (xs : List (Nat × Nat)) : List (MergedBar Nat) :=
  xs.map fun (v, i) =>
    let p := if dual then 8-v else v
    ⟨⟨p,p,by rfl⟩,⟨0,0,by decide⟩,i,i⟩

def Forbidden (s t : PenOnlineState) : Prop :=
  ∀ (r : PenRule) (tie : PenTiePolicy) (bs : List (MergedBar Nat)) (b : MergedBar Nat),
    IsInclusionFree (bs ++ [b]) →
    ∀ {u : PenOnlineState}, penOnlineState r bs tie = some s →
      penOnlineState r (bs ++ [b]) tie = some u → u ≠ t

private theorem refute {s t : PenOnlineState} {tie : PenTiePolicy}
    {bs : List (MergedBar Nat)} {b : MergedBar Nat}
    (h : IsInclusionFree (bs ++ [b]) ∧
      penOnlineState newPenRule bs tie = some s ∧
      penOnlineState newPenRule (bs ++ [b]) tie = some t) : ¬ Forbidden s t :=
  fun H => H newPenRule tie bs b h.1 h.2.1 h.2.2 rfl
'''
tails=[]
for m,ds in enumerate(out):
    for d in (0,1):
        direction='down' if d else 'up'; other='up' if d else 'down'
        phase='extending' if m else 'forming'; spec='es' if m else 'fs'; flag='true' if d else 'false'
        name=f'disproof_transition_from_{direction}_{phase}'+(f'_not_{other}_forming' if m else '')
        tie='preferLater' if m else 'preferEarlier'
        tails.append(f'''theorem {name} :
    ¬ Forbidden ⟨.{direction}, .{phase}⟩ ⟨.{other}, .forming⟩ :=
  refute (tie := .{tie}) (bs := bars {flag} {spec}.dropLast)
    (b := (bars {flag} {spec}).getLast!) (by decide)''')
text=header+'\n'+'\n'.join(data)+'\n'+helpers+'\n'+'\n\n'.join(tails)+'\nend ChanTest.PenTransitionCounterexamples\n'
text=text.replace('(bars '+ 'false fs).getLast!', '(bars false fs).getLast (by decide)').replace('(bars true fs).getLast!', '(bars true fs).getLast (by decide)').replace('(bars false es).getLast!', '(bars false es).getLast (by decide)').replace('(bars true es).getLast!', '(bars true es).getLast (by decide)')
Path('Witnesses.lean').write_text(text)
