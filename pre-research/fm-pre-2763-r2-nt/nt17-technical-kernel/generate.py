#!/usr/bin/env python3
"""从同一控制价及插值公式生成具体 Lean 证书源；不使用运行日志，也不生成任何 olean。"""
import argparse
from pathlib import Path
from fractions import Fraction as F
cli=argparse.ArgumentParser(description=__doc__)
cli.add_argument('--out',type=Path,required=True,help='生成到空目录')
dest=cli.parse_args().out
if dest.exists() and any(dest.iterdir()): cli.error('输出目录不为空')
dest.mkdir(parents=True,exist_ok=True)
def nine(a,b,e): return [a,b]*4+[e]
body=nine(26,40,30)+nine(38,28,36)+nine(26,40,29)+[30,26,30,4,27,5,8]+nine(5,10,7)+nine(12,6,9)+nine(5,10,8)
hist=[40]+body+[28,3,6,3,6,3,6,3,6,2]+[42-min(p,39) for p in body+nine(28,7,11)]+[32]
def line(a,b,n): return [a+F(b-a,n)*i for i in range(n)]
q = [39]+line(39,40,3)
for a,b in zip(hist,hist[1:]):
    d=F(1 if a<b else -1,16); x=b-2*d;y=b-3*d
    q+=line(a,x,4)+line(x,y,4)+line(y,b,4)
q+=[32,32-F(1,16)]
def price(x): return str(x.numerator) if x.denominator==1 else f'(mkRat {x.numerator} {x.denominator})'
def ls(l): return '['+', '.join(l)+']'
def blocks(f,name,typ,vals,size):
    for j in range(0,len(vals),size):
        print(f'def {name}{j//size} : List {typ} := {ls(vals[j:j+size])}',file=f)
    print(f'def {name} : List {typ} := '+' ++ '.join(name+str(i) for i in range((len(vals)+size-1)//size)),file=f)
head='''module
public import Reference
@[expose] public section
namespace Technical.Kernel
open Chan.Defs Chan.Defs.Order Chan.Defs.Base Chan.Defs.Alt
set_option maxRecDepth 200000
set_option maxHeartbeats 0
'''
with (dest/'Data.lean').open('w') as f:
    print(head,file=f)
    print('def s (i : Nat) (q : ℚ) := MergedBar.singleton (point q) i\ndef bInit : MergedBar ℚ := ⟨point 39, ⟨0,1,by decide⟩,0,0⟩',file=f)
    bars=['bInit']+[f's {i} {price(q[i])}' for i in range(2,len(q))]
    blocks(f,'bars','(MergedBar ℚ)',bars,36)
    for i in range(427):
        c=4+4*i;k='top' if i%2==0 else 'bottom'
        print(f'def f{i} : LocalFractal ℚ := ⟨{c-2}, {bars[c-2]}, {bars[c-1]}, {bars[c]}, .{k}, by decide +kernel⟩',file=f)
    blocks(f,'fs','(LocalFractal ℚ)',[f'f{i}' for i in range(427)],30)
    print('end Technical.Kernel',file=f)
with (dest/'Pieces.lean').open('w') as f:
    print(head.replace('public import Reference','public import Data'),file=f)
    print('def r0 : RetainedFractal ℚ := ⟨f0,none,by simp⟩',file=f)
    for i in range(426):
        print(f'def r{i+1} : RetainedFractal ℚ := ⟨f{i+1},some f{i},by simp only [Option.mem_some_iff]; rintro _ rfl; decide +kernel⟩',file=f)
        print(f'def p{i} : Pen ℚ := ⟨r{i},r{i+1},rfl⟩',file=f)
    print('def ps426 : List (Pen ℚ) := []',file=f)
    for i in reversed(range(426)): print(f'def ps{i} := p{i} :: ps{i+1}',file=f)
    for i in range(142):
        a=3*i; reason='(some .noGap)' if i<141 else 'none'
        app=f'segmentOfPens {a} {reason} [p{a},p{a+1},p{a+2}]'
        print(f'def g{i} : Segment ℚ := ({app}).get (by decide +kernel)',file=f)
    print('def gs142 : List (Segment ℚ) := []',file=f)
    for i in reversed(range(142)): print(f'def gs{i} := g{i} :: gs{i+1}',file=f)
    print('end Technical.Kernel',file=f)
with (dest/'Trace.lean').open('w') as f:
    print(head.replace('public import Reference','public import Walk\npublic import Pieces'),file=f)
    print('theorem w141 : segmentTrace.walkMain ps0 (423 + ·) ps423 285 = gs141 := by decide +kernel',file=f)
    for i in reversed(range(141)):
        a=3*i;z=426-i
        l=ls([f'p{x}' for x in range(a,a+6)])
        print(f'''theorem w{i} : segmentTrace.walkMain ps0 ({a} + ·) ps{a} {z} = gs{i} := by
  have sel : ps{a}.inits.findSome? atTimeMain = some (3,.noGap,2,p{a+3},0) :=
    firstPrefix (r := ps{a+6}) (l := {l}) (by decide +kernel)
  exact (walk_step ps0 ps{a} ps{a+3} {a} {z-1} 2 p{a+3} g{i} sel rfl rfl).trans
    (congrArg (g{i} :: ·) w{i+1})''',file=f)
    print('theorem trace_eq : segmentTrace .main ps0 0 = gs0 := w0\nend Technical.Kernel',file=f)
with (dest/'Grid.lean').open('w') as f:
    print(head.replace('public import Reference','public import Data\npublic import Repair'),file=f)
    def tree(a,b):
        if b-a==1:return f'f{a}'
        m=(a+b)//2
        return f'(if i<{m} then {tree(a,m)} else {tree(m,b)})'
    print(f'def pivotAt (i : Nat) : LocalFractal ℚ := {tree(0,427)}',file=f)
    print('''theorem index_eq : (List.range 427).map pivotAt = fs := by decide +kernel
theorem pivot_time : ∀ i : Fin 427, (pivotAt i.val).first = 2 + 4*i.val := by decide +kernel
theorem noRepair :
    penPivots.penRepair .preferEarlier (fun a b => decide (ValidPenPair oldPenRule bars a b)) fs none fs = none := by
  apply repair_full pivotAt 427 index_eq
  · intro i hi j hj h
    have h1 := pivot_time ⟨i,hi⟩
    have h2 := pivot_time ⟨j,hj⟩
    dsimp only at h1 h2
    omega
  · intro i hi j hj he
    have hv := of_decide_eq_true he
    have h := hv.2.1
    have h1 := pivot_time ⟨i,hi⟩
    have h2 := pivot_time ⟨j,hj⟩
    dsimp only at h1 h2
    omega
end Technical.Kernel''',file=f)

with (dest/'Edges.lean').open('w') as f:
    print(head.replace('public import Reference','public import Data\npublic import Stack'),file=f)
    print('def edge (a b : Fk) := decide (ValidPenPair oldPenRule bars a b)\ndef good (x y : Fk) : Prop := y.kind ≠ x.kind ∧ edge x y = true',file=f)
    for i in range(426):
        print(f'theorem e{i} : f{i+1}.kind ≠ f{i}.kind ∧ edge f{i} f{i+1} = true := by decide +kernel',file=f)
    print('theorem chain426 : ([f426] : List Fk).IsChain good := List.isChain_singleton _',file=f)
    for i in reversed(range(426)):
        if i==425: print('def tail426 : List Fk := [f426]',file=f)
        print(f'def tail{i} := f{i} :: tail{i+1}',file=f)
        print(f'theorem chain{i} : tail{i}.IsChain good := List.isChain_cons_cons.mpr ⟨e{i},chain{i+1}⟩',file=f)
    print('theorem fs_chain : fs.IsChain good := chain0\ntheorem anchor_eq : anchorOf edge fs = fs := anchor_complete _ _ fs_chain\nend Technical.Kernel',file=f)
