from pathlib import Path
import re
out=open('Regressions.lean','w')
def emit(s):print(s,file=out)
emit('''import Chan.Defs.Signal.Points
import Chan.Defs.Level.CarryNine
import Chan.Defs.Level.Canonical
import Chan.Defs.Level.SameLevel
import Chan.Defs.Level.NoCap
import Chan.Defs.Alt.Zigzag
import Chan.Defs.Path.History
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order Chan.Defs.Path Chan.Defs.Signal
namespace AuditRegression
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
def mk (d : Dir) (lo hi : Int) (i : Nat) (h : lo ≤ hi := by decide) : Seg Int :=
  let r : Bar Int := ⟨lo,hi,h⟩
  match d with
  | .up => ⟨.up,r,⟨i,i,le_rfl⟩,lo,hi,⟨le_rfl,h⟩,⟨h,le_rfl⟩⟩
  | .down => ⟨.down,r,⟨i,i,le_rfl⟩,hi,lo,⟨h,le_rfl⟩,⟨le_rfl,h⟩⟩
def empty : AltSeq Int := ⟨[],by decide⟩
def par := CarryNineParams.default
def seeded := carryNineRule {par with timing := .seeded}
def carry := carryNineRule par
def sameR := sameLevelRule 0 noCapRule
def permit (stop : Nat) : BlockRule.{0} where
  rank _ _ _ i j := if i == 0 && j == stop then some 0 else none
  confirmed _ _ _ _ _ := false
def checkDir (xs : List (Seg Int)) (i : Nat) := xs[i]?.map Seg.dir
def yes : StrengthJudge Int := fun _ _ _ _ => true
''')
source=Path('Fm10cSeparation.lean').read_text()
def seq(n,rows,down=False):
 if isinstance(rows,str):
  rows=[(d,int(l),int(h)) for d,l,h in re.findall(r'\(\.(up|down),\s*(\d+),\s*(\d+)\)',rows)]
 else:
  rows=[('down' if (i+down)%2 else 'up',*p) for i,p in enumerate(rows)]
 emit(f'def {n} : List (Seg Int) := ['+', '.join(f'mk .{d} {l} {h} {i}' for i,(d,l,h) in enumerate(rows))+']')
for n in ['zigPair','zigSingle','w8aSteps','w8bSteps','w9bNine','w9cSteps','w9dSteps','w10aSteps','w11aSteps','w11bSteps','w11cSteps','w11dSteps','w17bSingle','w17bPrior','w19aSteps','w19bSteps','w20aSteps']:
 seq(n,re.search(r'def '+n+r' : List Seg :=\s*segments (\[.*?\])',source,re.S)[1])
for n,c,h,t in [('w17a',8,15,11),('w18',3,28,20)]:
 rows=[(40,50)]*3+[(20,40),(10,25),(5,20),(10,20),(c,20),(c,h),(t,h)]
 seq(n,rows)
 if n=='w17a':seq('w17sell',[(60-b,60-a) for a,b in rows],True)
for gap in (False,True):
 for high in (29,40):
  seq(f'q{int(gap)}{high}',[(10,20)]*3+([(25,30),(26,30),(26,high)] if gap else [(10,30),(22,30),(22,high)]),True)
seq('phaseSeq',[(0,5)]+[(10,20)]*3+[(30,40)]*3,True)
seq('sellTouch',[(30,35)]+[(10,20)]*3+[(15,22)])
emit('def bounce := w20aSteps ++ [mk .up 8 18 5]\ndef gapBounce := w20aSteps ++ [mk .up 9 18 5]')
def assertion(n,prop,proof='by decide'):emit(f'theorem {n} : {prop} := {proof}')
def anyz(xs,i,j,expr):return f'((Center.window? {xs} {i} {j}).any fun z => {expr})'
def decom(n,xs,centers,stop=0,origin=0,depth=0):
 zs=[]
 for i,j in centers:
  z=f'{n}z{i}';emit(f'def {z} := (Center.window? {xs} {i} {j}).get (by decide)');zs.append(z)
 zz='['+', '.join(zs)+']';rs=f'(permit {stop})'; marks=f'[0,{stop}]' if stop else '[0]'
 if stop:emit(f'def {n}F : Finished {xs} := ⟨0,{stop},by decide,{zz},by decide,by decide,by decide⟩')
 emit(f'''def {n}L : StageLedger {rs} {depth} {xs} {marks} where
  validMarks := by decide
  price i := DirectedEndpoints.fromSeg {xs}[i.val]
  legal := by decide
  completed := {f'[{n}F]' if stop else '[]'}
  aligned := by decide
  centers := {zz}
  chronological := by decide
  actual := by decide
  respectsCuts := by decide
  accounts := by decide
  origin := {origin}
  originBounded := by decide
def {n} : Decomposition Int := ⟨{depth},{rs},{xs},{marks},{n}L,checkDir {xs},by intros; rfl⟩''')
emit('def readAt (h : List Nat) (i : Nat) : Option Nat := if i = 0 then (if h.contains 2 then none else some 10) else if i = 1 then some 20 else none')
assertion('w1','RevisionCount.measure [0,1] [2] [0,1] (by decide) (fun _ => 0) readAt = ⟨1,some 0⟩')
assertion('w4mirror','(dualAltSeq empty).items = []')
emit('theorem w4unique (x : AltSeq Int) (h : x.items = []) : x = empty := by cases x; cases h; rfl')
assertion('w5a','(zigPair[0]?.map Seg.zigEnd) ≠ (zigPair[1]?.map Seg.zigStart)')
emit('def single : Zigzag Int := ⟨⟨zigSingle,by decide⟩,by decide⟩\ntheorem w5b (z : Zigzag Int) (h : z.toAltSeq = single.toAltSeq) : z = single := by cases z; cases h; rfl')
assertion('w7','¬ Laminar [(3,3)] ∧ ¬ Laminar [(1,4),(3,2)]')
for lr,d in [('a','up'),('b','down')]:
 x=f'w8{lr}Steps';assertion('w8'+lr,anyz(x,0,3,f'decide (z.third{"Buy" if lr=="a" else "Sell"}Event {x}[3]! {x}[4]!)').replace('[3]!','[3]').replace('[4]!','[4]')+' = true ∧ '+anyz(x,0,4,f'z.destroyed {x}')+' = true')
assertion('w9b','seeded.rank 0 (w9bNine.take 3) [] 0 3 = some 0 ∧ seeded.confirmed 0 (w9bNine.take 3) [] 0 3 = false ∧ seeded.preferred 0 w9bNine [] 0 3 = false')
assertion('w9c','(carryNineRule {par with entry := .requireEntry}).rank 0 w9cSteps [] 0 10 = some 2 ∧ blockExtWithin 9 w9cSteps = true ∧ BlockLengthBounded (carryNineRule {par with entry := .requireEntry}) 9 0 w9cSteps [] 0 = false')
assertion('w9d','DeterministicBlocks sameR 0 w9dSteps [0] = true')
assertion('w9dTail','(sameR.ends 0 w9dSteps [] 0).isEmpty = true ∧ (sameR.ends 0 w9dSteps [] 1).isEmpty = false')
emit('def bottom := Stage.bottom (⟨w10aSteps,by decide⟩ : AltSeq Int)')
assertion('w10a','((bottom.ascend .firstSegment [0,4,7]).map (fun p => p.2.items.map Seg.dir)) = some [.up,.up]')
assertion('w10b','seeded.rank 0 w9bNine [] 0 3 = some 0 ∧ seeded.preferred 0 w9bNine [] 0 3 = false ∧ seeded.preferred 0 w9bNine [] 0 9 = true ∧ seeded.rank 0 w9bNine [0] 3 6 = some 0 ∧ seeded.rank 0 w9bNine [3,0] 6 9 = some 0')
assertion('w11a','nineAt w11aSteps 0 = false ∧ carry.rank 0 w11aSteps [] 0 9 = some 0 ∧ carry.confirmed 0 w11aSteps [] 0 9 = true')
assertion('w11b','firstSeedFrom w11bSteps 0 = some 1 ∧ carry.rank 0 w11bSteps [] 0 4 = some 0')
assertion('w11c','carry.rank 0 w11cSteps [] 0 3 = some 0')
assertion('w11d','carry.rank 0 w11dSteps [] 0 7 = some 2')
for g,l in [(0,'a'),(1,'b')]:
 expr=lambda h:anyz(f'q{g}{h}',0,3 if g else 4,f'TrendFormingProspect q{g}{h} [z] .up 6')
 assertion('w14'+l,expr(40)+' = true ∧ '+expr(29)+' = false')
for n,s in [('w17a','Buy'),('w17sell','Sell'),('w18','Buy')]:
 decom(n+'D',n,[(0,3),(4,7)],8,8,1)
 assertion(n+'Point',f'isFirst{s} {n}D yes 8 = true ∧ isSecond{s} {n}D yes 10 = true'+ (' ∧ secondStrength? w18D yes .up 10 = some .intermediate' if n=='w18' else ''))
decom('sing','w17bSingle',[(0,3)],4,0,1)
assertion('w17bFake','classifyTrend singF = some .consolidation ∧ isFirstBuy sing yes 4 = false')
decom('priorD','w17bPrior',[(1,4),(5,8)],9,9,1)
assertion('w17bPriorGate','isFirstBuy priorD (fun _ _ i j => decide (i=0 ∧ j=8)) 9 = false ∧ isFirstBuy priorD (fun _ _ i j => decide (i=4 ∧ j=8)) 9 = true')
for name,side,s in [('w19a','down','Sell'),('w19b','up','Buy')]:
 for k in [0,1]:decom(name+str(k),name+'Steps',[(0,3)],depth=k)
 assertion(name,f'isThird{s} {name}1 4 = false ∧ isPseudoThird{s} {name}0 4 = false ∧ {name}0z0.thirdShapeAt .{side} {name}Steps 2 = true')
for i in [3,4]:decom('w19c'+str(i),'w8aSteps',[(0,i)])
assertion('w19c','isThirdBuy w19c3 5 = false ∧ isPseudoThirdBuy w19c3 5 = false ∧ isThirdBuy w19c4 5 = false ∧ isPseudoThirdBuy w19c4 5 = true')
for n,s,k in [('touch','w20aSteps',5),('reversal','bounce',5),('gapRev','gapBounce',5),('touchSell','sellTouch',5)]:decom(n,s,[(1,k)],origin=0 if n in ['touch','reversal'] else 1)
assertion('w20a','isOscillationBuy touch 5 = true ∧ isConfirmedOscillationBuy touch 5 = false ∧ isConfirmedOscillationBuy reversal 5 = true')
assertion('w20b','isOscillationBuy gapRev 5 = true ∧ isConfirmedOscillationBuy gapRev 5 = true')
assertion('w20c','isOscillationSell touchSell 5 = true ∧ isConfirmedOscillationSell touchSell 5 = false')
assertion('w2','sampleCandidatesOn (fun _ => true) (fun (xs : List Nat) => min xs.length 2) [] [[],[0],[1]] = [0,1] ∧ min ([0,0] : List Nat).length 2 = 2')
emit('theorem w2exact (x : PendingCandidates (fun (xs : List Nat) => min xs.length 2) [] (fun _ => True)) : 2 ∈ x.values := (x.exactImage _).mpr ⟨[0,0],trivial,by decide⟩')
assertion('w3','((SmallModel.compress ([⟨10,20,by decide⟩,⟨20,30,by decide⟩] : List (Bar Int))).cells.map (fun b => (b.lo.val,b.hi.val))) = [(0,1),(1,2)]')
emit('def row : CutChain 6 := ⟨[2,5],by decide,by decide,by decide⟩\ndef nested : NestedCuts 6 := ⟨[row,row],by decide⟩')
assertion('w6','¬ row.anchoredZero ∧ nested.rows.length = 2')
emit('theorem w6empty (c : CutChain 6) : c.marks ≠ [] := c.nonempty')
assertion('w9a','BlockRule.coarsen [mk .up 10 20 0] 0 5 .firstSegment = none')
emit('def upper := (((Stage.bottom (⟨w9bNine,by decide⟩ : AltSeq Int)).ascend .firstSegment [0,3,6,9]).get (by decide)).2.items')
assertion('w12','sameR.rank 1 upper [] 0 3 = none ∧ (sameLevelRule 1 seeded).rank 0 w9bNine [] 0 9 = some 2 ∧ (sameLevelRule 1 seeded).rank 1 upper [] 0 3 = some 0')
assertion('w13','noCapRule.rank 0 w8bSteps [] 0 4 = some 0 ∧ noCapRule.rank 0 w11cSteps [] 0 3 = none')
decom('phaseD','phaseSeq',[(1,4),(4,7)],origin=1)
assertion('w15','phaseAt phaseD 7 = some .oscillation ∧ phaseAt phaseD 8 = none ∧ phaseAt phaseD 0 = none')
emit('''def refZone : Bar Int := ⟨10,20,by decide⟩
def test16 (gap actual : Bool) (xs : List (Seg Int)) (p : Int × Int) :=
  BreakoutRetest .up refZone xs 2 (fun _ => some p) gap actual
def twoGap := [mk .up 22 30 0,mk .down 25 30 1]
def wick : Seg Int := ⟨.up,⟨15,30,by decide⟩,⟨0,0,le_rfl⟩,15,18,by decide,by decide⟩
def twoWick := [wick,mk .down 25 30 1]''')
assertion('w16','([false,true].all fun gap => [false,true].all fun act => !(test16 gap act twoGap (22,30))) = true ∧ test16 true true twoWick (15,18) = false ∧ test16 true false twoWick (15,18) = true')
emit('end AuditRegression')
