from pathlib import Path
import json,re
v=json.load(open('short.json'))
r=Path('Reachability.lean').read_text().split('def path')[0]
r+="def path : List Int := "+str(v['px'])+'\n'
src=Path('Reachability.lean').read_text()
r+=src[src.index('def seg ('):src.index('def rule :')]
r+='''def rule : BlockRule.{0} := carryNineRule {CarryNineParams.default with timing := .seeded, entry := .requireEntry}
def row : CutChain base.items.length := ⟨'''+str(v['row'])+''',by decide,by decide,by decide⟩
def row2 : CutChain base.items.length := ⟨[0,86],by decide,by decide,by decide⟩
def tower : LevelTower rule .firstSegment base := ⟨⟨[row,row2],by decide⟩,by decide,by decide⟩
def xs := (((tower.stages?).get (by decide)).1[1]'(by decide)).1.items
def a := (Center.window? xs 0 3).get (by decide)
def b := (Center.window? xs 4 9).get (by decide)
def f : Finished xs := ⟨0,11,by decide,[a,b],by decide,by decide,by decide⟩
def led : StageLedger rule 1 xs [0,11] where
  validMarks := by decide
  price i := DirectedEndpoints.fromSeg xs[i.val]
  legal := by decide
  completed := [f]
  aligned := by decide
  centers := [a,b]
  chronological := by decide
  actual := by decide
  respectsCuts := by decide
  accounts := by decide
  origin := 11
  originBounded := by decide
'''
r+=src[src.index('def cert ('):src.index('def withDir')].replace('ms = [0]','ms = [0,11]')
p=Path('formal_math/Chan/Defs/Signal/Points.lean').read_text()
orig=p[p.index('def firstPoint ('):p.index('/-- 下跌趋势完成处')].replace('Decomposition P','Decomposition Int').replace('StrengthJudge P','StrengthJudge Int')
r+=orig.replace('def firstPoint (','def modified (read : Nat → Option Dir) (').replace('fun connector =>','fun _ =>').replace('connector.dir = closing','read i = some closing')
r+='''theorem flipReachable : extracted.isSome = true ∧ d.steps[3]?.map Seg.dir = some .up ∧
    d.closingDir? 3 = some .down ∧ d.steps[3]?.bind Seg.priceDir? = some .down ∧
    firstPoint d (fun _ _ _ _ => true) .up 11 = false ∧
    modified d.closingDir? d (fun _ _ _ _ => true) .up 11 = true ∧
    modified (fun i => d.steps[i]?.bind Seg.priceDir?) d (fun _ _ _ _ => true) .up 11 = true := by decide
theorem canon : IsCanonical tower = true ∧ ValidDecomp tower = true := by decide +kernel
#print axioms canon
#print axioms flipReachable
end Audit2320Trend
'''
Path('ReachableTrend.lean').write_text(r.replace('namespace Audit2320\n','namespace Audit2320Trend\n'))
