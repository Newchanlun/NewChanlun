from pathlib import Path
from geometry import witnesses
import re
root=Path('NEW4')
header="""import ChanExplore.NoCapUpperWitnesses
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Proofs.Fm10bExpandBranch ChanExplore.NoCapUpper
namespace Independent2477
"""
text=header+"""
def top0 {r : BlockRule.{0}} {base : AltSeq Int} (t : LevelTower r .firstSegment base) : Bool :=
  match t.stages? with
  | none => false
  | some (levels, top) => levels.zipIdx.all (fun e =>
      DeterministicBlocks r e.2 e.1.1.items e.1.2) && (r.ends levels.length top.items [] 0).isEmpty
def direct {r : BlockRule.{0}} {base : AltSeq Int} (t : LevelTower r .firstSegment base) := do
  let ms ← t.cuts.head?
  (ms.zip ms.tail).mapM fun (i,j) => BlockRule.coarsen base.items i j .firstSegment
def detail (xs : List (Seg Int)) (h : ScanHit Int) :=
  (h.branch == .viaExpand, h.k, h.z.stop, h.cutEnd, h.hasExp, CanSeedCenter xs h.z.stop,
   firstSeedFrom xs (h.k+1), hasSameSideExpansionAfter xs h.z h.side h.k)
def info (ys : List (Seg Int)) := do
  let s ← firstSeedFrom ys 0
  return (s, pullbackDep? ys s, (scanHitB? ys s false).map (detail ys),
    (onlineScanHitB? ys s false).map fun (t,h) => (t, detail (ys.take t) h))
"""
for n,v,m in witnesses():
 t='tower_'+n;base='zig_'+n
 text+=f"""example : (polyI ps_{n}).length = {len(v)-1} ∧
    Alternating (polyI ps_{n}) ∧ Joined (polyI ps_{n}) :=
  ⟨rfl, zigzag_alt_and_joined {base}⟩
example : ValidDecomp {t} = true ∧ IsLocalCanonical {t} = true ∧ top0 {t} = true := by decide +kernel
example : level1Of {t} = direct {t} := by rfl
#eval ("{n}", (direct {t}).bind info)
"""
(root/'WitnessChecks.lean').write_text(text+'end Independent2477\n')
s=Path('REPORT.source.md').read_text()
text=header
for line in s.split('### 4.2 ')[1].split('注：')[0].splitlines():
 if not line.startswith('| `tower_'):continue
 cols=[c.strip().strip('*').strip('`') for c in line.strip().strip('|').split('|')]
 t=re.search(r'tower_\w+',cols[0])[0];on=cols[1]=='在线'
 pred='Online' if on else 'Offline'; seed=1 if t=='tower_C9_b1_strict_exp' else 0
 vals=['none' if x=='none' else 'some '+x.replace('F','false').replace('T','true') for x in cols[2:]]
 assert len(vals)==8
 text+=f"example : (level1Of {t}).map (fun ys => evalAllCandidates{pred} ys {seed}) =\n  some [{', '.join(vals)}] := by rfl\n"
text+="""
-- 返回布尔次序：C13 命中扩展，现行 k+1 没有同侧后枢。
example : (level1Of tower_SL0_b2_b3_exp).any (fun ys =>
  (candC13StopSameSide ys 0 false).any (fun h =>
    h.branch == .viaExpand && h.k == 4 && h.z.stop == 4 &&
    !hasSameSideExpansionAfter ys h.z h.side h.k && hasExpFrom true ys h.z h.side h.z.stop)) = true := by decide +kernel
-- C9 严版见证的首次后核为什么变了
example : (level1Of tower_C9_b1_strict_exp).any (fun ys =>
  (scanHitB? ys 1 false).any (fun h => h.k == 4 && h.z.stop == 4 &&
    firstSeedFrom ys 4 == some 4 && firstSeedFrom ys 5 == some 7 &&
    !hasExpFrom false ys h.z h.side 4 && hasExpFrom false ys h.z h.side 5)) = true := by decide +kernel
end Independent2477
"""
(root/'CandidateChecks.lean').write_text(text)
