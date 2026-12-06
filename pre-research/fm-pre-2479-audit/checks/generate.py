from pathlib import Path
import re,ast
new=Path('NEW4')
mods=['.'.join(p.relative_to(new).with_suffix('').parts) for p in sorted(new.rglob('*.lean'))]
q=Path('checks')
x=''.join('import '+m+'\n' for m in mods)+'import Lean\nopen Lean\nrun_elab do\n  let env ← getEnv\n  let ms := ['+', '.join('\x60'+m for m in mods)+']\n'
src=Path('../fm-pre-2476-audit/checks/AllAxioms.lean').read_text()
(q/'AllAxioms.lean').write_text(x+'  for (n, ci)'+src.split('  for (n, ci)')[1])
core=(new/'ChanExplore/BlockExtremeClass.lean').read_text()
h=core.split('theorem validBaseBlock_classify_possible',1)[1].split('/--',1)[0]
h=h.replace(' (hv : ValidBaseBlock blk)', ' (hne : blk ≠ []) (ha : Alternating blk) (hs : StrictSegs blk)').replace('(by intro h; have := hv.len_ge; simp [h] at this)', 'hne').replace('  have hne : blk ≠ [] := by intro h; have := hv.len_ge; simp [h] at this\n','').replace('hv.alt','ha').replace('hv.strict','hs')
preamble='import ChanExplore.UpperStageShape\nopen Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level\nopen ChanExplore.BlockExtreme ChanExplore.UpperStage\nnamespace Audit2479\n'
(q/'GeometryDomain.lean').write_text(preamble+'variable {P : Type _} [LinearOrder P]\ntheorem geometryOnly'+h+'\nend Audit2479\n')
g=preamble+'set_option maxRecDepth 10000\nset_option maxHeartbeats 2000000\n'
log=[]
rows=[l.split('|')[1:-1] for l in Path('REPORT.source.md').read_text().splitlines() if re.match(r'\| A\d\d \|',l)]
assert len(rows)==24
for row in rows:
 id,par,dr,hi,lo,net=[x.strip() for x in row[:6]]
 verts,cut=re.findall(r'\[[0-9,]+\]',row[9])[:2]
 pts=ast.literal_eval(verts); stop=ast.literal_eval(cut)[1]
 ps=pts[:stop+1]
 loc=lambda x:('bothEnds' if ps[-1]==x else 'start') if ps[0]==x else ('finish' if ps[-1]==x else 'interior')
 calc=['odd' if stop%2 else 'even','up' if ps[1]>ps[0] else 'down',loc(max(ps)),loc(min(ps)),'flat' if ps[0]==ps[-1] else ('aligned' if (ps[1]>ps[0])==(ps[-1]>ps[0]) else 'reversed')]
 m={'奇':'odd','偶':'even','向上':'up','向下':'down','首端':'start','尾端':'finish','内部':'interior','首尾并列':'bothEnds'}
 expected=[m[v] for v in (par,dr,hi,lo)]+[net.split('\x60')[1]]
 assert expected==calc,(id,expected,calc)
 nm=id.lower()
 g+=f'def {nm} := mkZigzag {verts} (by decide +kernel) (by decide +kernel)\n'
 g+=f'def t{nm} (r : BlockRule.{{0}}) := mkTower1 r {nm}.val (mkCutChain _ [0,{stop}] (by decide) (by decide) (by decide)) rfl (by decide +kernel)\n'
 g+=f'example : let xs := {nm}.val.items; let b := xs.extract 0 {stop}; validBaseBlockBool b = true ∧ classifyBlock b (by decide) = ⟨'+', '.join('.'+a for a in calc)+'⟩ := by decide +kernel\n'
 for r in ['rCarryNine','rNoCap']:
  t=f'(t{nm} {r})'
  g+=f'example : ValidDecomp {t} = true ∧ IsLocalCanonical {t} = true ∧ {t}.cuts = [[0,{stop}]] ∧ level1Of {t} = ((BlockRule.coarsen {nm}.val.items 0 {stop} .firstSegment).map fun x => [x]) := by decide +kernel\n'
 log.append(' | '.join([id,verts,cut,str((ps[0],ps[-1])),str((min(ps),max(ps))),','.join(calc)]))
(q/'Rows.lean').write_text(g+'end Audit2479\n')
Path('evidence/24类.txt').write_text('编号 | 底层顶点 | 切点 | 真实首尾 | 凸包 | 五元组\n'+'\n'.join(log)+'\n')
files=list((new/'ChanExplore').glob('*.lean'))
bans=['sorry','native_decide','axiom ','unsafe ','implemented_by','@[extern','admit']
out=[]
for f in files:
 s=f.read_text()
 out.append(str(f)+' '+str({k:s.count(k) for k in bans})+'\n声明 '+str(re.findall(r'^(private )?(?:theorem|lemma) ([^\s{(:]+)',s,re.M)))
pub={n for f in files for n in re.findall(r'^theorem ([^\s{(:]+)',f.read_text(),re.M)}
pv={n for f in files for n in re.findall(r'^private theorem ([^\s{(:]+)',f.read_text(),re.M)}
pr=set(re.findall(r'^#print axioms .*\.([^\s{(:]+)$',(new/'ChanExplore/AuditAxioms.lean').read_text(),re.M))
out+=['公开、私有、清单 '+str((len(pub),len(pv),len(pr))),'公开差集 '+str(pub^pr),'未列私有 '+', '.join(sorted(pv-pr))]
Path('logs/hygiene.log').write_text('\n'.join(out)+'\n')

