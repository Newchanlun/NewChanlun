from pathlib import Path
import re
base=Path('..'); files=[Path(p) for p in (base/'files').read_text().splitlines()]
imports='\n'.join('import '+m for m in (base/'modules').read_text().splitlines())
ns=lambda p:re.search(r'^namespace (\S+)',p.read_text(),re.M)[1]
(base/'Axioms.lean').write_text(imports+'\n'+'\n'.join('#print axioms '+ns(p)+'.'+n for p in files for n in re.findall(r'^theorem (\w+)',p.read_text(),re.M))+'\n')
r=[imports,'open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Level Chan.Defs.Signal Chan.Defs.Dynamics','def stageSummary (d : Decomposition ℚ) := (d.depth, d.steps.length, d.marks, d.ledger.completed.length, (d.rule.ends d.depth d.steps [] 0).map Prod.fst, DeterministicBlocks d.rule d.depth d.steps d.marks, decide (d.steps.IsChain (fun a b => a.dir ≠ b.dir)))']
stages={'Fm83Consol':['w13aAStage'],'Fm83Return':['stageT []','(readerT 0 obsT).val','plainDecomp 0 (bookT [])','plainDecomp 1 (bookT [])'],'Fm83Nest':['crossingFrame.stage','absentLowerFrame.stage','actualLowerFrame.stage'],'Fm83NestLiteral':['topPre.stage','middlePre.stage','middleFull.stage'],'Fm83Turn':['frame0_hW1.stage','frame0_fullW1.stage','frame1_hW1.stage','frame1_fullW1.stage','frame0_fullW3.stage','frame1_fullW3.stage','frame0_hW2_noDiv.stage'],'Fm83Windows':['stage false','stage true','frame.stage','frameExtended.stage','w16PFrame.stage','w16EFrame.stage']}
for p in files:
 if p.stem not in stages:continue
 r+=['section','open '+ns(p)]
 for name in stages[p.stem]:
  r+=['#eval ("'+p.stem+' '+name+'",stageSummary ('+name+'))']
 r+=['end']
for p in files:
 names={'Fm84BasesAndRules':['segmentsTower','fractalTower'],'Fm84Pending':['finishedTower'],'Fm84TiedCuts':['tower']}.get(p.stem,[])
 for n in names:
  d=ns(p)+'.'+n;r+=['#eval ("'+n+'",'+d+'.cuts,ValidDecomp '+d+', IsLocalCanonical '+d+')']
r+=['open Chan.Audit.Cases.Fm85AuthorCases','def asZig (xs : List (Seg Nat)) := (decide (xs.IsChain (fun a b => a.dir ≠ b.dir)), decide (∀ p ∈ xs.zip xs.tail, p.1.zigEnd = p.2.zigStart))','#eval [asZig segs026,asZig segs026Strict,asZig segs043]','open Chan.Audit.Separation.Fm83Turn','#eval ((frame1_hW1.stage.ledger.completed).length,(frame1_fullW1.stage.steps.drop 7).map (fun s => (s.source.first,s.source.last,s.entry,s.exit)))','open Chan.Audit.Math.Fm83Return','#eval ((rawSeg [] 0).entry,(rawSeg [] 0).exit,priceT 0,priceT 8,priceT 9)','open Chan.Audit.Math.Fm83NestLiteral','#eval (chain.map (fun v => reprStr (v.level)),middleSpec.window.later.first,middleSpan.first)' ]
(base/'Figures.lean').write_text('\n'.join(r)+'\n')

