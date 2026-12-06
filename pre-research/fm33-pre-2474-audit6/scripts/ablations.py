from pathlib import Path as P
s=P('build/research/ChanExplore/SegLandPatchEquiv.lean').read_text(); code=s[s.index('def observeBreakMain'):s.index('/-! ## 一、')]
out='import ChanTest.Step5CompareA\nopen Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order FM33.Table2474\nset_option maxHeartbeats 8000000\nset_option maxRecDepth 50000\n'
for n,old,new,eq in [
(2,'(turned || (p.start.pivot.extreme = tip && advances d.flip base price))','((turned || p.start.pivot.extreme = tip) && advances d.flip base price)','rows q79_upper = [(0,11,none)]'),
(4,'if kind = .noGap && advances d tip price then','if advances d tip price then','rows q81_1g = [(0,9,none)] ∧ rows q81_2g = [(0,9,none)]'),
(10,'if j = 0 then some (f, 0)','if j = 0 || true then some (f, 0)','rows q79_upper = [(0,3,some .noGap),(3,10,none)]'),
(13,'if r = .noGap then editConfirmOnce','if r = .noGap && false then editConfirmOnce','rows q79_lower = [(0,3,some .noGap),(3,8,some .noGap),(8,11,none)]'),
(17,'rest.inits.findSome? atTimeMain','((List.range ((rest.length - 1) / 2)).findSome? fun j => rest.inits.findSome? fun ys => (atTimeMain ys).filter (fun w => w.1 = 3 + 2*j))', '((rows ((FM33.Step5.CompareA.pV17Rw13).take 12)).head?.map Prod.fst) = some 0')]:
 assert code.count(old)==1
 if n==17: eq='(rows (FM33.Step5.CompareA.pV17Rw13.take 12)).head? = some (0,7,some .noGap) ∧ (rows FM33.Step5.CompareA.pV17Rw13).head? = some (0,3,some .secondFractal)'
 name='Probe'+str(n);out+=f'namespace {name}\nuniverse u\nvariable {{P : Type u}} [LinearOrder P]\n'+code.replace(old,new)+f'\ndef rows (xs : List (Pen ℚ)) := (segmentTrace .main xs 0).map fun s => (s.firstPen,s.firstPen+3+s.more.length,s.endedBy)\ntheorem checked : {eq} := by decide +kernel\nend {name}\n'
P('scripts/Ablations.lean').write_text(out)
