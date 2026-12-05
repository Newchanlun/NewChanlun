from pathlib import Path
s=Path('NEW4/ChanExplore/OldDoctrine.lean').read_text().split('private theorem segmentOfPens_endedBy')[0].split('namespace FM33.OldDoctrine\n',1)[1]
variants=[
('Init', [('⟨segDir, [], segDir,','⟨segDir, [], segDir.flip,'),('candExt [] segDir.flip pensAfterB','candExt [] segDir pensAfterB')]),
('AllPens',[('if p.dir ≠ segDir then\n      evalSecondSeqAux','if p.dir ≠ segDir then\n      if breachesExtreme segDir candExt p then .killedByNewExtreme else\n        evalSecondSeqAux')]),
('Oriented',[("if checkSecondTail elemsRev' then","if (match elemsRev' with | (ch,cl)::(bh,bl)::(ah,al)::_ => if segDir = .up then decide (bl < al ∧ bl < cl) else decide (ah < bh ∧ ch < bh) | _ => false : Bool) then")]),
('Gate',[('none => scanOneLoop cfg allPens segStart (cursor + 1) (st2.skipTrigger k) ps','none => if chunk.length < 3 then scanOneLoop cfg allPens segStart (cursor + 1) (st2.skipTrigger k) ps else none')]),
('Freeze',[("let st' := { st with frozenFirst := frozen' }","let st' := { st with frozenFirst := frozen'.take 0 }")]),
('Tail',[('let startIdx := max 1 st.lastChecked','let startIdx := max (max 1 st.lastChecked) (n - 7)')])
]
out='import ChanTest.Table2474Input\nopen FM33.Table2474\n'
for name,rs in variants:
    t=s
    for a,b in rs:
        assert t.count(a)==1,(name,a)
        t=t.replace(a,b)
    out+='namespace Audit'+name+'\n'+t+'end Audit'+name+'\n'
    out+='#eval show IO Unit from do\n  for (lab,_,v,_) in allCases do\n    let ps := pensOfRat (toRatList v)\n    for (g,orig) in [(true,runC8 ps 0),(false,runC8b ps 0)] do\n      let r := projSegs (Audit'+name+'.trace ⟨g⟩ ps 0)\n      if orig != r then IO.println s!"改变 '+name+' {lab} {g}"\n  IO.println "完毕 '+name+'"\n'
Path('tmp/PolicyProbe.lean').write_text(out)
