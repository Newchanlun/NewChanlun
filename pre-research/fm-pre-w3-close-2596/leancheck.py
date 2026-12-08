import os, re, subprocess, sys
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
d=Path('/Volumes/AgentStorage/fm/tmp/fm-pre-w3-close-2596')
root=Path('/var/tmp/verify-2621-r1/formal_math')
work=Path('/var/tmp/fm-pre-w3-close-2596')
work.mkdir(exist_ok=True)
os.chdir(root)
out=work/'lib'
out.mkdir(exist_ok=True)
lean=str(Path.home()/'.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean')
deps=sorted((root/'.lake/packages').glob('*/.lake/build/lib/lean'))
os.environ['LEAN_PATH']=':'.join(str(x) for x in [out]+deps)
os.environ['LEAN_NUM_THREADS']='2'
mods=['Chan.Proofs.'+n for n in ['AltBasics','PenStateMachine','RhythmBlindDraft','RhythmBasics','RhythmTimelineBasics']]+['ChanTest.'+n for n in ['PenTransitionCounterexamples','PenStateMachineWitnesses','RhythmWitnesses','RhythmTimelineWitnesses']]
paths={}
needs={}
def visit(m):
    if m in paths: return
    p=Path(m.replace('.','/')+'.lean')
    paths[m]=p
    ms=re.findall(r'^(?:(?:public|private|meta|all) +)*import +((?:Chan(?:Test|Dyn)?)[.][\w.]+)',p.read_text(),re.M)
    needs[m]=set(ms)
    for x in ms: visit(x)
for m in mods: visit(m)
def build(m):
    f=out/paths[m].with_suffix('.olean')
    f.parent.mkdir(exist_ok=True,parents=True)
    subprocess.run([lean,'-o',f,paths[m]],check=True)
    print(m,flush=True)
done=set()
with ThreadPoolExecutor(max_workers=4) as pool:
    while len(done)<len(paths):
        ready=[m for m in paths if m not in done and needs[m]<=done]
        assert ready
        list(pool.map(build,ready))
        done.update(ready)
print('本仓模块数',len(done),flush=True)
names=[]
def add(p,n): names.extend(p+'.'+x for x in n.split())
# 三组及后续节点中说明和表格出现的名字，并补全统计涉及的整组定理
add('Chan.Defs.Base','PenOnlineState.code klineNormalize LocalFractal.range fractalEdge')
add('Chan.Defs.Signal','ConstructionOutcome constructionOutcome? inConstruction Rhythm rhythmAt? RhythmPolicy RhythmPolicy.latestPoint RhythmPolicy.active RhythmPolicy.latestActive Decomposition.reorigin? firstPointAt rhythmAnchor? rhythmTimeline?')
add('Chan.Proofs.PenStateMachine','oneEvent091 code_injective code_mem code_surjective_on state_cases state_reachable transition_allowed091 transition_from_up_extending transition_from_down_extending transition_realized state_persists transition_from_up_forming_normalized transition_from_down_forming_normalized transition_from_up_extending_not_down_forming_normalized transition_from_down_extending_not_up_forming_normalized')
add('Chan.Proofs.AltBasics','altSeq_dir_eq_iff_parity')
add('Chan.Proofs.RhythmBlindDraft','outF rhF outLeft outRight rhLeft rhRight outcomeEq insideEq rhythmEq')
for m in ['Chan.Proofs.RhythmBasics','Chan.Proofs.RhythmTimelineBasics','ChanTest.PenTransitionCounterexamples','ChanTest.PenStateMachineWitnesses','ChanTest.RhythmWitnesses','ChanTest.RhythmTimelineWitnesses']:
    sub=''
    cnt=0
    for l in paths[m].read_text().splitlines():
        if l.startswith('namespace ') and l[10:]!=m: sub=l[10:]+'.'
        if l.startswith('end '): sub=''
        if (a:=re.match(r'^theorem ([\w?]+)',l)):
            names.append(m+'.'+sub+a[1]);cnt+=1
    print(m,cnt,flush=True)
src=work/'Check.lean'
src.write_text('\n'.join('import '+m for m in mods)+'\n\n'+'\n'.join('#check @'+n for n in names)+'\n')
(d/'Check.lean').write_text(src.read_text())
subprocess.run([lean,'--version'],check=True)
with (d/'签名.txt').open('w') as f:
    subprocess.run([lean,src],stdout=f,stderr=subprocess.STDOUT,check=True)
print('#check',len(names),flush=True)
