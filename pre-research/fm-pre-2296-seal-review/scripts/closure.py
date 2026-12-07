from pathlib import Path
import json,collections,subprocess
w=Path.cwd();rows=json.loads(Path('logs/逐键判定.json').read_text())
head=Path('scripts/Probe.lean').read_text().split('set_option maxHeartbeats')[0]
Path('scripts/Edges.lean').write_text(head+'''
set_option maxHeartbeats 300000000 in
run_cmd liftTermElabM do
  let env ← getEnv
  let project := fun n => Id.run do
    let some idx := env.getModuleIdxFor? n | return false
    let m := env.header.moduleNames[idx]!
    return ["Chan","ChanChallenge","ChanTest","ChanExplore","ChanDyn"].contains m.getRoot.toString
  for (n, ci) in env.constants.toList do
    unless project n do continue
    let mut ks := ci.type.foldConsts (#[] : Array Name) fun k a => a.push k
    if let .defnInfo v := ci then ks := v.value.foldConsts ks fun k a => a.push k
    if let .inductInfo v := ci then ks := ks ++ v.ctors.toArray
    for k in ks.toList.eraseDups do
      if project k then IO.println s!"{n}\\t{k}"
''')
p=subprocess.run(['bash','scripts/lean.sh','scripts/Edges.lean'],capture_output=True,check=True)
deps=collections.defaultdict(set);rev=collections.defaultdict(set)
for l in p.stdout.decode().splitlines():
 n,k=l.split('\t');deps[n].add(k);rev[k].add(n)
keys=set(json.loads(Path('checkout/formal_math/statement-lock.json').read_text()))
changed={r['key'] for r in rows};old=keys-changed;seen={n:None for n in sorted(changed)};q=collections.deque(seen)
while q:
 n=q.popleft()
 for m in sorted(rev[n]):
  if m not in seen:seen[m]=n;q.append(m)
out=[]
for n in sorted(old & set(seen)):
 path=[n]
 while seen[path[-1]] is not None:path.append(seen[path[-1]])
 out.append(' → '.join(path))
Path('logs/未变键依赖路径.txt').write_text('候选影响，不代表输出一定变化。每个锁值未变且可达的键列一条最短依赖链。\n'+'\n'.join(out)+'\n')
for k in ['Chan.Hypotheses.DivReturnsToCenterHyp']:
 ds={k};q=[k]
 while q:
  n=q.pop()
  for m in deps[n]-ds:ds.add(m);q.append(m)
 Path('logs/B17定义依赖.txt').write_text('\n'.join(sorted(ds))+'\n')
print('未变可达键',len(out),'B17项目依赖',len(ds))
