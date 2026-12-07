import json
from pathlib import Path
w=Path.cwd();f=w/'checkout/formal_math'; rows=json.loads(Path('logs/差集.json').read_text()); names=[r['key'] for r in rows if r['new']]
imps=['.'.join(p.relative_to(f).with_suffix('').parts) for root in ['Chan','ChanTest','ChanExplore','ChanChallenge','ChanDyn'] for p in (f/root).rglob('*.lean')]
t='module\nimport Lean\n'+''.join('import all '+n+'\n' for n in sorted(set(imps)))
t+='open Lean Meta Elab Command\nset_option maxHeartbeats 250000000 in\nrun_cmd liftTermElabM do\n  let names := '+ '#['+', '.join(json.dumps(n) for n in names)+']\n'
t+='''
  let env ← getEnv
  let mut found := 0
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx]!
    unless ["Chan","ChanTest","ChanChallenge","ChanExplore","ChanDyn"].contains m.getRoot.toString do continue
    if names.contains n.toString then
      found := found + 1
      let typ ← ppExpr ci.type
      IO.println s!"TYPE\\t{n}\\t{m}\\t{(toString typ).replace "\\n" " "}"
    let ts := ci.type.foldConsts (#[] : Array Name) fun k a => a.push k
    let mut ds := ts
    if let .defnInfo v := ci then ds := v.value.foldConsts ds fun k a => a.push k
    if let .inductInfo v := ci then ds := ds ++ v.ctors.toArray
    for k in ds.toList.eraseDups do
      if names.contains k.toString then
        IO.println s!"REF\\t{k}\\t{n}\\t{m}\\t{ts.contains k}\\t{ci.isTheorem}"
  IO.println s!"命中 {found}"
'''
Path('scripts/Probe.lean').write_text(t)
