import subprocess,yaml,re,json
from pathlib import Path
rows=yaml.safe_load(Path('checkout/formal_math/formalization.yaml').read_text())
s=' '.join(x['history_revision'] for x in rows if x['id'] in ['B-1','B-4','B-7','B-13','B-19'])
paths=sorted(p for p in Path('checkout/formal_math').rglob('*.lean') if p.relative_to('checkout/formal_math').parts[0] in ['Chan','ChanTest','ChanDyn','ChanExplore','ChanChallenge'])
mods=['.'.join(p.relative_to('checkout/formal_math').with_suffix('').parts) for p in paths]
full=sorted(set(re.findall(r'(?:ChanTest|Chan)(?:\.[a-zA-Z_0-9?]+)+',s)))
cand=set(re.findall(r'(?<![a-zA-Z0-9_.])(?:[a-zA-Z][a-zA-Z0-9_]*\??)(?![a-zA-Z0-9_.])',s))
shorts=sorted(cand-{'Chan','ChanTest','Type','Int','a','b','c','s','n','k','w','u','j','i','xs','3x3'})
shorts=[v for v in shorts if len(v)>1 and v not in mods and not re.fullmatch(r'[BCFLOPRSUW][\d\-]*[a-z]?|[a-f0-9]{20,}',v)]
out=['import Lean']+['import '+m for m in mods]+['open Lean Elab Command','run_cmd do','  let env ← getEnv']
out+=['  for s in '+json.dumps(full)+' do','    let n := s.toName','    if env.contains n then logInfo m!"声明 {s}" else','      if env.header.moduleNames.contains n then logInfo m!"模块 {s}" else throwError m!"没有声明或模块 {s}"']
out+=['  let all := (env.constants.toList.map Prod.fst).filter (fun n => n.getRoot == `Chan || n.getRoot == `ChanTest)','  for s in '+json.dumps(shorts)+' do','    let suffix := all.filter fun n => (match n with | .str _ x => x == s | _ => false)','    let found := suffix.filter fun n => (toString n).startsWith "Chan"','    logInfo m!"简称 {s}: {found}"']
Path('scripts/全条目.lean').write_text('\n'.join(out)+'\n')
