from ledger import *
for f,ss in S.items():
 if f.startswith('Baseline'):continue
 defs=[s for s in ss.values() if s['k'] not in ('theorem','example') and s['name'] not in ('frame_t','frame_f')]
 print(f, ' '.join(s['name'] for s in defs if not any(t['name']==s['name'] for tt in T.values() for t in tt.values())))
for f,ss in T.items():
 print(f,' '.join(s['name'] for s in ss.values() if s['k'] not in ('theorem','example') and not any(t['name']==s['name'] for tt in S.values() for t in tt.values())))
