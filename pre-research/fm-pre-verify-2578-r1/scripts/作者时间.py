from pathlib import Path
from datetime import datetime,timezone
import json
c=json.loads(Path('sources/pr.json').read_text())['commits'][0]
print(c['oid'],c['committedDate'])
for n in ['audit_checks.log','check_refs.log','devskim-results.sarif','devskim_gate.log','gates_meta.txt','gates.log']:
 p=Path('../fm-pre-decl-ledger-b/logs')/n
 print(n,datetime.fromtimestamp(p.stat().st_mtime,timezone.utc).isoformat())
