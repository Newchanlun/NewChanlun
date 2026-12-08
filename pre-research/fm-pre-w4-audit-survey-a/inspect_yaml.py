import re, pathlib, json

base = pathlib.Path('/tmp/fm-pre-w4-audit-survey-a-src/formal_math')
yaml_text = (base / 'formalization.yaml').read_text(encoding='utf-8')
lines = yaml_text.splitlines()

entries = []
cur = None
for idx, line in enumerate(lines, 1):
    m = re.match(r'^- id:\s*["\']?(B-\d+)["\']?\s*$', line)
    if m:
        if cur:
            cur['end_line'] = idx - 1
            entries.append(cur)
        cur = {'id': m.group(1), 'start_line': idx, 'lines': [(idx, line)]}
    elif cur is not None:
        cur['lines'].append((idx, line))
if cur:
    cur['end_line'] = len(lines)
    entries.append(cur)

want = {f'B-{i}' for i in range(1, 15)}
out = []
for e in entries:
    if e['id'] not in want:
        continue
    info = {
        'id': e['id'],
        'start_line': e['start_line'],
        'end_line': e['end_line'],
        'title': None,
        'exact_proposition': None,
        'disposition': None,
        'delivery_state': None,
        'audit_status': None,
        'target_audit_status': None,
        'history_revision': None,
        'literal_lean_defs': [],
        'target_modules': [],
        'citations': [],
    }
    mode = None
    for lno, l in e['lines']:
        s = l.strip()
        for key in ['title', 'exact_proposition', 'disposition', 'delivery_state', 'audit_status', 'target_audit_status', 'history_revision']:
            if l.startswith(f'  {key}:'):
                val = l.split(':', 1)[1].strip()
                info[key] = val
                mode = key
                break
        else:
            if l.startswith('  literal_lean_defs:'):
                val = l.split(':', 1)[1].strip()
                if val.startswith('[') and val.endswith(']'):
                    info['literal_lean_defs'] = [x.strip().strip('"\'') for x in val[1:-1].split(',') if x.strip()]
                mode = 'literal_lean_defs'
            elif l.startswith('  target_modules:'):
                val = l.split(':', 1)[1].strip()
                if val.startswith('[') and val.endswith(']'):
                    info['target_modules'] = [x.strip().strip('"\'') for x in val[1:-1].split(',') if x.strip()]
                mode = 'target_modules'
            elif l.startswith('  citations:'):
                mode = 'citations'
            elif re.match(r'^  [a-zA-Z0-9_]+:', l):
                mode = None
            elif mode == 'literal_lean_defs' and l.startswith('    - '):
                info['literal_lean_defs'].append(l[6:].strip().strip('"\''))
            elif mode == 'target_modules' and l.startswith('    - '):
                info['target_modules'].append(l[6:].strip().strip('"\''))
            elif mode == 'citations' and l.startswith('    - cite:'):
                info['citations'].append(l.split(':', 1)[1].strip().strip('"\''))
            elif mode in ('exact_proposition', 'disposition', 'history_revision') and l.startswith('    '):
                info[mode] = (info[mode] or '') + ' ' + s
    out.append(info)

out_path = pathlib.Path('/Volumes/AgentStorage/fm/tmp/fm-pre-w4-audit-survey-a/yaml-b1-b14.json')
out_path.write_text(json.dumps(out, ensure_ascii=False, indent=2), encoding='utf-8')
print(f'Total entries in YAML: {len(entries)}; extracted B-1..B-14: {len(out)}')
for item in out:
    print(f"{item['id']} (L{item['start_line']}-{item['end_line']}): disp={item['disposition']} deliv={item['delivery_state']} audit={item['audit_status']} target={item['target_audit_status']} lit_defs={len(item['literal_lean_defs'])}")
