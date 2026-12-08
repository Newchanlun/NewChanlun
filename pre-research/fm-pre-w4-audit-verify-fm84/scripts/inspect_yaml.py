import yaml, sys
with open('/var/tmp/fm-pre-w4-audit-verify-fm84/repo/formal_math/formalization.yaml', 'r', encoding='utf-8') as f:
    data = yaml.safe_load(f)

items = data if isinstance(data, list) else data.get('items', data.get('groups', []))
if isinstance(data, dict):
    for k, v in data.items():
        if isinstance(v, list) and v and isinstance(v[0], dict) and 'id' in v[0]:
            items = v
            break

wanted = {f'B-{i}' for i in range(24, 41)} | {'B-17'}
for it in items:
    if it.get('id') in wanted:
        print(f"=== {it['id']} ===")
        for k in ['title', 'target_modules', 'disposition', 'delivery_state', 'audit_status', 'target_audit_status', 'literal_lean_defs', 'exact_proposition']:
            print(f"  {k}: {it.get(k)}")
