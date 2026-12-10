#!/usr/bin/env python3
import json
import sys
from pathlib import Path

path = Path('/Volumes/AgentStorage/fm/tmp/fm-pre-2634-rebind-2746/check_runs.json')
data = json.loads(path.read_text())
pages = data if isinstance(data, list) else [data]
runs = []
for page in pages:
    if isinstance(page, dict) and isinstance(page.get('check_runs'), list):
        runs.extend(page['check_runs'])
    elif isinstance(page, list):
        for item in page:
            if isinstance(item, dict) and isinstance(item.get('check_runs'), list):
                runs.extend(item['check_runs'])

required = ['ci-ok', 'DevSkim', 'formal-lab']
failures = []
print(f'total_check_runs={len(runs)}')
for name in required:
    selected = [run for run in runs if run.get('name') == name]
    print(f'[{name}] count={len(selected)}')
    if not selected:
        failures.append(f'{name} 不存在')
        continue
    for run in selected:
        app = run.get('app') or {}
        run_id = run.get('id')
        status = run.get('status')
        conclusion = run.get('conclusion')
        app_id = app.get('id')
        print(f'id={run_id} status={status} conclusion={conclusion} app.id={app_id} url={run.get("html_url")}')
        if status != 'completed' or conclusion != 'success' or app_id != 15368:
            failures.append(f'{name} check-run {run_id} 不满足 completed/success 且 app.id=15368')
print(f'verdict={"PASS" if not failures else "BLOCK_OR_WAIT"}')
for failure in failures:
    print(f'failure={failure}')
sys.exit(0 if not failures else 1)
