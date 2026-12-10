#!/usr/bin/env python3
import re
import sys
from pathlib import Path

ROOT = Path('/Volumes/AgentStorage/fm/tmp/fm-pre-2634-rebind-2746')
live_patterns = [
    r'^rust/src/bin/(x_|e_|b_|production_)[^/]*session[^/]*\.rs$',
    r'^rust/src/(economic_session|trading|funding_record)/',
    r'^rust/src/funding_record\.rs$',
    r'^trading_system/(live|execution)/',
    r'^trading_system/config/broker_config\.py$',
    r'^src/newchan/trading/',
    r'^tws_margin_check\.py$',
    r'^analysis/buy_28316_warrant\.py$',
]
secret_patterns = [
    r'\.(pem|key|p12|pfx|p8)$',
    r'(^|/)\.env(\.[^/]*)?$',
    r'(^|/)\.(envrc|netrc|npmrc|pypirc)$',
    r'(^|/)id_(rsa|ed25519|ecdsa|dsa)$',
    r'(^|/)(secrets?|credentials?)\.(json|ya?ml|toml|ini)$',
]
compiled = [('实盘下单与资金', re.compile(pattern)) for pattern in live_patterns]
compiled += [('密钥与凭证', re.compile(pattern, re.IGNORECASE)) for pattern in secret_patterns]
files = [
    ('verified_base..new_base', ROOT / 'name_status_verified_base_to_new_base.txt'),
    ('new_base..new_head', ROOT / 'name_status_new_base_to_new_head.txt'),
]
failures = []
for range_name, path in files:
    lines = path.read_text().splitlines()
    changed_paths = []
    for line in lines:
        fields = line.split('\t')
        if not fields:
            continue
        status = fields[0]
        if status.startswith(('R', 'C')) and len(fields) >= 3:
            changed_paths.extend(fields[1:3])
        elif len(fields) >= 2:
            changed_paths.append(fields[1])
    print(f'[{range_name}] changed_path_entries={len(changed_paths)}')
    matches = []
    for changed_path in changed_paths:
        for category, pattern in compiled:
            if pattern.search(changed_path):
                matches.append((category, changed_path, pattern.pattern))
    print(f'human_confirmation_matches={len(matches)}')
    for category, changed_path, pattern in matches:
        print(f'match category={category} path={changed_path} pattern={pattern}')
    if matches:
        failures.append(range_name)
print(f'verdict={"PASS" if not failures else "BLOCK"}')
sys.exit(0 if not failures else 1)
