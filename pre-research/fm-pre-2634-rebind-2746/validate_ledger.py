#!/usr/bin/env python3
import json
import sys
from collections import Counter
from pathlib import Path

ROOT = Path('/var/tmp/fm-pre-2634-rebind-2746/evidence')
merged_bytes = (ROOT / 'ledger_new_head.jsonl').read_bytes()
base_bytes = (ROOT / 'ledger_new_base.jsonl').read_bytes()
verified_added_bytes = (ROOT / 'verified_ledger_added.txt').read_bytes()
merged = merged_bytes.decode('utf-8').splitlines()
base = base_bytes.decode('utf-8').splitlines()
verified_added = verified_added_bytes.decode('utf-8').splitlines()

failures = []
rows = []
for index, line in enumerate(merged, 1):
    try:
        row = json.loads(line)
    except Exception as exc:
        failures.append(f'第 {index} 行不是合法 JSON：{exc}')
        continue
    if not isinstance(row, dict) or not isinstance(row.get('name'), str):
        failures.append(f'第 {index} 行缺少字符串 name 字段')
        continue
    rows.append((index, line, row))

print(f'merged_lines={len(merged)}')
print(f'base_lines={len(base)}')
print(f'verified_added_lines={len(verified_added)}')
print(f'expected_merged_lines={len(base) + 123}')
if len(base) != 882:
    failures.append(f'new_base 台账行数为 {len(base)}，不是 882')
if len(merged) != len(base) + 123 or len(merged) != 1005:
    failures.append(f'new_head 台账行数为 {len(merged)}，不等于 new_base 行数加 123 或 1005')
if len(rows) != len(merged):
    failures.append('存在无法取得合法 name 的台账行')

names = [row['name'] for _, _, row in rows]
order_violations = []
for (previous_index, _, previous), (current_index, _, current) in zip(rows, rows[1:]):
    if not previous['name'] < current['name']:
        order_violations.append((previous_index, current_index, previous['name'], current['name']))
print(f'name_order_violations={len(order_violations)}')
for violation in order_violations[:20]:
    print(f'order_violation={violation!r}')
if order_violations:
    failures.append('name 字段不是严格升序或存在重名')

position = 0
missing_base = []
for base_index, base_line in enumerate(base, 1):
    while position < len(merged) and merged[position] != base_line:
        position += 1
    if position == len(merged):
        missing_base.append(base_index)
        break
    position += 1
print(f'base_subsequence_missing_count={len(missing_base)}')
if missing_base:
    failures.append(f'new_base 台账行未原样按相对次序保留，首个缺失行号 {missing_base[0]}')

verified_counter = Counter(verified_added)
remaining = []
for line in merged:
    if verified_counter[line] > 0:
        verified_counter[line] -= 1
    else:
        remaining.append(line)
unexpected_verified = []
for line, count in verified_counter.items():
    if count:
        unexpected_verified.extend([line] * count)
remaining_counter = Counter(remaining)
base_counter = Counter(base)
base_not_remaining = base_counter - remaining_counter
extra_remaining = remaining_counter - base_counter
print(f'verified_additions_not_consumed={sum(verified_counter.values())}')
print(f'base_rows_not_matched_in_remainder={sum(base_not_remaining.values())}')
print(f'extra_rows_beyond_base_and_verified={sum(extra_remaining.values())}')
if any(verified_counter.values()):
    failures.append('部分已验收新增行未在新台账中出现')
if base_not_remaining:
    failures.append('扣除已验收新增行后，部分 new_base 原行未保留')
if extra_remaining:
    failures.append('新台账含非 new_base 且非已验收新增行的额外行')

try:
    expected = sorted(base + verified_added, key=lambda line: json.loads(line)['name'])
    exact_sorted_match = expected == merged
except Exception as exc:
    expected = []
    exact_sorted_match = False
    failures.append(f'构造期望台账失败：{exc}')
print(f'exact_sorted_merged_match={str(exact_sorted_match).lower()}')
if not exact_sorted_match and expected:
    for index, (actual_line, expected_line) in enumerate(zip(merged, expected), 1):
        if actual_line != expected_line:
            print(f'first_exact_merge_mismatch_line={index}')
            break
    failures.append('新台账不等于 new_base 全部原行加 123 条已验收新增行后按 name 排序的结果')

print(f'json_parse_valid={str(len(rows) == len(merged)).lower()}')
print(f'verdict={"PASS" if not failures else "BLOCK"}')
for failure in failures:
    print(f'failure={failure}')
sys.exit(0 if not failures else 1)
