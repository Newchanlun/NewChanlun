#!/usr/bin/env python3
"""按位置比较两份 Lean 文件的文档串块，统计改动处数。用法：doc_cmp.py A B"""
import re, sys, difflib

def blocks(src):
    res = []
    i, n = 0, len(src)
    while i < n:
        if src.startswith('/--', i) or src.startswith('/-!', i):
            depth, j = 1, i + 3
            while j < n and depth:
                if src.startswith('/-', j): depth += 1; j += 2
                elif src.startswith('-/', j): depth -= 1; j += 2
                else: j += 1
            # 取其后第一条非空行作锚
            rest = src[j:].lstrip('\n')
            anchor = rest.split('\n', 1)[0].strip()
            line = src.count('\n', 0, i) + 1
            res.append((anchor, src[i:j], line))
            i = j
            continue
        i += 1
    return res

a = blocks(open(sys.argv[1], encoding='utf-8').read())
b = blocks(open(sys.argv[2], encoding='utf-8').read())
am = {}
for anc, t, l in a: am.setdefault(anc, []).append(t)
changed = added = 0
for anc, t, l in b:
    olds = am.get(anc)
    if not olds:
        added += 1; print(f'ADDED  L{l}: {anc[:90]}')
    else:
        old = olds.pop(0)
        if old != t:
            changed += 1; print(f'CHANGED L{l}: {anc[:90]}')
removed = sum(len(v) for v in am.values())
print(f'blocks A={len(a)} B={len(b)} changed={changed} added={added} removed={removed}')
