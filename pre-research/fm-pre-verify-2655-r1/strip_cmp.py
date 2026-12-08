#!/usr/bin/env python3
"""去掉文档串与模块说明后比较两份 Lean 文件。用法：strip_cmp.py A B"""
import re, sys, difflib

def strip(src: str) -> list[str]:
    out = []
    i = 0
    n = len(src)
    buf = []
    while i < n:
        if src.startswith('/--', i) or src.startswith('/-!', i):
            depth = 1
            j = i + 3
            while j < n and depth:
                if src.startswith('/-', j):
                    depth += 1; j += 2
                elif src.startswith('-/', j):
                    depth -= 1; j += 2
                else:
                    j += 1
            i = j
            continue
        buf.append(src[i]); i += 1
    text = ''.join(buf)
    lines = [l.rstrip() for l in text.split('\n')]
    return [l for l in lines if l.strip() != '']

a = strip(open(sys.argv[1], encoding='utf-8').read())
b = strip(open(sys.argv[2], encoding='utf-8').read())
d = list(difflib.unified_diff(a, b, sys.argv[1], sys.argv[2], lineterm='', n=1))
print('\n'.join(d) if d else 'IDENTICAL(去文档串、去空行后)')
