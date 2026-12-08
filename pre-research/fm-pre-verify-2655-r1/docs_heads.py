#!/usr/bin/env python3
"""打印文件里每个文档串块及其后的声明头（到 := 或 where 为止，最多 12 行）。"""
import sys
src = open(sys.argv[1], encoding='utf-8').read().split('\n')
i = 0
while i < len(src):
    l = src[i]
    if l.lstrip().startswith('/--') or l.lstrip().startswith('/-!'):
        start = i
        while '-/' not in src[i]:
            i += 1
        for k in range(start, i + 1):
            print(f'{k+1}: {src[k]}')
        j = i + 1
        cnt = 0
        while j < len(src) and cnt < 12:
            print(f'{j+1}: {src[j]}')
            if ':= by' in src[j] or src[j].rstrip().endswith(':=') or ' where' in src[j] or ':= ⟨' in src[j] or (':=' in src[j]):
                break
            j += 1; cnt += 1
        print('---')
    i += 1
