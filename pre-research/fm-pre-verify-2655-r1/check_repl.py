#!/usr/bin/env python3
"""核对文字预审报告里的每条「替换：」是否原样出现在 PR 头文件里。"""
import re, sys, glob
H = '/Volumes/AgentStorage/fm/tmp/fm-pre-verify-2655-r1/head/'
heads = {p.split('/')[-1]: open(p, encoding='utf-8').read() for p in glob.glob(H + '*.lean')}
def norm(s):
    s = s.replace('\\n', '\n')
    return re.sub(r'\s+', '', s)
for rep in sys.argv[1:]:
    text = open(rep, encoding='utf-8').read()
    cur = None
    found = miss = 0
    lines = text.split('\n')
    i = 0
    while i < len(lines):
        l = lines[i]
        m = re.match(r'## `formal_math/(?:Chan/Proofs|ChanTest)/(\S+\.lean)`', l)
        if m:
            cur = m.group(1)
        m2 = re.match(r'\s*替换：(.*)', l)
        if m2 and cur:
            buf = [m2.group(1)]
            j = i + 1
            while j < len(lines) and lines[j].startswith('  ') and not re.match(r'\s*(原句|替换)：', lines[j]) and not lines[j].lstrip().startswith('- 第'):
                buf.append(lines[j].strip()); j += 1
            rep_text = norm(' '.join(buf))
            body = norm(heads.get(cur, ''))
            if rep_text and rep_text in body:
                found += 1
            else:
                miss += 1
                print(f'MISS {rep.split("/")[-1]} {cur}: {" ".join(buf)[:160]}')
        i += 1
    print(f'{rep.split("/")[-1]} found={found} miss={miss}')
