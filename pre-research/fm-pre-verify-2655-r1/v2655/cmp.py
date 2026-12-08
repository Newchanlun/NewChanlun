#!/usr/bin/env python3
"""比较冻结侧与入库侧的常量表。"""
import re, sys
D = '/Volumes/AgentStorage/fm/tmp/fm-pre-verify-2655-r1/v2655/'

PRIV = re.compile(r'_private\.[A-Za-z0-9_.]+?\.0\.')
PROOF = re.compile(r'\._proof_\d+(_\d+)*')
def norm(s):
    return PROOF.sub('._proof_', PRIV.sub('', s))

def load(p):
    m = {}
    for line in open(p, encoding='utf-8'):
        line = line.rstrip('\n')
        if not line: continue
        parts = line.split('\t')
        name = parts[0]
        rec = {'kind': parts[1], 'priv': parts[2], 'red': parts[3], 'lps': parts[4], 'mod': parts[5],
               'type': norm(parts[6]), 'value': norm('\t'.join(parts[7:]))}
        m.setdefault(name, []).append(rec)
    return m

INTERNAL = re.compile(r'(^|\.)(_[^.]*|match_\d+|proof_\d+|eq_\d+|eq_def|_sunfold|_unary|_mutual|brecOn|below|binductionOn|casesOn|recOn|noConfusion\w*|ctorIdx|rec|ind|_cstage\d|_closed\w*)(\.|$)')
fz = load(D + 'dump-frozen.tsv')
rl = load(D + 'dump-real.tsv')
print(f'frozen names={len(fz)} real names={len(rl)}')
mism = []
internal_mism = 0
for n, fl in sorted(fz.items()):
    if INTERNAL.search(n):
        f = fl[0]; r = rl.get(n, [None])[0]
        if r is None or f['type'] != r['type'] or f['value'] != r['value']:
            internal_mism += 1
        continue
    if n not in rl:
        print(f'ONLY_FROZEN {n} {fl[0]["kind"]} {fl[0]["priv"]}')
        continue
    f, r = fl[0], rl[n][0]
    diffs = [k for k in ('kind', 'priv', 'red', 'lps', 'mod', 'type') if f[k] != r[k]]
    if f['kind'] == 'def' and f['value'] != r['value']:
        diffs.append('value')
    if diffs:
        mism.append((n, diffs, f, r))
print(f'internal(aux) constants differing or missing: {internal_mism}')
for n, diffs, f, r in mism:
    print(f'MISMATCH {n}: {diffs}')
    for k in diffs:
        if k in ('type', 'value'):
            print(f'   frozen {k}: {f[k][:400]}')
            print(f'   real   {k}: {r[k][:400]}')
        else:
            print(f'   {k}: {f[k]} -> {r[k]}')
pub_extra, priv_extra, internal_extra = [], [], []
for n, rr in sorted(rl.items()):
    if n in fz: continue
    r = rr[0]
    if INTERNAL.search(n):
        internal_extra.append((n, r))
    elif r['priv'] == 'priv=true':
        priv_extra.append((n, r))
    else:
        pub_extra.append((n, r))
print(f'real-only: public(non-internal)={len(pub_extra)} private={len(priv_extra)} internal={len(internal_extra)}')
for n, r in pub_extra:
    print(f'PUBLIC_EXTRA {n} {r["kind"]} {r["mod"]}')
for n, r in internal_extra:
    if r['priv'] != 'priv=true':
        print(f'INTERNAL_PUBLIC_EXTRA {n} {r["kind"]} {r["mod"]}')
# 公开定理计数（按模块）
from collections import Counter
c = Counter()
for n, rr in rl.items():
    r = rr[0]
    if r['priv'] == 'priv=false' and not INTERNAL.search(n):
        c[(r['mod'], r['kind'])] += 1
for k in sorted(c): print('COUNT', k, c[k])
