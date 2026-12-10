#!/usr/bin/env python3
"""从 w4graph.tsv 算承重定理：公开定理经由私有与辅助常量传递后，被多少条其他公开定理引用。"""
import re, sys, collections, json
rows = {}
for line in open('/home/workspace/fm/tmp-work/w4/tmp/w4graph-final.tsv', encoding='utf-8'):
    parts = line.rstrip('\n').split('\t')
    if len(parts) < 2: continue
    n, mod = parts[0], parts[1]
    used = [u for u in (parts[2].split(',') if len(parts) > 2 and parts[2] else [])]
    isdef = n.startswith('D:')
    if isdef: n = n[2:]
    rows[n] = (mod, used, isdef)
AUX = re.compile(r'(\._proof_|\.eq_\d+|\.match_\d+|\.proof_\d+|\._simp_|\._unary|\.eq_def|\._sunfold|\.induct)')
def public_thm(n):
    return (n in rows and not rows[n][2] and not n.startswith('_private') and not AUX.search(n))
pub = [n for n in rows if public_thm(n)]
memo = {}
def reach(n, stack=()):
    # 返回 n 经由非公开节点可达的公开定理集合（不含 n 自己）
    if n in memo: return memo[n]
    out = set()
    for u in rows.get(n, ('', [], False))[1]:
        if u == n or u in stack: continue
        if public_thm(u): out.add(u)
        elif u in rows and not rows[u][2] or (u in rows and u.startswith('_private')):
            out |= reach(u, stack + (n,))
    memo[n] = out
    return out
sys.setrecursionlimit(100000)
users = collections.defaultdict(set)
for t in pub:
    for u in reach(t):
        users[u].add(t)
mod = {n: rows[n][0] for n in rows}
res = []
for t in pub:
    us = users.get(t, set())
    cross = {u for u in us if mod[u] != mod[t]}
    cmods = {mod[u] for u in cross}
    res.append((len(cross), len(cmods), len(us), t, mod[t]))
res.sort(reverse=True)
print('public theorems', len(pub))
for r in res[:40]:
    print(r)
json.dump([{'thm': r[3], 'module': r[4], 'users_total': r[2], 'users_other_modules': r[0], 'user_modules': r[1]} for r in res], open('/home/workspace/fm/tmp-work/w4/exit/loadbearing-final.json', 'w'), ensure_ascii=False, indent=0)
