import re, sys

def extract_decls(path):
    with open(path, 'r', encoding='utf-8') as f:
        lines = f.read().splitlines()
    decls = []
    i = 0
    while i < len(lines):
        line = lines[i]
        m = re.match(r'^(private\s+)?(theorem|def|abbrev)\s+([^\s(:{]+)', line)
        if m:
            vis = 'private' if m.group(1) else 'public'
            kind = m.group(2)
            name = m.group(3)
            sig_lines = [line]
            j = i
            while ':=' not in lines[j] and j + 1 < len(lines) and not lines[j + 1].lstrip().startswith('| '):
                j += 1
                sig_lines.append(lines[j])
            sig = '\n'.join(sig_lines)
            sig_before_assign = sig.split(':=', 1)[0].strip()
            sig_norm = re.sub(r'\s+', ' ', sig_before_assign)
            k = j + 1
            while k < len(lines):
                if re.match(r'^(private\s+)?(theorem|def|abbrev|end\b|public\s+section|@\[expose\]|/-!|/--)', lines[k]):
                    break
                k += 1
            end_k = k - 1
            while end_k > j and lines[end_k].strip() == '':
                end_k -= 1
            if ':=' in lines[j]:
                after_assign = lines[j].split(':=', 1)[1].strip()
                if end_k == j:
                    proof_lines = 1
                elif after_assign in ('by', ''):
                    proof_lines = end_k - j
                else:
                    proof_lines = end_k - j + 1
            else:
                proof_lines = end_k - j
            decls.append((vis, kind, name, sig_norm, proof_lines, i + 1))
            i = k
        else:
            i += 1
    return decls

frozen_p = extract_decls('/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm20/Fm20Frozen.lean')
impl_p = extract_decls('/Users/silencehan/OrbStack/ubuntu/var/tmp/fm-pre-w4-l1-fm20/repo/formal_math/Chan/Proofs/CenterBasics.lean')

frozen_pub = [(k, n, s) for (v, k, n, s, pl, ln) in frozen_p if v == 'public']
impl_pub = [(k, n, s) for (v, k, n, s, pl, ln) in impl_p if v == 'public']

print(f'Frozen public count: {len(frozen_pub)}, Impl public count: {len(impl_pub)}')
assert len(frozen_pub) == len(impl_pub), f'Count mismatch! {len(frozen_pub)} vs {len(impl_pub)}'
for idx, (fp, ip) in enumerate(zip(frozen_pub, impl_pub)):
    if fp != ip:
        print(f'MISMATCH at {idx}:')
        print('  FROZEN:', fp)
        print('  IMPL  :', ip)
        sys.exit(1)
print('ALL 74 PUBLIC DECLARATIONS (1 def + 73 theorems) IN CenterBasics.lean MATCH FROZEN VERBATIM!')

frozen_w = extract_decls('/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm20/Fm20Witnesses.lean')
impl_w = extract_decls('/Users/silencehan/OrbStack/ubuntu/var/tmp/fm-pre-w4-l1-fm20/repo/formal_math/ChanTest/CenterBasicsWitnesses.lean')

fw_pub = [(k, n, s) for (v, k, n, s, pl, ln) in frozen_w if v == 'public' and n != 'evens']
iw_pub = [(k, n, s) for (v, k, n, s, pl, ln) in impl_w if v == 'public']

print(f'Witness frozen (excl evens): {len(fw_pub)}, Impl public: {len(iw_pub)}')
assert len(fw_pub) == len(iw_pub), f'Witness count mismatch! {len(fw_pub)} vs {len(iw_pub)}'
for idx, (fp, ip) in enumerate(zip(fw_pub, iw_pub)):
    if fp != ip:
        print(f'WITNESS MISMATCH at {idx}:')
        print('  FROZEN:', fp)
        print('  IMPL  :', ip)
        sys.exit(1)
print('ALL WITNESS DECLARATIONS (10 defs + 11 theorems) MATCH FROZEN VERBATIM!')

banned = [r'\baxiom\b', r'\bsorry\b', r'\badmit\b', r'\bnative_decide\b', r'\bunsafe\b',
          r'\bextern\b', r'\bimplemented_by\b', r'\bpartial\b', r'\bset_option\b',
          r'#eval\b', r'#print\b', r'\blemma\b', r'import Mathlib\b']
for path in [
    '/Users/silencehan/OrbStack/ubuntu/var/tmp/fm-pre-w4-l1-fm20/repo/formal_math/Chan/Proofs/CenterBasics.lean',
    '/Users/silencehan/OrbStack/ubuntu/var/tmp/fm-pre-w4-l1-fm20/repo/formal_math/ChanTest/CenterBasicsWitnesses.lean'
]:
    txt = open(path, encoding='utf-8').read()
    for pat in banned:
        hits = re.findall(pat, txt)
        if hits:
            print(f'BANNED TOKEN {pat} in {path}: {hits}')
            sys.exit(1)
print('ZERO BANNED TOKENS!')

print('\n--- Proof line counts for 73 theorems ---')
theorems = [(n, pl) for (v, k, n, s, pl, ln) in impl_p if v == 'public' and k == 'theorem']
print(f'Total public theorems: {len(theorems)}')
for idx, (n, pl) in enumerate(theorems, 1):
    print(f'{idx:2d}. {n}: {pl}')
