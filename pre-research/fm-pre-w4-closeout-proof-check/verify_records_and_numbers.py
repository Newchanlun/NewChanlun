import json, re, pathlib

BASE = pathlib.Path('/Volumes/AgentStorage/fm/tmp/fm-pre-w4-closeout-proof-check')
DRAFTS = ['closeout-2622.md', 'closeout-2623.md', 'closeout-2624.md', 'closeout-2625.md']

# Load all fetched GH json files
gh = {}
for p in (BASE / 'gh').glob('*.json'):
    obj = json.loads(p.read_text())
    if isinstance(obj, dict):
        gh[p.stem] = obj

# Map comment id -> (source_file, body, url)
comment_map = {}
for name, obj in gh.items():
    for c in obj.get('comments', []):
        url = c.get('url', '')
        m = re.search(r'issuecomment-(\d+)', url)
        cid = m.group(1) if m else str(c.get('id', ''))
        comment_map[cid] = (name, c.get('body', ''), url)

print('=== URL & COMMENT ID CHECK ===')
url_pat = re.compile(r'https://github\.com/Newchanlun/NewChanlun/(issues|pull)/(\d+)(#issuecomment-(\d+))?')
for d in DRAFTS:
    txt = (BASE / 'drafts' / d).read_text()
    urls = sorted(set(url_pat.findall(txt)))
    print(f'[{d}] {len(urls)} distinct GH URLs:')
    for kind, num, frag, cid in urls:
        if cid:
            if cid in comment_map:
                src, body, _ = comment_map[cid]
                expected_src = f"{'issue' if kind=='issues' else 'pr'}-{num}"
                ok = (src == expected_src)
                print(f'  OK={ok} {kind}/{num}#issuecomment-{cid} (found in {src}, len={len(body)})')
            else:
                print(f'  MISSING! {kind}/{num}#issuecomment-{cid}')
        else:
            print(f'  ISSUE/PR link: {kind}/{num}')

print('\n=== PR #2635 & #2643 BINDING VERIFICATION ===')
pr2635_r5 = comment_map['7506975931'][1]
pr2635_rebind = comment_map['7507508432'][1]
pr2643_r2 = comment_map['7509883246'][1]
pr2643_rebind = comment_map['7510632725'][1]

print('--- PR 2635 R5 ---')
for line in pr2635_r5.splitlines():
    if any(k in line for k in ['head_sha', 'base_sha', 'base_branch', 'patch-id', 'patch_id']):
        print(' ', line)
print('--- PR 2635 rebind ---')
for line in pr2635_rebind.splitlines():
    if any(k in line for k in ['verified_head', 'new_head', 'verified_base', 'new_base', 'base_branch', 'patch_id', 'patch-id']):
        print(' ', line)
print('--- PR 2643 R2 ---')
for line in pr2643_r2.splitlines():
    if any(k in line for k in ['head_sha', 'base_sha', 'base_branch', 'patch-id', 'patch_id']):
        print(' ', line)
print('--- PR 2643 rebind ---')
for line in pr2643_rebind.splitlines():
    if any(k in line for k in ['verified_head', 'new_head', 'verified_base', 'new_base', 'base_branch', 'patch_id', 'patch-id']):
        print(' ', line)

print('\n=== SQUASH COMMITS FROM PR JSON ===')
for prn in ['pr-2635', 'pr-2643']:
    mc = gh[prn].get('mergeCommit', {})
    print(f'  {prn}: mergeCommit={mc}')

print('\n=== CHECK IDENTICAL PR #2635 & #2643 BLOCKS ACROSS DRAFTS ===')
def extract_section(txt, header, next_header):
    i = txt.index(header)
    j = txt.index(next_header, i)
    return txt[i:j].strip()

b22 = extract_section((BASE/'drafts'/'closeout-2622.md').read_text(), '### 入库与核验记录', '### 证明阶梯读数')
b23 = extract_section((BASE/'drafts'/'closeout-2623.md').read_text(), '### 入库与核验记录', '### 证明阶梯读数')
b24 = extract_section((BASE/'drafts'/'closeout-2624.md').read_text(), '### 入库与核验记录', '### 证明阶梯读数')
b25 = extract_section((BASE/'drafts'/'closeout-2625.md').read_text(), '### 入库与核验记录', '### 证明阶梯读数')
print('2622 == 2623:', b22 == b23)
print('2622 == 2624:', b22 == b24)
# Check PR #2635 sub-block in 2625 vs 2622
p35_22 = b22[:b22.index('#### [PR #2643]')].strip()
p35_25 = b25[:b25.index('[PR #2643]')].strip()
print('2625 PR#2635 block == 2622 PR#2635 block:', p35_22 == p35_25)

print('\n=== CHECK UNBACKTICKED OR PARTIAL LEAN NAMES ===')
for d in DRAFTS:
    txt = (BASE / 'drafts' / d).read_text()
    # strip self-check table
    body = txt[:txt.index('### 自查表')]
    # find tokens with Chan. or ChanTest. not enclosed in backticks
    no_bt = re.sub(r'`[^`]+`', '', body)
    hits = re.findall(r'\bChan(?:Test)?\.[A-Za-z0-9_.\'?]+', no_bt)
    # also find identifiers with underscores outside backticks and URLs
    no_url = re.sub(r'https?://\S+', '', no_bt)
    und = re.findall(r'\b[A-Za-z][A-Za-z0-9]*_[A-Za-z0-9_\']+\b', no_url)
    print(f'[{d}] unbackticked Chan.*={hits}, unbackticked underscore_ids={und}')
