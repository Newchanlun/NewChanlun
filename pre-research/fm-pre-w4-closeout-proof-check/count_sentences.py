import re, pathlib

BASE = pathlib.Path('/Volumes/AgentStorage/fm/tmp/fm-pre-w4-closeout-proof-check/drafts')
DRAFTS = ['closeout-2622.md', 'closeout-2623.md', 'closeout-2624.md', 'closeout-2625.md']

def count_sentences(text):
    # Remove code fences and markdown tables
    lines = []
    in_code = False
    for line in text.splitlines():
        s = line.strip()
        if s.startswith('```'):
            in_code = not in_code
            continue
        if in_code:
            continue
        if s.startswith('|') and s.endswith('|'):
            continue
        if not s or s.startswith('#'):
            continue
        lines.append(s)
    joined = '\n'.join(lines)
    # Count Chinese period/question/exclamation sentences (。)
    # Note: quoted blockquotes may contain multiple 。; count all prose sentences ending in 。
    # Also handle lines that don't end in 。 (like URL bullets)
    sents = 0
    for ln in lines:
        c = ln.count('。')
        if c > 0:
            sents += c
        else:
            # e.g. link bullet line or header-like line
            if ln.startswith('* https://') or ln.startswith('- https://'):
                sents += 1
    return sents, len(lines)

for d in DRAFTS:
    txt = (BASE / d).read_text()
    print(f'=== {d} ===')
    # Split by ### sections
    parts = re.split(r'(?m)^(?=### )', txt)
    for p in parts:
        first_line = p.splitlines()[0]
        if not first_line.startswith('### '):
            continue
        sents, nlines = count_sentences(p)
        print(f'  {first_line}: ~{sents} 句 ({nlines} 非表非代码行)')
