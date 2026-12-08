import re, pathlib

root = pathlib.Path('/tmp/fm-pre-w4-audit-survey-a-src/formal_math')
dirs = ['Chan/Defs', 'Chan/Hypotheses', 'Chan/Proofs', 'ChanTest', 'ChanExplore', 'Chan/Audit']

patterns = {
    'B1_rules': r'\b(b1_|carryNineRule|noCapRule|sameLevelRule|cleanSplitRule|sameLevelSearchLeadRule|w11c_|w12_|w13_|witness_shortest_l0|witness_shortest_l1|witness_lead4)\w*',
    'B4_decomp': r'\b(ValidDecomp|IsLocalCanonical|IsGlobalCanonical|IsGlobalCanonicalBy|firstPoint|secondStrength\?|thirdPoint|054|case054|lesson54|doubleDecomp|twoDecomp)\w*',
    'B5_base': r'\b(BaseInterface|klineOverlapBase|tickBase|segmentBase|fractalDirectBase|BaseTag)\w*',
    'App2626_1_zone': r'\b(zZone|Center\.zone|\.zone\b|hull)\w*',
    'App2626_2_dir_parity': r'\b(parity|odd|even|CoarseDirPolicy|firstSegment|filter.*dir|dir.*filter|screen|alt.*dir)\w*',
    'App2626_3_old_scanner': r'\b(firstBreakOrExpand|firstOnlineBreakOrExpand|thirdAt|B4Counter|fixedFirstPair|hasExpansionAfter|departureIndex)\w*',
    'App2626_4_020_44': r'(020:44|020_44|lesson20|overlap.*upgrade|upgrade.*overlap|expandsWith|regroup|nonRegroup)',
    'App2626_5_54': r'(054|54课|lesson54|case054|g7|d2|g5)',
}

for name, pat in patterns.items():
    rx = re.compile(pat)
    hits = []
    for d in dirs:
        p = root / d
        if not p.exists():
            continue
        for f in sorted(p.rglob('*.lean')):
            rel = f.relative_to(root)
            for lno, line in enumerate(f.read_text(encoding='utf-8').splitlines(), 1):
                if re.match(r'^\s*(theorem|lemma|def|example|structure|inductive|abbrev)\s+', line) and rx.search(line):
                    hits.append(f'{rel}:{lno}: {line.strip()[:140]}')
    print(f'=== {name} ({len(hits)} decl hits) ===')
    for h in hits[:45]:
        print('  ', h)
    if len(hits) > 45:
        print(f'  ... ({len(hits)-45} more)')
