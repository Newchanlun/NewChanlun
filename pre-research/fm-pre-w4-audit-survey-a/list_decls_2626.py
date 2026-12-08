import re, pathlib

root = pathlib.Path('/tmp/fm-pre-w4-audit-survey-a-src/formal_math')
files = [
    'Chan/Defs/Center/Center.lean',
    'Chan/Proofs/Fm10bExpandBranch.lean',
    'Chan/Proofs/ScanLoopTight.lean',
    'ChanTest/Closeout2320Regressions.lean',
    'ChanTest/Closeout2320Witnesses.lean',
    'ChanTest/CleanSplitWitnesses.lean',
    'ChanTest/SameLevelSearchLeadWitnesses.lean',
    'ChanTest/Fm2555CasesWitnesses.lean',
    'ChanTest/Fm2555StructureWitnesses.lean',
    'ChanTest/Fm2555MatrixAndExtraWitnesses.lean',
]

for rel in files:
    p = root / rel
    print(f'=== {rel} ===')
    for lno, line in enumerate(p.read_text(encoding='utf-8').splitlines(), 1):
        if re.match(r'^(theorem|def|abbrev|structure|inductive)\s+', line):
            print(f'  L{lno}: {line.strip()[:140]}')
