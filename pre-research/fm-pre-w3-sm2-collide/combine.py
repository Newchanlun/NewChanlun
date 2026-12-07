from pathlib import Path
s=Path('TimelineF.lean').read_text()
out=s.split('namespace Chan.Defs.Signal')[0]
for side in ['F','N']:
    s=Path('Timeline'+side+'.lean').read_text()
    b=s[s.index('namespace Chan.Defs.Signal'):]
    # 只作命名空间隔离及字段记号的消歧。
    b=b.replace('namespace Chan.Defs.Signal','namespace Chan.Defs.Signal.'+side)
    b=b.replace('end Chan.Defs.Signal','end Chan.Defs.Signal.'+side)
    b=b.replace('d.reorigin?', 'Decomposition.reorigin? d')
    out+=b+'\n'
Path('Comparison.lean').write_text(out+Path('Proofs.txt').read_text())
