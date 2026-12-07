from pathlib import Path
from sys import argv
p = Path(__file__).resolve().parent
parts = ['module\npublic import Chan.Proofs.DirectionReadersCoupling\npublic import Chan.Defs.Signal.Points\n@[expose] public section\n']
for tag in ('F', 'N'):
    s = (p / f'Rhythm{tag}.lean').read_text()
    body = s[s.index('namespace Chan.Defs.Signal'):]
    body = body.replace('namespace Chan.Defs.Signal\n', f'namespace Chan.Defs.Signal.{tag}\n')
    body = body.replace('end Chan.Defs.Signal\n', f'end Chan.Defs.Signal.{tag}\n')
    if tag == 'F':
        body = body.replace('d.inducedCenter?', '(Decomposition.inducedCenter? d)')
    parts.append(body)
parts.extend((p / name).read_text() for name in argv[1:])
(p / 'formal_math/Collide.lean').write_text('\n'.join(parts))

