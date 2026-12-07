from pathlib import Path
p=Path('formal_math/Collision.lean').read_text()
s=p[p.index('namespace Chan.Defs.Signal.N'):]
Path('formal_math/Compare.lean').write_text('module\npublic import Chan.Defs.Signal.RhythmTimeline\n@[expose] public section\n'+s)
