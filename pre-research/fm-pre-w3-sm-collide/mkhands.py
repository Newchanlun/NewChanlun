from pathlib import Path
p = Path(__file__).resolve().parent
segs = (p/'searchbody.inc.lean').read_text().split('def walk')[0]
header = '''import Collide
namespace HandCases
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Path Chan.Defs.Level Chan.Defs.Center Chan.Defs.Signal
set_option maxRecDepth 16384
'''
(p/'formal_math/Hands.lean').write_text(header+segs+(p/'hands.inc.lean').read_text())

