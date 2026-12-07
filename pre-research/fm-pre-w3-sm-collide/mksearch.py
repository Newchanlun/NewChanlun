from pathlib import Path
p = Path(__file__).resolve().parent
src = (p/'formal_math/ChanTest/CleanSplitWitnesses.lean').read_text()
helper = src[src.index('def mkTowerOfCuts'):src.index('/-- 测试用规范塔构造器')]
header = '''import Collide
import ChanTest.Fm2555TrendReachabilityWitnesses
namespace Sweep
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Path Chan.Defs.Level Chan.Defs.Center Chan.Defs.Signal
'''
(p/'formal_math/Search.lean').write_text(header+helper+(p/'searchbody.inc.lean').read_text())

