import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from build import root,runlean
p=root/'Research/ChanExplore/Greedy.lean'
r=runlean([root/'build/swap'],[f'--root={root}/Research',p])
print('旧规范研究文件对单改候选，退出码',r.returncode)
