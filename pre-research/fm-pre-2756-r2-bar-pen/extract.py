"""只抽取原稿的执行定义和已有 K 线精化；三个目标的 sorry 不进模块。"""
from pathlib import Path
import sys
r=Path(sys.argv[1]).read_text().splitlines(keepends=True)
def sl(a,b):return ''.join(r[a-1:b])
text=('import Chan.Defs.Base.Pen\nimport Chan.Defs.Path.History\n'
      +sl(421,446).replace('open Chan.Defs.Path Chan.Defs.Limits','open Chan.Defs.Path')+'\nend Framework\nend Chan.Exec\n'
      +sl(782,876)+sl(883,928)+'\nend Layers\nend Chan.Exec\n')
Path(sys.argv[2]).write_text(text)
