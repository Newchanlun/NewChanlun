"""R2 可选重验：比较 A 署名、全签名、定义摘录以及随包受审源码。"""
import os, sys, subprocess
from pathlib import Path
here = Path(__file__).resolve().parent
a = Path(sys.argv[1]).read_text()
def signature(src):
    start = src.index('theorem bridge2_yi_three_consolidations ')
    return src[start:src.index(' := by\n', start)]
mod = (here/'src/YiBridge.lean').read_text()
assert signature(a) == signature(mod)
assert a.index('namespace Scratch.W5M9') < a.index(signature(a))
assert mod.index('namespace Scratch.W5M9') < mod.index(signature(mod))
print('原 A 的 theorem 名及完整签名逐字相同：Scratch.W5M9.bridge2_yi_three_consolidations')
front = a.partition('/-! ## 四、第 1 项')[0]
premises = a[a.index('section Item4\n'):a.index('/-- [R(丙)] 桥 2 乙侧')]
assert (here/'ref/NineDraftA.lean').read_text() == front+premises+'end Item4\nend Scratch.W5M9\n'
print('A 读数器、行走、ruleBing、NineGeneric 摘录与原文件逐字相同')
rev = '95004c33882400f2cf3a0cca7ea2854e1e0ff771'
prefix = 'pre-research/fm-pre-2754-r2-nondegenerate-depth/bridge-nine/src/'
for file in sorted((here/'ref').glob('*.lean')):
    assert file.read_bytes() == subprocess.check_output(['git','-C',os.environ['NEWCHANLUN'],'show',rev+':'+prefix+file.name])
    print('冻结依赖一致：',file.name)
