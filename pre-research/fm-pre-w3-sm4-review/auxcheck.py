from pathlib import Path
s=Path("Stmts.lean").read_text()
a=Path("formal_math/SealAux.lean").read_text()
def aux(x): return x[x.index('/-- 观察切点'):x.index('\nend\n')]
assert aux(a)==aux(s)
print('四个辅助定义和文档串逐字相同。')

