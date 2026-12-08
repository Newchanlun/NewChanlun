from pathlib import Path
import re
from sys import argv

src, out = map(Path, argv[1:])
def read(name):
    return (src / (name + '.lean')).read_text()
s, r = map(read, ('Fm21Stmts', 'Fm21StmtsRevised'))
close = 'end Chan.Proofs.LevelTowerBasics\n'
assert r.startswith(s.removesuffix(close))
assert r.endswith(close)
r = r.replace('同一原始切点在某层存在，按所给快照读取；另一层不存在时返回假。',
              '在当前快照的第 k 个切点行读取原始切点 j 是否存在；该行不存在时返回假。')
r = r.replace('就同一原始序号，若高层切点已经出现并在全部延拓中保持，低层也已出现且保持。',
              '对同一座塔快照中的同一原始切点，若高层已出现且在所有有限延拓中保持存在，低层也如此。这里的确认是切点存在读数的稳定性，不是 BlockRule.confirmed 的评分接口标志。')
(out / 'Fm21Stmts.lean').write_text(r)
w = read('Fm21Witnesses')
close = 'end ChanTest.LevelTowerWitnesses\n'
def content(name):
    body = read(name).split('namespace FM21Review.', 1)[1].split('\n', 1)[1]
    body = body.split('\nend FM21Review.', 1)[0]
    return re.sub(r'^(?:set_option|#print axioms).*\n?', '', body, flags=re.M).strip() + '\n'
j = content('Fm21Joined').replace('theorem verified', '''/-- 手给一条 24 段共端折线并选用不设上限规则，指定两行的塔合法且局部规范。
第一层原始切点为 [0,4,9,14,18,23]；在该层重起，局部切点 [0,4] 对应原始切点 [0,18]，随后停止。 -/
theorem verified''')
t = content('Fm21TwoTimes').replace('theorem lawful', 'private theorem lawful').replace('theorem both_finite', '''/-- 手给交替折线和延后底层确认的规则，逐一检查 0 至 10 段的局部规范读数。
同一原始切点 9 的接口标志在上层首次报真于第 9 段，在下层首次报真于第 10 段。 -/
theorem both_finite''')
prefix = w.removesuffix(close)
assert prefix + close == w
(out / 'Fm21Witnesses.lean').write_text(prefix + '\n' + j + '\nopen Chan.Proofs.InterfaceLaws\n\n' + t + '\n' + close)
