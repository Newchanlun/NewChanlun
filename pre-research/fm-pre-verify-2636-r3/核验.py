from pathlib import Path
from subprocess import check_output, run
from difflib import unified_diff
from collections import Counter
import re

base = '6ee0c9cdf6ba31283d94883f2830aa833cde8109'
head = 'dc50ea726ed52eeab5741b63b15dc9564ddc0634'
repair = '5fcbf7e0f791338c39fb43daa7b1d026b3334321'
mirror = 'origin/wip/fm-pre-research-mirror'

def git(*args):
    return check_output(['git', *args])

def names(*args):
    return git(*args).decode().splitlines()

assert Path.cwd() == Path('/var/tmp/fm-pre-verify-2636-r3')
assert names('rev-parse', 'HEAD') == [head]
print('head/base/merge-base', head, base, *names('merge-base', head, base))
patch = git('diff', base, head)
print('git diff | git patch-id --stable', check_output(['git','patch-id','--stable'],input=patch).decode().strip())
added = set(names('diff','--diff-filter=A','--name-only',base,head))
assert added == set(names('diff','--name-only',base,head))
drafts = [('fm80', 'd9fc2f635cec070c26258716b18c7093a7df091f'),
          ('fm81', '779ee5c3261570cc1d1286224e1334973bbbb214'),
          ('fm82', 'f166def29868cd2c2c5ff03d04868f6b3bfb1ec8')]
checked = set()
same = Counter()
for group, rev in drafts:
    run(['git','merge-base','--is-ancestor',rev,mirror],check=True)
    prefix = f'pre-research/fm-pre-w4-audit-draft-{group}/draft/'
    files = names('ls-tree','-r','--name-only',rev,prefix)
    print('草稿', group, rev, prefix, len(files))
    for f in files:
        path = f.removeprefix(prefix)
        assert path not in checked and path in added
        checked.add(path)
        old = git('show',f'{rev}:{f}')
        new = git('show',f'{head}:{path}')
        if old == new:
            same[group] += 1
            print('相同',path)
            continue
        old_lines = old.decode().splitlines(keepends=True)
        new_lines = new.decode().splitlines(keepends=True)
        print('不同',path)
        print(''.join(unified_diff(old_lines,new_lines,'草稿',head,n=0)),end='')
assert checked == added
print('逐文件计数',len(checked),'相同',sum(same.values()),dict(same),'不同',len(checked)-sum(same.values()))
print('构建对象 formal_math',repair, *names('rev-parse',repair+':formal_math'))
print('当前对象 formal_math',head, *names('rev-parse',head+':formal_math'))
assert git('rev-parse',repair+':formal_math') == git('rev-parse',head+':formal_math')

# 从留档的实际构建命令取根，不从 PR 正文生成根。
log = git('show','eb76dbb93bc405489ce365d21337264c9c8148d7:pre-research/fm-pre-verify-2636-r2/local-rebuild.log').decode()
print(log,end='')
roots = re.search(r'lake build --wfail (.*?) 2>&1',log).group(1).split()
osc = 'Chan.Audit.Separation.Fm82Oscillation'
src = Path('formal_math')
def imports(module):
    raw = src.joinpath(*module.split('.')).with_suffix('.lean').read_text()
    # 只读导入头，去掉注释再识别 import，以免把文档内的示例计为边。
    while re.search(r'/-((?!/-|-/)[\s\S])*?-/',raw):
        raw = re.sub(r'/-((?!/-|-/)[\s\S])*?-/', '',raw)
    tokens = re.sub(r'--[^\n]*','',raw).split()
    mods = ['module','prelude','public','meta','all']
    i, result = 0, []
    while i < len(tokens) and tokens[i] in mods + ['import']:
        if tokens[i] == 'import':
            i += 1
            dep = tokens[i]
            assert re.fullmatch(r'\w+(?:\.\w+)*',dep), (module,dep)
            result.append(dep)
        i += 1
    return result

seen, external = set(), set()
todo = roots.copy()
while todo:
    m = todo.pop()
    if m in seen:
        continue
    seen.add(m)
    for child in imports(m):
        if src.joinpath(*child.split('.')).with_suffix('.lean').exists():
            todo.append(child)
        else:
            assert not child.startswith('Chan'), (m,child)
            external.add(child)
print('七个本机目标', *roots, sep='\n')
print('Oscillation 的直接导入', *imports(osc), sep='\n')
for root in roots[4:]:
    print('三个目标的直接导入', root, imports(root))
print('七目标的仓内闭包（含目标）', len(seen),*sorted(seen),sep='\n')
print('外部依赖入口',*sorted(external),sep='\n')
print('Fm82Oscillation 位于目标 / 仓内闭包',osc in roots,osc in seen)
