from pathlib import Path
import hashlib
import json
import re
import subprocess

D = Path(__file__).parent
R = D.with_name('fm-pre-verify-2617-r1')
W = Path('/Volumes/AgentStorage/fm/work/verify-2617-r1')
O = '7171ee197302ab0a101903ffd29b2ff4ec73a53e'
B0 = '47b8cdd626e3e3ed93d7ceff7c1cb5e697da7295'
F = '4f8f0ee2fffbbbd644b402143c34ae516c8515fd'
B = '42ffbe3f4d9b96bcb28611cf54d8e13734683e5d'
H = 'd57c5b1a75fd9c688ab190a99a02995319bc9077'
S = '9bd14c19b444ebd06f910451252eff7a74404a38'
P = 'a7f9f82f0ddd2673db205c3cac19d2392e07c757'
def git(*args, data=None):
    return subprocess.run(['git', *args], cwd=W, input=data, check=True, stdout=subprocess.PIPE).stdout
def fact(title, value):
    print(title + '：' + value.decode().strip())

if __name__ == '__main__':
    oldstat = git('diff','--numstat',B0,O)
    assert sum(int(l.split()[0]) for l in oldstat.splitlines()) == 10160
    p = git('rev-list','--parents','-n','1',F)
    assert p.decode().split() == [F,O]
    fact('返修父提交', p)
    p = git('rev-list','--parents','-n','1',H)
    assert p.decode().split() == [H,F,B]
    fact('合并父提交',p)
    mt = git('merge-tree','--write-tree',F,B)
    assert mt == git('rev-parse',H+'^{tree}')
    fact('自动合并退出 0，整树等于头',mt)
    t = git('rev-parse',F+':formal_math')
    assert t == git('rev-parse', H+':formal_math') == b'1bbcfd433405168e0e75740bff0a38ccd597fd22\n'
    fact('合并前后 formal_math 子树',t)
    assert git('merge-base',F,B).decode().strip() == B0
    lineage = git('rev-list','--first-parent', '08ad0bd9a5d5b9f4715118aea6b5d70f91cb2170..'+H)
    assert lineage.decode().split() == [H,F,O]
    basechanges = git('diff','--name-status',B0,B)
    assert basechanges == b'M\t.agents/playbooks/shipping.md\n'
    fact('主干变更',basechanges)
    paths = git('diff','--name-status',B,H)
    assert paths == (R/'paths.txt').read_bytes()
    fact('本轮变更',paths)
    pid = git('patch-id','--stable',data=git('diff',B,H)).decode().split()[0]
    assert pid == P
    print('本轮 patch-id：'+pid)
    fact('受信运行器', git('rev-parse',B+':formal_math/verification/runner/run.py'))
    assert git('rev-parse',B+':formal_math/verification/precheck/precheck.py') == git('rev-parse',O+':formal_math/verification/precheck/precheck.py')
    assert (W/'formal_math/verification/precheck/precheck.py').read_bytes() == git('show',B+':formal_math/verification/precheck/precheck.py')
    check = subprocess.check_output(['orb','-m','ubuntu','-w',str(W),'python3','-I','formal_math/verification/precheck/precheck.py','.',B,H,'proof/fm-w3-foundation-batch2'],cwd=W)
    assert check.decode().strip() == 'PRECHECK GREEN OK '+H+' role=proof'
    fact('预检',check)
    body = (D/'body.md').read_bytes()
    assert len(body) == 19471 and hashlib.sha256(body).hexdigest() == '829dfa6d790f9c363dfd6dac996ceeaf137cfeade6bf0809896779ce256f009a'
    rows = {m[1]:int(m[2]) for m in re.finditer(r'^\| `(formal_math/[^\x60]+)` \| (\d+) \|',body.decode(),re.M)}
    got = git('diff','--numstat',B,H)
    fact('本轮行数',got)
    assert {p:int(a) for a,d,p in (row.split('\t') for row in got.decode().splitlines() if row.split('\t')[1]=='0')} == rows
    assert len(rows) == 8 and sum(rows.values()) == 10158
    nums = git('diff','--numstat',O,F)
    fact('返修行数',nums)
    expected = {'AltBasics':(1,1),'PenStateMachine':(5,6),'RhythmBasics':(4,4),'RhythmBlindDraft':(2,3),'PenTransitionCounterexamples':(2,2)}
    assert {Path(p).stem:(int(a),int(d)) for a,d,p in (row.split() for row in nums.decode().splitlines())} == expected
    name='formal_math/ChanTest/PenTransitionCounterexamples.lean'
    frozen = git('show',S+':pack/w3-stmts/Fm2596PenR2Witnesses.lean')
    assert git('show',O+':'+name) == frozen
    assert hashlib.sha256(frozen).hexdigest() == '394c8704773dba46391c16ae16005267c0b955815e21c3a30ce0f28df4389ec9'
    a = frozen.splitlines(keepends=True)
    b = git('show',H+':'+name).splitlines(keepends=True)
    assert len(a)==len(b) and [i for i,(x,y) in enumerate(zip(a,b),1) if x!=y]==[22,29]
    print('冻结见证：初版逐字节相同；当前仅第 22、29 行不同。')

