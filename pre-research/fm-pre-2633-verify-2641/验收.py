from pathlib import Path
import json
import os
import shlex
import signal
import subprocess as sp
import time

root = Path('/var/tmp/fm-pre-2633-verify-2641')
repo = root / 'repo'
out = root / 'logs'
out.mkdir(exist_ok=True)
os.chdir(repo)
H = '4775b43c6a3d959a37edfd8227a5abe0145fecbb'
B = '6077b25898ea3c35859929537bc75219837f418e'
lab = ['python3','-I','formal_lab/tools/lab.py']
sm = ['python3','-I','formal_lab/tools/sm.py']
check = lab + ['admit','--check']
ledger = Path('formal_lab/ledger.jsonl')
statement = Path('formal_lab/ChanLab/Open/Seed/TwoPlusTwo.lean')
history = Path('formal_math/HISTORY.md')
def say(*args):
    print(*args, flush=True)
def run(tag, cmd, env=None):
    say(tag, shlex.join(map(str, cmd)))
    log = out / (tag+'.log')
    with log.open('w') as sink:
        p = sp.Popen(cmd, stdout=sink, stderr=sp.STDOUT, start_new_session=True, env=env)
        while p.poll() is None:
            for proc in Path('/proc').iterdir():
                if not proc.name.isdecimal(): continue
                try:
                    if os.getsid(int(proc.name)) != p.pid or (proc/'comm').read_text().strip() != 'lean': continue
                    argv = (proc/'cmdline').read_bytes().decode(errors='replace').split('\0')
                    cwd = (proc/'cwd').resolve()
                    for arg in argv[1:]:
                        if not arg.endswith('.lean'): continue
                        src = (cwd/arg).resolve()
                        if src.is_relative_to(repo/'formal_math/.lake/packages/mathlib') and src.name != 'lakefile.lean':
                            os.killpg(p.pid, signal.SIGKILL)
                            p.wait()
                            raise SystemExit('按任务书中止：Mathlib 源码开始编译 '+str(src))
                except (FileNotFoundError, ProcessLookupError, PermissionError): pass
            time.sleep(0.15)
    data = log.read_text()
    say(tag, '退出码', p.returncode, '末行', data.strip().splitlines()[-1:] or '空')
    return p.returncode, data
def git(*args, required=0):
    p=sp.run(['git',*args], capture_output=True, text=True)
    say('git',shlex.join(args),'退出码',p.returncode,p.stdout.strip(),p.stderr.strip())
    if p.returncode!=required: raise RuntimeError(args)
    return p.stdout.strip()
def fm():
    return git('log','-1','--format=%H','--','formal_math',':(exclude)formal_math/README.md')
def rows(raw):
    return [json.loads(line) for line in raw.splitlines()]
def index(raw):
    return {v['name']: v for v in rows(raw)}
def write(data):
    ledger.write_text(''.join(json.dumps(x,ensure_ascii=False,separators=(',',':'))+'\n' for x in data))
def ro(tag,env=None):
    before=ledger.read_bytes()
    result=run(tag,check,env)
    say(tag, '台账逐字节相同', ledger.read_bytes()==before, '字节数', len(before))
    return result
def advance(ref, tag):
    git('checkout','--detach',ref)
    with history.open('a') as f: f.write('\n验收夹具：仅推进 formal_math 历史。\n')
    git('add','--',str(history))
    git('-c','user.name=独立验收','-c','user.email=verifier@example.invalid','-c','commit.gpgSign=false','commit','-m',tag)
    git('rev-parse','HEAD')
    git('diff','--name-only','HEAD^','HEAD')
    fm()
    ro(tag)
git('rev-parse','--is-shallow-repository')
git('rev-parse','HEAD')
original=ledger.read_bytes()
ro('02-head-check')
run('02-lab-selftest', lab+['selftest'])
run('02-sm-selftest', sm+['selftest'])
say('自查结束时台账逐字节相同',ledger.read_bytes()==original)
advance(H,'03-head-advance')
advance(B,'03-base-advance')
git('checkout','--detach',H)
assert ledger.read_bytes()==original
mirror=git('rev-parse','--verify','refs/remotes/origin/wip/fm-pre-research-mirror^{commit}')
git('merge-base','--is-ancestor',mirror,'HEAD',required=1)
target='ChanLab.Seed.TwoPlusTwo'
before_index=index(original)
old=before_index[target]['base_commit']
git('merge-base','--is-ancestor',old,'HEAD')
say('单行夹具',target,'原基线',old)
for tag,val in [('04-zero','0'*40),('04-side',mirror),('04-pure',None),('04-missing',None)]:
    data=rows(original)
    row=next(v for v in data if v['name']==target)
    if tag=='04-pure': row['pure']=not row['pure']
    elif tag=='04-missing': del row['base_commit']
    else: row['base_commit']=val
    write(data)
    ro(tag)
    ledger.write_bytes(original)
latest=fm()
say('初始基线及其行数',[(v,sum(x['base_commit']==v for x in before_index.values())) for v in sorted({x['base_commit'] for x in before_index.values()})])
assert latest!=old
source=statement.read_bytes()
assert source.count(b'= 4')==1
statement.write_bytes(source.replace(b'= 4',b'= 5'))
run('05-write', lab+['admit'])
actual=index(ledger.read_bytes())
changes = {k:{f:[v[f],actual[k].get(f)] for f in v if actual[k].get(f)!=v[f]} for k,v in before_index.items() if actual.get(k)!=v}
say('写入模式差异',json.dumps(changes,ensure_ascii=False))
say('条目名称集合相同',actual.keys()==before_index.keys(),'其余整行完全相同数',sum(before_index[k]==actual.get(k) for k in before_index if k!=target),'预期新基线',latest)
statement.write_bytes(source)
ledger.write_bytes(original)
# 单独验证首次入库，只留手填字段。
data=rows(original)
for pos,row in enumerate(data):
    if row['name']==target: data[pos]={k:row[k] for k in ('name','topic','source','search_bound','note')}
write(data)
run('06-first-admit',lab+['admit'])
say('仅有手填字段的条目入库后基线',index(ledger.read_bytes())[target].get('base_commit'),'预期',latest)
ledger.write_bytes(original)
# 保留同一份完整克隆，用 Git 的进程级浅边界测试「无法追溯台账祖先」。
edge=root/'boundary'
edge.write_text(H+'\n')
env=dict(os.environ,GIT_SHALLOW_FILE=str(edge))
run('06-history-mode',['git','rev-parse','--is-shallow-repository'],env)
run('06-history-ancestor',['git','merge-base','--is-ancestor',old,'HEAD'],env)
ro('06-history-short',env)
vocab=[dict(id='存在但无关',lean='fun _ => true',type='bool',backed_by='Nat.add_comm',note='此定理只说加法交换。'),dict(id='声明不存在',lean='fun _ => true',type='bool',backed_by='ChanLab.NoSuchTheorem2641',note='读取同一个常量列。')]
vp=out/'vocab.json'
vp.write_text(json.dumps(vocab,ensure_ascii=False))
table=out/'table.jsonl'
run('06-vocab',sm+['table','--space','zigzag','--len','3','--vocab',str(vp),'--out',str(table)])
if table.exists():
    header=json.loads(table.read_text().splitlines()[0])
    say('自定义词汇结果',[(c['backed_by'],c['backed']) for c in header['columns']],'实际行数',len(table.read_text().splitlines())-1)
git('status','--porcelain','--untracked-files=no')

