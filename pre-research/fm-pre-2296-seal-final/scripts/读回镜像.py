from pathlib import Path
import re, subprocess as sp
root=Path('/Volumes/AgentStorage/fm/tmp')
name='fm-pre-2296-seal-final'
stage=root/name
mirror=root/'pre-research-mirror-git'
ref='refs/heads/wip/fm-pre-research-mirror'
def git(*args):
    return sp.check_output(['git','-C',str(mirror),*args])
sha=re.search(r'(?:sha=|HEAD=)([0-9a-f]{40})',Path('logs/镜像回执.txt').read_text())[1]
tip=git('ls-remote','--exit-code','origin',ref).split()[0].decode()
if tip!=sha:
    git('fetch','-q','--no-tags','origin',tip)
    git('merge-base','--is-ancestor',sha,tip)
rel='pre-research/'+name+'/'
files={p.relative_to(stage).as_posix() for p in stage.rglob('*') if p.is_file()}
remote={p.decode()[len(rel):] for p in git('ls-tree','-rz','--name-only',tip,'--',rel).split(b'\0') if p}
assert files==remote, '镜像文件集合不等'
for f in sorted(files):
    assert git('show',tip+':'+rel+f)==(stage/f).read_bytes()==Path(f).read_bytes(),f
print('镜像提交',sha,'远端分支头',tip)
print('目录',rel,'已逐文件读回，',len(files),'份送审报告、脚本、日志字节相同。')
