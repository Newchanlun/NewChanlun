from pathlib import Path
import re,json,sys,subprocess as sp
d=Path(__file__).resolve().parent
r=Path("/Volumes/AgentStorage/fm/work/verify-2607-r1")
h="31444e8cde4f5d4ffff422545ee134df4a89469e"; b="703d9e2c18c6b604016e41f6fcc149f0f4abe38e"
doc=(d/"report-template.md").read_text()
gate=(d/f"gate{sys.argv[1]}.log").read_text()
assert 'FM RESULT GREEN' in gate
doc=doc.replace("{{GATE_STATUS}}","本轮首次运行退出 0。" if sys.argv[1]=='1' else f"第 {sys.argv[1]} 次运行退出 0。")
gate_text="\n".join(x for x in gate.splitlines() if x.startswith(('FM STEP ','FM RESULT ')))
doc=doc.replace("{{GATE}}",gate_text)
target=(d/"target.log").read_text()
assert '模块构建退出 0' in target
nameslog=(d/'names.log').read_text()
names=re.findall(r'^#check (\S+)',(d/'Names.lean').read_text(),re.M)
assert len(names)==7 and all(n in nameslog for n in names)
doc=doc.replace("{{NAMES}}","在单独构建 Rhythm 的目录中，Lean 首次导入 Fractal 报缺少 `Fractal.olean`。改用第 6 步为同一 head 构建的全包产物，Lean 4.36.0 对以下七个名字执行 `#check`，退出 0："+ "、".join('`'+n+'`' for n in names)+"。")
doc=doc.replace("{{TARGET}}","在断网 `bwrap` 中将任务自己的包缓存只读挂载，`lake build --wfail Chan.Defs.Signal.Rhythm` 退出 0")
for tag,p,n in [('H','formal_math/HISTORY.md',30),('Y','formal_math/formalization.yaml',1786)]:
    src=sp.check_output(['git','-C',r,'show',h+':'+p]).decode().splitlines()[n-1]
    old=re.search(r'依 #2596，.*?这五个声明读的是以分解的观察起点为第一类买卖点的那一次构造。',src)[0]
    repl=old.replace('这五个声明读的是','两个枚举分别列出构造结局和走势阶段，三个函数只读取')
    for key,val in [('OLD',old),('NEW',repl)]:
        doc=doc.replace('{{'+tag+'_'+key+'}}','\n```text\n'+val+'\n```')
    chunk='`'+p+':'+str(n)+'`'
    doc=doc.replace(chunk,'['+chunk+'](https://github.com/Newchanlun/NewChanlun/blob/'+h+'/'+p+'#L'+str(n)+')')
live=json.loads((d/'before-post.json').read_text())
old_pr=json.loads((d/'pr.json').read_text())
assert live['headRefOid']==h and live['body']==old_pr['body']
doc=doc.replace('{{LIVE}}',f"开工及发评前，PR 头均为 `{h}`。发评前远端 `main` 为 `{live['baseRefOid']}`，"+("与绑定基线相同。" if live['baseRefOid']==b else "已前进；以上结论仅绑定表中提交。"))
doc=doc.replace('–',' 至 ')
assert '{{' not in doc
(d/'COMMENT.md').write_text(doc.rstrip()+'\n')
