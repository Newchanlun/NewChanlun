from pathlib import Path
import json
t=Path(__file__).resolve().parent
s=json.loads((t/'before-post.json').read_text())
assert s['headRefOid']=='42fba2571d54e66ead584f25156190d3bea9fcdc' and s['baseRefName']=='main'
assert s['body']==json.loads((t/'pr.json').read_text())['body']
for i,step in enumerate(['shape','shape','build'],1):
    assert f'FM FAULT {step} SIGNAL - 运行脚本收到信号 15，中止' in (t/f'gate{i}.stderr.log').read_text()
    assert (t/f'gate{i}.log').read_text().rstrip().endswith(f'FM RESULT FAULT {step} SIGNAL')
assert '门脚本退出 0' in (t/'scan-result.log').read_text()
obs='开工、发评前及收尾时，PR 头均为绑定 head。发评前 PR 的 `baseRefOid` 仍报绑定基线；收尾直接查询 `refs/heads/main` 得到 `922986af6a5e4fe707e261bd48fec89e9b8a0c7c`，比绑定基线前进 1 个提交。主干前进不改变本轮 INFRA。三次尝试已用完；主控需安排独占窗口，对拟合入的绑定另行取得完整的七步结果。'
(t/'COMMENT.md').write_text((t/'report-template.md').read_text().replace('@REFS@',obs).rstrip()+'\n')
