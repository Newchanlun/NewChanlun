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
obs='开工与发评前，PR 头均为绑定 head。'+('发评前远端 main 仍为绑定基线。' if s['baseRefOid']=='a12c0e897f0361073503f9b34d051be8c5631173' else '发评前远端 main 已前进至 '+s['baseRefOid']+'。')+'三次设施重试已用完；主控需安排独占窗口后另行取得完整的七步结果。'
(t/'COMMENT.md').write_text((t/'report-template.md').read_text().replace('@REFS@',obs).rstrip()+'\n')
