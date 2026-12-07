from pathlib import Path
import json
D=Path(__file__).parent
check=json.loads((D/'check.json').read_text())
assert check['status']=='completed' and check['conclusion']=='success'
assert (D/'run.json').exists() and (D/'ci-lines.txt').exists()
gate=("## 第 1 项：托管七步通过\n\n"
      "[运行 47904927085，作业 146926916092](https://github.com/Newchanlun/NewChanlun/actions/runs/47904927085/job/146926916092)"
      "。事件为 `pull_request_target`，应用 15368，check 为 `completed/success`。"
      "下列是指定作业的日志正文，去掉了每行的作业名与时间戳；"
      "RUNNER 的 blob 与独立克隆在绑定 base 上对 `formal_math/verification/runner/run.py` 的 `git rev-parse` 结果相同。\n\n")
gate+=chr(96)*3+'text\n'+(D/'ci-lines.txt').read_text()+chr(96)*3+'\n'
intro,rest=(D/'checks.md').read_text().split('## 第 2、3、6、7 项',1)
full=intro+gate+'\n## 第 2、3、6、7 项'+rest+'\n\n'+(D/'replacements.md').read_text()+'\n'+(D/'provenance.md').read_text()
(D/'REPORT.md').write_text(full+'\n')

