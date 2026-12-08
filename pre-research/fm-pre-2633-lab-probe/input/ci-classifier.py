#!/usr/bin/env python3
import os
import re
import subprocess
import sys
from pathlib import Path

# 原样运行 CI 的分类器，并喂两个本地提交相对指定基线的路径清单。
repo = Path(sys.argv[1])
workflow = (repo / ".github/workflows/ci.yml").read_text()
regex = dict(re.findall(r"^\s+(SKIP_RE|FORMAL_ONLY_RE): '([^'\n]+)'", workflow, re.M))
classifier = workflow.split("cls_out=$(python3 -I - \"$RUNNER_TEMP/files-z\" <<'PY'\n", 1)[1].split("          PY\n", 1)[0]
classifier = "\n".join(line[10:] for line in classifier.splitlines())
pathfile = repo.parent / "classifier-input"
for commit in sys.argv[3:]:
    args = ["git", "diff", "--name-only", "--no-renames", "-z", sys.argv[2], commit]
    pathfile.write_bytes(subprocess.check_output(args, cwd=repo))
    print(f"{commit} changed other non_formal rust formal_math_only", flush=True)
    subprocess.run([sys.executable, "-I", "-c", classifier, str(pathfile)], check=True, env={**os.environ, **regex})
