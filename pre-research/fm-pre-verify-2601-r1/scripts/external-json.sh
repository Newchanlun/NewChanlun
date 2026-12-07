#!/bin/bash
set -eu
cd "$(dirname "$0")/.."
gh api repos/Newchanlun/NewChanlun/pulls/2601 | python3 -c 'import sys,json; sys.stdout.write(json.load(sys.stdin)["body"])' >logs/PR原始正文.md
