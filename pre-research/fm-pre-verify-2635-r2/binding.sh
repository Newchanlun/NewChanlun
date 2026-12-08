#!/bin/bash
set -eo pipefail
repo=Newchanlun/NewChanlun
gh pr view 2635 --repo "$repo" --json headRefOid,baseRefName,headRefName,body > binding.json
python3 -c 'import json,sys,pathlib; p=json.load(open("binding.json")); b=(p["body"]+"\n").encode(); assert b==pathlib.Path("body.log").read_bytes(); assert (p["headRefOid"],p["baseRefName"],p["headRefName"])==("9b1e4a171d8c430438e5b320117855f481cb56a3","main","proof/fm-w4-batch1"); print(p["headRefOid"],p["baseRefName"],len(b))'
rm binding.json
gh api repos/Newchanlun/NewChanlun/git/ref/heads/main -q .object.sha
date -u '+%Y-%m-%dT%H:%M:%SZ'
