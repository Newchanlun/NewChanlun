#!/bin/bash
set -eu
cd "$(dirname "$0")"
repo=Newchanlun/NewChanlun
gh issue view 2596 --repo "$repo" --json title,body,comments > issue-2596.json
gh issue view 2293 --repo "$repo" --json title > map-2293.json
gh api "repos/$repo/issues/comments/7485341681" --jq '{body,html_url}' > notice.json
