#!/bin/sh
set -eu
gh api -H 'Accept: application/vnd.github.raw+json' "repos/Newchanlun/NewChanlun/contents/formal_math/$1?ref=37cb70ab3d02c490e6c244e5d694de530c5bad6b"
