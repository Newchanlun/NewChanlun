#!/bin/bash
set -eu
cd /var/tmp/fm-pre-verify-2643-r2
helper='!mac /opt/homebrew/bin/gh auth git-credential'
git -c credential.helper="$helper" clone --filter=blob:none --no-checkout --single-branch --branch proof/fm-w4-batch1b --depth 20 https://github.com/Newchanlun/NewChanlun.git repo
cd repo
git config credential.helper "$helper"
git sparse-checkout set formal_math scripts
git checkout --detach 782315a98fd0f90b1c6ae56d833aaf51a6d9dc4b
git fetch --depth 8 origin main:refs/remotes/origin/main
