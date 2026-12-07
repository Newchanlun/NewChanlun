#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../checkout"
O=f91b3d5849d928479d208386f020ca1337db854e; B=922986af6a5e4fe707e261bd48fec89e9b8a0c7c
git cat-file -p "$O" | grep '^parent '
git cat-file -p a7a13393d6e2d873186af7822f5a1d05c73e82dc | grep '^parent '
git diff --shortstat "$B" "$O"
git diff "$B" "$O" | git patch-id --stable
git diff "$B" "$O" -- formal_math/statement-lock.json | wc -c
mirror=/Volumes/AgentStorage/fm/tmp/pre-research-mirror-git
git -C "$mirror" show 3ffddf3df5ab860c52cc860cbdcd01e8acf6003f:pre-research/fm-pre-verify-2610-r1/核验.md | cmp - ../../fm-pre-verify-2610-r1/核验.md
echo 第一轮报告与指定镜像对象逐字相同
