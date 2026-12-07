#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
test "$PWD" = /Volumes/AgentStorage/fm/work/fm-pre-2296-seal-final
test ! -e checkout
name=fm-pre-2296-seal-final
stage=/Volumes/AgentStorage/fm/tmp/$name
test ! -e "$stage"
mkdir "$stage"
cp -R 封闸.md scripts logs "$stage/"
/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "/Volumes/AgentStorage/fm/work/fm-pre-2296-seal-final" | tee logs/镜像回执.txt
python3 scripts/读回镜像.py | tee -a logs/镜像回执.txt
