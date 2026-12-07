#!/bin/bash
set -eu
cd "$(dirname "$0")/.."
src="$PWD"; name=${src##*/}; stage=/Volumes/AgentStorage/fm/tmp/"$name"
mkdir "$stage"
cp -R scripts logs materials "$stage/"
rm -f "$stage/logs/prep.log"
cp 核验.md PR正文.md 私有定理去向.md 票面.md 结论2597.md refs-start.txt refs-end.txt pr-refs.json "$stage/"
/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "$src"
