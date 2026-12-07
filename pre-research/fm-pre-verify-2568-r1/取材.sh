#!/bin/bash
set -eu
cd "$(dirname "$0")"
m=/Volumes/AgentStorage/fm/tmp/pre-research-mirror-git
mkdir -p 原料
git -C "$m" archive 7e30ca1fd4a182f57b778157364703ea67fe83be pre-research/fm-pre-2556-div | tar -xf - -C 原料
git -C "$m" archive 6d15779549b6ef87ac6d887521af8c8628f7c9dc pre-research/fm-pre-2556-audit | tar -xf - -C 原料
