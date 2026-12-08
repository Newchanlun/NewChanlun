#!/bin/bash
set -euo pipefail
cd /Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm30-delay
grep -E '^战术|^Probe[^ ]+ error[:(]|^退出码' probes.log > probes-summary.log
split -l 6000 -a 2 probes.log probes-part-
for part in probes-part-??; do
  mv "$part" "$part.log"
done
