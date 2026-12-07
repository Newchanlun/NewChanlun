#!/bin/bash
set -euo pipefail
m="/home/silencehan/fm-tmp/fm-pre-w3-timeline-proof/repo/formal_math/.lake/packages"
if findmnt -n -M "$m" >/dev/null 2>&1; then
  umount "$m"
fi
echo "UNMOUNTED"
