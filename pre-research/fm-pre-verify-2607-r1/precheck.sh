#!/bin/bash
set -eu
r=/Volumes/AgentStorage/fm/work/verify-2607-r1
exec env -i HOME=/home/silencehan PATH=/usr/bin:/bin python3 -I \
 "$r/formal_math/verification/precheck/precheck.py" "$r" 703d9e2c18c6b604016e41f6fcc149f0f4abe38e 31444e8cde4f5d4ffff422545ee134df4a89469e decl/fm-w3-rhythm
