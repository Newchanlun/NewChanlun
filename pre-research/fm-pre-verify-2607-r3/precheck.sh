#!/bin/bash
set -eu
r=/Volumes/AgentStorage/fm/work/verify-2607-r3
exec env -i HOME=/home/silencehan PATH=/usr/bin:/bin python3 -I \
 "$r/formal_math/verification/precheck/precheck.py" "$r" a12c0e897f0361073503f9b34d051be8c5631173 42fba2571d54e66ead584f25156190d3bea9fcdc decl/fm-w3-rhythm
