#!/bin/bash
set -eu
r=/Volumes/AgentStorage/fm/work/verify-2607-r2
exec env -i HOME=/home/silencehan PATH=/usr/bin:/bin python3 -I \
 "$r/formal_math/verification/precheck/precheck.py" "$r" dacdab9ead1f96e4abd55bf39a8cc9207fd17d37 755fbafe43e82031caa164f4163eb4f317a0e4e2 decl/fm-w3-rhythm
