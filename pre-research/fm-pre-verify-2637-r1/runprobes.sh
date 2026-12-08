#!/bin/bash
set -eu
cd /var/tmp/fm-pre-verify-2637-r1/repo
python3 /Volumes/AgentStorage/fm/tmp/fm-pre-verify-2637-r1/probes.py
cd formal_math
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
export LEAN_NUM_THREADS=4
lake env lean ../../Axioms.lean > /Volumes/AgentStorage/fm/tmp/fm-pre-verify-2637-r1/axioms.log
lake env lean ../../Figures.lean > /Volumes/AgentStorage/fm/tmp/fm-pre-verify-2637-r1/figures.log

