#!/bin/bash
source "$(dirname "$0")/env.sh"
cp "$TASK/Defs30.lean" .
lean -o .lake/build/lib/lean/Defs30.olean Defs30.lean
lean "$TASK/Fm30Stmts.lean" >"$TASK/types.log"
lean "$TASK/WitnessKernel.lean" >"$TASK/witness.log"
for tac in rfl decide simp omega grind aesop; do
    lean "$TASK/Probe_$tac.lean" >"$TASK/probe_$tac.log" 2>&1 || test $? = 1
done
