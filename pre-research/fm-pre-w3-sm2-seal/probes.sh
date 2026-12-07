#!/bin/bash
set -eu
for tac in rfl decide simp omega grind aesop; do
 orb bash lake.sh env lean --json "Probe$tac.lean" > "probe$tac.log" 2>&1 || :
done

