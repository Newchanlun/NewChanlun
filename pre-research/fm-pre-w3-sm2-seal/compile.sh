#!/bin/bash
set -eu
for name in SealFixtures SealProperties SealCausal SealWitnesses SealAux; do
 orb bash lake.sh env lean -o ".lake/build/lib/lean/$name.olean" "$name.lean" > "$name.log" 2>&1
done

