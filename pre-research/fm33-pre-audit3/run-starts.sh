#!/bin/bash
set -e
cd "$(dirname "$0")"
run_one() {
 local m=$1 x=$2 n=$3
 AUDIT_MODE="$m" AUDIT_X="$x" AUDIT_N="$n" ./run lake env lean ../tmp/AllStarts.lean > "logs/starts-$m-$x-$n.log" 2>&1
}
export -f run_one
{ for x in 0 1 2 3; do echo up $x 11; done; for x in 1 2 3 4; do echo down $x 11; done; for n in {11..20}; do echo random 0 $n; done; } | xargs -n 3 -P 6 bash -c 'run_one "$@"' _
