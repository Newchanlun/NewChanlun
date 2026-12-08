#!/bin/bash
set -eu
cd /var/tmp/fm-pre-verify-2637-r1/repo/formal_math
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
cat > ../../More.lean <<'EOF'
import Chan.Audit.Separation.Fm83Windows
import Chan.Audit.Math.Fm84B31
import Chan.Audit.Cases.Fm85AuthorCases
open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal Chan.Defs.Dynamics
open Chan.Audit.Cases.Fm85AuthorCases
def alt026 := legs 0 [1850,1848,1849,1846,1848,1844,1847,1845,1846]
#eval ([0,1].map (fun i => (Center.window? alt026 i 5).map (fun z => (z.core.lo,z.core.hi,z.departureIndex? .down (alt026.take 6)))),[1,4].map (fun i => (Center.window? alt026 i (i+3)).map (fun z => (z.start,z.stop))))
open Chan.Audit.Math.Fm84B31
#eval (xs.map (fun s => (s.source.first,s.source.last,s.entry,s.exit)),observations)
EOF
lake env lean ../../More.lean

