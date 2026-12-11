#!/bin/zsh
source "${0:A:h}/env.zsh"
out=${OUT:-evidence}
mkdir -p "$out" build
ver=$("$lean" --version)
[[ "$ver" == *'version 4.36.0,'* ]] || { print -u2 -- "需要 Lean 4.36.0；当前 $ver"; exit 2; }
print -r -- "$ver" > "$out/version.txt"
go() { "$lean" -j1 -DwarningAsError=true "$@"; }

go -o build/Readout.olean Readout.lean
go -o build/Tagged.olean Tagged.lean
go -o build/Bridge.olean Bridge.lean > "$out/proof.log"
go Affine.lean > "$out/affine.log"
go Quotes.lean > "$out/quotes.log"
go Concrete.lean > "$out/concrete.log"
go --run Consumer.lean raw > "$out/stocks.tsv"
python3 -B cells.py generate "$out"
go --run Consumer.lean cells "$out/weights.tsv" > "$out/official.tsv"
python3 -B cells.py summarize "$out"
python3 -B traces.py "$out" > "$out/trace-cells.tsv" 2> "$out/trace-cover.log"
python3 -B audit.py "$out" > "$out/controls.tsv"
cat "$out/outputs.tsv" "$out/trace-cover.log"
