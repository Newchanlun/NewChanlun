#!/bin/zsh
set -eu
cd "${0:A:h}"
tmp=$(mktemp -d)
trap 'rm -f "$tmp"/{three,f,old,out,err}.tsv; rmdir "$tmp"' EXIT
printf '1\t1\n4\t4\n2\t2\n' > "$tmp/three.tsv"
call() { ./lean.zsh --run Tool.lean "$@"; }
call issue-fractals up "$tmp/three.tsv" > "$tmp/f.tsv"
call check-fractals up "$tmp/three.tsv" "$tmp/f.tsv" > "$tmp/out.tsv"
grep -Fx $'top\t0\t2\t1' "$tmp/out.tsv"
reject() {
  if call "$@" > "$tmp/out.tsv" 2> "$tmp/err.tsv"; then print -u2 '错误：笔命令接受了分型参数'; return 1; fi
  [[ ! -s "$tmp/out.tsv" ]] && grep -Fq '笔规须为' "$tmp/err.tsv" || return 1
  print "笔命令 $1：正确拒绝 fractals"
}
reject issue up fractals "$tmp/three.tsv"
reject check up fractals "$tmp/three.tsv" "$tmp/f.tsv"
call issue up old examples/reference.tsv > "$tmp/old.tsv"
cmp "$tmp/old.tsv" evidence/receipt.tsv
call check up old examples/inverted.tsv "$tmp/old.tsv" > "$tmp/out.tsv"
cmp "$tmp/out.tsv" evidence/accepted.tsv
print '合法分型与旧笔模式均保持原输出'
