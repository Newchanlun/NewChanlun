#!/usr/bin/env bash
# 在已构建的 formal_lab 包中复验文件协议，尤其是同长、真分型票的阶段分派。
set -euo pipefail
cd "$(dirname "$0")/../.."
tmp=$(mktemp -d)
trap 'rm -f "$tmp"/{three,fractals,old,out,err,expected,tape,empty}; rmdir "$tmp"' EXIT
call() { lake env lean --run tools/qcert/ReadReceipt.lean "$@"; }
printf '1\t1\n4\t4\n2\t2\n' > "$tmp/three"
call issue-fractals up "$tmp/three" > "$tmp/fractals"
call check-fractals up "$tmp/three" "$tmp/fractals" > "$tmp/out"
printf '极性\t三根窗起拍\t三根窗止拍\t极值拍\ntop\t0\t2\t1\n' > "$tmp/expected"
cmp "$tmp/expected" "$tmp/out"
reject_stage() {
  if call "$@" > "$tmp/out" 2> "$tmp/err"; then echo "笔命令误收 fractals" >&2; exit 1; fi
  test ! -s "$tmp/out"
  grep -Fq '笔规须为' "$tmp/err"
}
reject_stage issue up fractals "$tmp/three"
reject_stage check up fractals "$tmp/three" "$tmp/fractals"
call issue up old tools/qcert/reference.tsv > "$tmp/old"
call check up old tools/qcert/inverted.tsv "$tmp/old" > "$tmp/out"
printf '方向\t原始起拍\t原始止拍\nup\t1\t6\ndown\t6\t12\nup\t12\t17\n' > "$tmp/expected"
cmp "$tmp/expected" "$tmp/out"
rc=0
call check up old tools/qcert/tie-broken.tsv "$tmp/old" > "$tmp/out" 2> "$tmp/err" || rc=$?
test "$rc" -eq 2 && test ! -s "$tmp/out" || exit 1
echo '三拍真票只由分型命令接收；19 拍翻序验过，破并列拒收。'

# 两份四行带分别缺首、末拍；不能把价格 4 错认成同一时刻。
reject_row() {
  local row=$1; shift
  if call "$@" > "$tmp/out" 2> "$tmp/err"; then echo "误收缺值报价：第 $row 行" >&2; exit 1; fi
  test ! -s "$tmp/out"
  grep -Fq "报价第 $row 行" "$tmp/err"
}
: > "$tmp/tape"
call issue up old "$tmp/tape" > "$tmp/empty"
printf 'QCert-1\t0\tup\told\n' > "$tmp/expected"
cmp "$tmp/expected" "$tmp/empty"
call check up old "$tmp/tape" "$tmp/empty" > "$tmp/out"
printf '方向\t原始起拍\t原始止拍\n' > "$tmp/expected"
cmp "$tmp/expected" "$tmp/out"
printf '\t\n' > "$tmp/tape"
reject_row 1 issue up old "$tmp/tape"
reject_row 1 check up old "$tmp/tape" "$tmp/empty"
{ printf '\t\n'; cat "$tmp/three"; } > "$tmp/tape"
reject_row 1 issue-fractals up "$tmp/tape"
{ cat "$tmp/three"; printf '\t\n'; } > "$tmp/tape"
reject_row 4 check-fractals up "$tmp/tape" "$tmp/fractals"
printf '1\t1\n\n4\t4\n2\t2\n' > "$tmp/tape"
reject_row 2 check-fractals up "$tmp/tape" "$tmp/fractals"
printf '1\t1\t\n' > "$tmp/tape"
reject_row 1 issue up old "$tmp/tape"
for end in '' '\n' '\r\n'; do
  sep=${end:-'\n'}
  printf '1\t1%b4\t4%b2\t2%b' "$sep" "$sep" "$end" > "$tmp/tape"
  call issue-fractals up "$tmp/tape" > "$tmp/out"
  cmp "$tmp/fractals" "$tmp/out"
done
echo '零字节为零拍；缺价与空记录报出原行号。LF、CRLF 和末行无换行得到同一张三拍票。'
