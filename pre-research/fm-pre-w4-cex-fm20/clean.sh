set -eu
root=/var/tmp/fm-pre-w4-cex-fm20
test -d "$root/formal_math/Chan"
mp="$root/formal_math/.lake/packages"
findmnt -n --mountpoint "$mp" -o OPTIONS | grep -w ro
sudo -n umount "$mp"
if mountpoint -q "$mp"; then exit 1; fi
cd /var/tmp
python3 -c 'import shutil; shutil.rmtree("/var/tmp/fm-pre-w4-cex-fm20")'
test ! -e "$root"
