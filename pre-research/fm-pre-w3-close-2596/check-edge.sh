set -euo pipefail
d=/Volumes/AgentStorage/fm/tmp/fm-pre-w3-close-2596
p=/var/tmp/verify-2621-r1/formal_math/.lake/packages
w=/var/tmp/fm-pre-w3-close-2596
sudo -n mount --bind /Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0 "$p"
trap 'sudo -n umount "$p"' EXIT
sudo -n mount -o remount,ro,bind "$p"
export LEAN_PATH="$w/lib"
for lib in "$p"/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$lib"; done
cp "$d/边界.lean" "$w/Edge.lean"
~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean "$w/Edge.lean"
echo 边界检验通过
