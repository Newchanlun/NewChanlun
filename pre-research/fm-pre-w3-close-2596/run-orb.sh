set -euo pipefail
p=/var/tmp/verify-2621-r1/formal_math/.lake/packages
g=/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0
d=/Volumes/AgentStorage/fm/tmp/fm-pre-w3-close-2596
sudo -n mount --bind "$g" "$p"
trap 'sudo -n umount "$p"' EXIT
sudo -n mount -o remount,ro,bind "$p"
findmnt --mountpoint "$p" -o TARGET,VFS-OPTIONS
python3 "$d/leancheck.py"
