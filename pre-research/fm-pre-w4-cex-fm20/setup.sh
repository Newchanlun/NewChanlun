set -eu
cd /var/tmp/fm-pre-w4-cex-fm20/formal_math
mkdir -p .lake/packages .lake/build/lib/lean
sudo -n mount -o bind,ro /Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0 .lake/packages
findmnt -n -T .lake/packages -o OPTIONS
"$HOME/.elan/bin/lean" --version
