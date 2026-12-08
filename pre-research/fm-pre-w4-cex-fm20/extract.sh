set -eu
cd /var/tmp/fm-pre-w4-cex-fm20
tar -xzf src.tar.gz --strip-components=1 --wildcards '*/formal_math' '*/scripts/fm_env.sh'
rm src.tar.gz
cat formal_math/verification/runner/README.md
