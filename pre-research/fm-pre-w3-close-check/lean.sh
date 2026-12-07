set -eo pipefail
export FM_TMPDIR="$PWD/tmp"
source scripts/fm_env.sh
cd formal_math
findmnt -n -o OPTIONS -M "$PWD/.lake/packages" | grep -qw ro
export LEAN_NUM_THREADS=4
exec lake "$@"
