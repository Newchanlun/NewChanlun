#!/usr/bin/env bash
set -euo pipefail

gh auth token | orb -m ubuntu bash -lc '
set -euo pipefail
IFS= read -r GH_TOK
export GH_TOK
ASKPASS="$(mktemp /tmp/git-askpass.XXXXXX)"
trap "rm -f \"$ASKPASS\"" EXIT
cat > "$ASKPASS" << "EOF"
#!/usr/bin/env sh
case "$1" in
  *Username*) printf "%s\n" "x-access-token" ;;
  *Password*) printf "%s\n" "$GH_TOK" ;;
esac
EOF
chmod 700 "$ASKPASS"
export GIT_ASKPASS="$ASKPASS"
export GIT_TERMINAL_PROMPT=0

WORKDIR="/var/tmp/fm-pre-w4-cex-fm31"
mkdir -p "$WORKDIR"

retry_cmd() {
  local i
  for i in 1 2 3 4 5; do
    if "$@"; then return 0; fi
    sleep 1
  done
  return 1
}

if [ ! -d "$WORKDIR/repo/.git" ]; then
  retry_cmd git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git "$WORKDIR/repo"
fi
cd "$WORKDIR/repo"
git sparse-checkout set formal_math scripts
retry_cmd git checkout 10cd29857b1805699638177e05324c6cf152c2e5
git rev-parse HEAD
'
