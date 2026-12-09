#!/usr/bin/env bash
set -euo pipefail

WORK="/var/tmp/fm-pre-w4-draft-fm34"
REPO="$WORK/repo"
COMMIT="8852fec33e6a2750b45f803e6a93bb354efb75fe"
GOLDEN="/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0"

IFS= read -r GH_TOKEN_IN
if [ -z "$GH_TOKEN_IN" ]; then
  echo "Empty token on stdin" >&2
  exit 1
fi

mkdir -p "$WORK"
ASKPASS="$(mktemp "$WORK/askpass.XXXXXX")"
chmod 700 "$ASKPASS"
trap 'rm -f "$ASKPASS"' EXIT
cat > "$ASKPASS" <<'AP'
#!/usr/bin/env bash
case "$1" in
  *Username*) echo "x-access-token" ;;
  *Password*) printf '%s\n' "$GH_TOKEN_IN" ;;
esac
AP

export GIT_ASKPASS="$ASKPASS"
export GIT_TERMINAL_PROMPT=0
export GH_TOKEN_IN

if [ ! -d "$REPO/.git" ]; then
  git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git "$REPO"
fi
cd "$REPO"
git sparse-checkout set formal_math scripts
for i in 1 2 3 4 5; do
  if git checkout -f "$COMMIT"; then
    break
  fi
  sleep 2
done
git rev-parse HEAD

mkdir -p "$REPO/formal_math/.lake/packages"
if ! mountpoint -q "$REPO/formal_math/.lake/packages"; then
  sudo mount --bind "$GOLDEN" "$REPO/formal_math/.lake/packages"
  sudo mount -o remount,ro,bind "$REPO/formal_math/.lake/packages"
fi
mount | grep "$WORK"
