#!/usr/bin/env bash
set -eu
case " $* " in
  *" clone "*)
    printf 'PROBE STOP: attempted git clone; cwd=%s; args=%s\n' "$PWD" "$*" | tee -a "$FM_GUARD_LOG" >&2
    exit 125 ;;
esac
exec /usr/bin/git "$@"
