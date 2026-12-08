#!/usr/bin/env bash
set -eu
for arg in "$@"; do
  case "$arg" in
    *.lean)
      source_path=$(realpath -m -- "$arg")
      case "$source_path" in
        */mathlib/*)
          printf 'PROBE STOP: attempted Mathlib source build: %s\n' "$source_path" | tee -a "$FM_GUARD_LOG" >&2
          exit 125 ;;
      esac
      printf '%s\n' "$source_path" >> "$FM_LEAN_CALLS"
      ;;
  esac
done
export LEAN_SYSROOT="$FM_SYSROOT"
export LD_LIBRARY_PATH="$FM_SYSROOT/lib/lean${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"
exec "$FM_REAL_LEAN" "$@"
