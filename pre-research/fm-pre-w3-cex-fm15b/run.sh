#!/bin/bash
set -eu
source "$(dirname "$0")/lean_env.sh"
findmnt -rn -M "$PRJ/.lake/packages" -o VFS-OPTIONS | grep -qw ro
exec "$@"
