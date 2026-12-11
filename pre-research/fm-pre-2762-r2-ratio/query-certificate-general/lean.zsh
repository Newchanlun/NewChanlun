#!/bin/zsh
source "${0:A:h}/env.zsh"
exec "$LEAN_BIN" -j1 -DwarningAsError=true "$@"
