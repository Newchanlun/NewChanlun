#!/bin/zsh
source "${0:A:h}/runtime.zsh"
exec "$LEAN_BIN" -j1 -DwarningAsError=true --run Check.lean "$@"
