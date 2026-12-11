#!/bin/zsh
source "${0:A:h}/env.zsh"
exec "$lean" -j1 -DwarningAsError=true "$@"
