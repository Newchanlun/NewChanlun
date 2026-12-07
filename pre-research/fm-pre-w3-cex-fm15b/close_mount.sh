#!/bin/bash
set -eu
pkg="$PWD/build/formal_math/.lake/packages"
findmnt -rn -M "$pkg" -o TARGET,VFS-OPTIONS
sudo -n umount "$pkg"
if findmnt -rn -M "$pkg"; then exit 1; fi
echo '已卸载本任务只读包挂载。'
