#!/usr/bin/env bash
set -euo pipefail
cd /var/tmp/fm-pre-w4-draft-fm21
src=/Users/silencehan/Projects/NewChanlun
base=10cd29857b1805699638177e05324c6cf152c2e5
git -c protocol.file.allow=always fetch --filter=blob:none --upload-pack='git -c uploadpack.allowFilter=true upload-pack' "$src" "$base"
git sparse-checkout set formal_math scripts
git -c protocol.file.allow=always -c remote.source.url="$src" -c remote.source.promisor=true -c 'remote.source.uploadpack=git -c uploadpack.allowFilter=true upload-pack' checkout --detach "$base"
git rev-parse HEAD
