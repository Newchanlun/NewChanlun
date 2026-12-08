#!/usr/bin/env bash
set -euo pipefail
base=6ee0c9cdf6ba31283d94883f2830aa833cde8109
head=9b1e4a171d8c430438e5b320117855f481cb56a3
fix=25cb738581a74b2e8cc7c443454f3480bb09ec59
old=25f7bebb53895d491a4618eede89bb391db47676
export TZ=UTC
git rev-parse HEAD
git merge-base "$base" "$head"
git diff "$base" "$head" | git patch-id --stable
git show -s --format='fix %H author=%ai committer=%ci UTC=%cd' --date=format-local:%FT%TZ "$fix"
git diff --numstat "$old" "$fix"
git rev-parse "$head^1" "$head^2"
git rev-parse "$old:formal_math/ChanTest/StructImpulseWitnesses.lean"
git rev-parse "d395dc1a1beaafa2acd56bb5c6edc16a023a3963:pack/w4-stmts/Fm40bWitnesses.lean"
git rev-parse "$head:formal_math/ChanTest/StructImpulseWitnesses.lean"
git diff -U1 "d395dc1a1beaafa2acd56bb5c6edc16a023a3963:pack/w4-stmts/Fm40bWitnesses.lean" "$head:formal_math/ChanTest/StructImpulseWitnesses.lean"
