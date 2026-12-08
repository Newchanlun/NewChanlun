#!/usr/bin/env bash
set -euo pipefail
repo=/var/tmp/fm-pre-w4-audit-draft-fm83/repo/formal_math
cd "$repo"
if test -d .lake/packages; then
  test ! -L .lake/packages
  find .lake/packages -type d -exec chmod u+w {} +
  rm -rf -- "$repo/.lake/packages"
fi
bash '/Volumes/AgentStorage/fm/tmp/fm-pre-w4-audit-draft-fm83/scripts/deps.sh'
bash '/Volumes/AgentStorage/fm/tmp/fm-pre-w4-audit-draft-fm83/scripts/lean-task.sh' deps Chan.Defs.Dynamics.Divergence Chan.Defs.Dynamics.StructImpulse Chan.Audit.Literal.DynamicsAndAudit Chan.Audit.Math.LiteralRefutations Mathlib.Tactic.FinCases Mathlib.Tactic.IntervalCases
bash '/Volumes/AgentStorage/fm/tmp/fm-pre-w4-audit-draft-fm83/scripts/lean-task.sh' check Chan/Audit/Separation/Fm83Consol.lean

