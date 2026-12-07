#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
A=$PWD
M=/Volumes/AgentStorage/fm/tmp/pre-research-mirror-git
MAIN=/Users/silencehan/Projects/NewChanlun
test ! -e checkout
git clone -q --shared --no-checkout "$MAIN" checkout
git -C checkout sparse-checkout set --no-cone '/formal_math/' '/docs/agents/' '/docs/chanlun/text/blog/' '/.chanlun/definitions/'
git -C checkout checkout -q --detach cf482eae3b411769f6e7de4813453fdbf59e94ec
copy_source() {
  git -C "$M" archive "$1" "pre-research/$2" | tar -xf - -C "$A/checkout"
}
copy_source 96436e0fb5ea131756ea1af9e655d1eba9536ae1 fm-pre-2597-second
copy_source c0b5fc9289ed89dd1a59c8eb5ca220a1c1f244ae fm-pre-2296-seal-audit
copy_source 3fe347463a765ac3c6c9ca6d3a2c469a3fecce8f fm-pre-2296-seal-review
