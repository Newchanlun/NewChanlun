#!/usr/bin/env bash
set -euo pipefail

OUT="/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm33/inputs"
mkdir -p "$OUT"

fetch() {
  local path="$1"
  local ref="$2"
  local dest="$3"
  local target="${OUT}/${dest}"
  if [ -s "$target" ]; then
    echo "CACHED $dest"
    return 0
  fi
  local tmp="${target}.part"
  for i in 1 2 3 4 5; do
    if gh api "repos/Newchanlun/NewChanlun/contents/${path}?ref=${ref}" \
      -H "Accept: application/vnd.github.raw" > "$tmp" 2>/dev/null && [ -s "$tmp" ]; then
      mv "$tmp" "$target"
      echo "FETCHED $dest (try $i)"
      return 0
    fi
    rm -f "$tmp"
    sleep 1
  done
  echo "FAILED $dest" >&2
  exit 1
}

fetch "pack/w4-stmts/draft/Fm33Stmts.revised.lean" "562cdcb9944a54c9abb6af1c0d931f04e3a842d2" "Fm33Stmts.revised.lean"
fetch "pack/w4-stmts/draft/Fm33CexWitnesses.lean" "562cdcb9944a54c9abb6af1c0d931f04e3a842d2" "Fm33CexWitnesses.lean"
fetch "pack/w4-stmts/cex-local/fm33/REPORT.md" "562cdcb9944a54c9abb6af1c0d931f04e3a842d2" "cex-REPORT.md"
fetch "pack/w4-stmts/draft/Fm33Stmts.lean" "009b46f7567674b31be6ea598712550e87623483" "Fm33Stmts.orig.lean"
fetch "pack/w4-stmts/draft/Fm33Witnesses.lean" "009b46f7567674b31be6ea598712550e87623483" "Fm33Witnesses.orig.lean"
fetch "pre-research/fm-pre-w4-draft-fm33/REPORT.md" "978dc94c4dd5f8c3677c28830b0d9d5d050a05ad" "draft-REPORT.md"

if [ ! -s "${OUT}/issue-2696-full.txt" ]; then
  for i in 1 2 3 4 5; do
    if gh issue view 2696 --repo Newchanlun/NewChanlun --comments > "${OUT}/issue-2696-full.txt.part" && [ -s "${OUT}/issue-2696-full.txt.part" ]; then
      mv "${OUT}/issue-2696-full.txt.part" "${OUT}/issue-2696-full.txt"
      break
    fi
    sleep 1
  done
fi

shasum -a 256 \
  "${OUT}/Fm33Stmts.revised.lean" \
  "${OUT}/Fm33CexWitnesses.lean" \
  "${OUT}/cex-REPORT.md" \
  "${OUT}/Fm33Stmts.orig.lean" \
  "${OUT}/Fm33Witnesses.orig.lean" \
  "${OUT}/draft-REPORT.md"

SHA_REV=$(shasum -a 256 "${OUT}/Fm33Stmts.revised.lean" | awk '{print $1}')
SHA_CEX=$(shasum -a 256 "${OUT}/Fm33CexWitnesses.lean" | awk '{print $1}')

[ "$SHA_REV" = "5a51d53d114ac4ab0671081f0152efe81518cd0332951b6086b453a2d15630aa" ] || { echo "MISMATCH revised: $SHA_REV"; exit 1; }
[ "$SHA_CEX" = "7d54b5280b9c652629a37d6fff0578a949ab2a504cfcd6464b88bd0deec37be1" ] || { echo "MISMATCH cex witnesses: $SHA_CEX"; exit 1; }
echo "ALL_INPUT_SHAS_OK"
