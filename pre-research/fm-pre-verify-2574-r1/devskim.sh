set -eu
mkdir -p scan
git -C checkout diff --name-only origin/main HEAD | while read -r f; do mkdir -p "scan/$(dirname "$f")"; cp "checkout/$f" "scan/$f"; done
docker run --rm --pull=never -v "$PWD/scan:/workspace" -w /workspace devskim-scanner:1.0.90 /workspace /workspace/out.sarif '**/.git/**'
mv scan/out.sarif logs/sarif.json
jq -r '.files[].path' checkout/.github/devskim-reviewed-1488.json > logs/fp-paths.txt
git -C checkout archive HEAD $(cat logs/fp-paths.txt) | tar -x -C checkout
cd checkout
python3 scripts/devskim_reviewed_false_positives.py --sarif ../logs/sarif.json --false-positives .github/devskim-reviewed-1488.json --source-root .
bash scripts/devskim_sarif_gate.sh --sarif ../logs/sarif.json --scanner-outcome success --artifact-name devskim-sarif --artifact-outcome success --retention-days 14 --expected-tool-name devskim --expected-tool-version 1.0.90+fb2d676ce4 --baseline .github/devskim-baseline.json --false-positives .github/devskim-reviewed-1488.json --source-root .
