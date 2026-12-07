set -eu
D=/Volumes/AgentStorage/fm/tmp/fm-pre-verify-2617-r1
W=/Volumes/AgentStorage/fm/work/verify-2617-r1
R=Newchanlun/NewChanlun
H=7171ee197302ab0a101903ffd29b2ff4ec73a53e
B=47b8cdd626e3e3ed93d7ceff7c1cb5e697da7295
git clone -q --depth 2 --single-branch --branch proof/fm-w3-foundation-batch2 --no-checkout --filter=blob:none https://github.com/Newchanlun/NewChanlun.git "$W"
cd "$W"
git sparse-checkout init --cone
git sparse-checkout set formal_math
git checkout -q --detach "$H"
git fetch -q --depth=1 origin "$B" 9bd14c19b444ebd06f910451252eff7a74404a38 08fa3fb38b3855a3a931156498f6269c9006f0db 7cd9d1d8d36ebdef53d23a55e5c401e7472e4641
git diff --name-status "$B" "$H" > "$D/paths.txt"
git diff "$B" "$H" | git patch-id --stable > "$D/patchid.txt"
git rev-parse "$B:formal_math/verification/runner/run.py" > "$D/runner-blob.txt"

