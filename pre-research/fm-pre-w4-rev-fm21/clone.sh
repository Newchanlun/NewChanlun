set -eu
git -c http.version=HTTP/1.1 clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git repo
cd repo
git sparse-checkout set formal_math scripts
git -c http.version=HTTP/1.1 checkout --detach 10cd29857b1805699638177e05324c6cf152c2e5
git rev-parse HEAD
