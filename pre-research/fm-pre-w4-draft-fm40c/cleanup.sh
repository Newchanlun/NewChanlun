set -eu
task=/var/tmp/fm-pre-w4-draft-fm40c
test -d "$task"
test "$(realpath "$task")" = "$task"
findmnt -rn -o TARGET | awk -v d="$task" '$0 == d || index($0, d "/") == 1 { print; n++ } END { exit (n > 0) }'
rm -rf -- "$task"
test ! -e "$task"
printf '%s\n' '已核无挂载点并清理本任务 OrbStack 目录。'
