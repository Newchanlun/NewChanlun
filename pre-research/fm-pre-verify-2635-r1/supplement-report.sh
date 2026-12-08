set -e
cd repo
p=pre-research/fm-pre-w4-l1-supp-20-40a/REPORT.md
git log -1 --format='%H %cI %s' origin/wip/fm-pre-research-mirror -- "$p"
git show "origin/wip/fm-pre-research-mirror:$p" | grep -En 'c65511|全包|7/7|第一|第一级|证出|退出' | head -14
