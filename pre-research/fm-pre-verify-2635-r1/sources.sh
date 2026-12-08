cd /var/tmp/fm-pre-verify-2635-r1
for f in pack/pack/w4-stmts/*.lean; do echo "$f"; head -22 "$f"; grep -E '^(namespace|open |end|section|variable|universe)' "$f"; done
for f in early/FM*.md; do echo "$f"; grep -nEi '主干|同题|特化|私有|private|已有' "$f"; done
f=$(ls repo/docs/chanlun/text/blog/054*)
nl -ba "$f" | sed -n '15,45p'
