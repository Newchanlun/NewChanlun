#!/bin/bash
set -eu
{
 printf '核验结论：**BLOCK**。W1 的时点 12 是回看得到的块边界，不是两块已经完成的观察时点。手构帧和塔的适用范围也须补齐。\n\n'
 cat checks.md
 printf '\n```text\n'
 cat gate.log
 printf '```\n\n'
 cat findings.md
 printf '\n\n'
 cat other.md objects.md theorems.md
 printf '\n发评前再读：头与正文均未变。正文 8881 字节，SHA-256 为 `9be2295e9f361412da59430026283eec8d330853bbf29612196a30eb6fdb1910`。远端 main（直接读 refs/heads/main）：`%s`。\n' "$(cat main.log)"
} > comment.md
cat comment.md >> REPORT.md
wc -c comment.md

