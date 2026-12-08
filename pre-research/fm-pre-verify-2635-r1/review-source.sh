cd repo/formal_math
for f in Chan/Proofs/{CenterBasics,KlineBasics,ProxyKernel,StructImpulseBasics}.lean ChanTest/{CenterBasicsWitnesses,KlineBasicsWitnesses,ProxyKernelWitnesses,StructImpulseWitnesses}.lean; do echo "$f"; grep -n '^/-!' "$f"; done
nl -ba Chan/Proofs/StructImpulseBasics.lean | sed -n '405,442p;495,610p;688,701p;799,808p;894,948p'
cat -n ChanTest/CenterBasicsWitnesses.lean
sed -n '181,201p' ../../early/FM20.md
sed -n '78,92p' ../../early/FM30.md
sed -n '126,139p' ../../early/FM40a.md
grep -n '↑正文' ../docs/chanlun/text/blog/054*.md
