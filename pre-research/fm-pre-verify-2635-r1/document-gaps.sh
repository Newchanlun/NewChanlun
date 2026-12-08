cd repo/formal_math
for f in Chan/Proofs/{CenterBasics,KlineBasics,ProxyKernel,StructImpulseBasics}.lean ChanTest/{CenterBasicsWitnesses,KlineBasicsWitnesses,ProxyKernelWitnesses,StructImpulseWitnesses}.lean; do echo "$f"; grep -nE '^/--|^/-!|[0-9]{3}:[0-9]{1,3}' "$f"; done
