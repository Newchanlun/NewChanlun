cd repo/formal_math
sed -n '312,355p;640,667p' Chan/Proofs/CenterBasics.lean
grep -nE '(theorem|def) ' Chan/Proxy/*.lean | head -80
grep -R -En '^(private )?theorem .*(thirdShapeAt_position|thirdAt_imp|readSamples_|posSum_|signedSum_|maAvgForce_|klineNormalize_|third.*At|window3_|hist.*[Dd]ea)' Chan | grep -vE 'Chan/Proofs/(CenterBasics|KlineBasics|ProxyKernel|StructImpulseBasics)' | head -130
grep -E -n '三难|归属|初稿|模型|3858|第一轮|第二轮|不可证|复用' /Volumes/AgentStorage/fm/tmp/fm-pre-verify-2635-r1/issue-2622.log | tail -13
