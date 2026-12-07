from facts import git,H,B,R
from pathlib import Path
ranges={'AltBasics':[(262,271)],'PenStateMachine':[(30,62),(278,286),(419,437),(8282,8295),(8309,8321),(8326,8338),(8348,8365)],'PenTransitionCounterexamples':[(12,91)],'RhythmBasics':[(20,51),(172,180),(269,275),(316,322),(530,537)],'RhythmBlindDraft':[(23,42),(210,221),(241,255)]}
for line in (R/'paths.txt').read_text().splitlines():
    path=line.split('\t')[1]
    name=Path(path).stem
    if name not in ranges:continue
    lines=git('show',H+':'+path).decode().splitlines()
    print(name)
    for start,end in ranges[name]:
        for n in range(start,end+1):print(f'{n}: {lines[n-1]}')
basepath='formal_math/Chan/Defs/Signal/Rhythm.lean'
lines=git('show',B+':'+basepath).decode().splitlines()
print(basepath)
for n in range(23,64):print(f'{n}: {lines[n-1]}')

