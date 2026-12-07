#!/bin/bash
set -eu
# 在本任务目录，以只读金源挂载并从源码复核。mount.sh 只给本任务挂载。
orb -u root bash mount.sh
trap 'orb -u root umount "$PWD/formal_math/.lake/packages"' EXIT
orb bash lake.sh build --wfail Chan.Defs.Signal.RhythmTimeline Chan.Proofs.RhythmBasics ChanTest.RhythmTimelineWitnesses
bash compile.sh Collision Compare Legacy SealFixtures SealProperties SealCausal SealAux CoreProof DomainProof
bash compile.sh Policy PolicyLaws MorePolicy LivePolicy Active ReadLaws Causal ExactReview Sample
bash compile.sh NewCore More NewRead Repr Verified Extra Premises Gate GatePortable Edges
orb bash lake.sh env lean KernelUV.lean
orb bash lake.sh env lean PublicUV.lean
orb bash lake.sh env lean Dependencies.lean
orb bash lake.sh env lean Sweep.lean

