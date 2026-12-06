#!/bin/bash
set -u
A="$PWD"
sed -i '' 's/if_neg hnm/ite_eq_right hnm/g' scripts/nonmain.py; python3 scripts/nonmain.py
(scripts/env.sh build/combo/formal_math lake env lean -DautoImplicit=false -DwarningAsError=true "$A/scripts/Arms.lean" >logs/arms.log 2>&1; echo $? >logs/arms.exit)&
(scripts/env.sh build/research lake env lean -DautoImplicit=false -DwarningAsError=true "$A/scripts/Scan.lean" >logs/axioms.log 2>&1;echo $? >logs/axioms.exit)&
wait
