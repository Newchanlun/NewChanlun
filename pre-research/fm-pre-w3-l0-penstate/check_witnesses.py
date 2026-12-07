#!/usr/bin/env python3
from fuzz_penstate import *

old_rule = PenRule(4, 0, False)

def check_state(ps, expected):
    bars = mk_point_bars(ps)
    ok_free = is_inclusion_free(bars)
    st = pen_online_state(old_rule, bars, 'earlier')
    assert ok_free and st == expected, f"FAIL state {ps}: free={ok_free} st={st} expected={expected}"
    print(f"OK state {expected}: {ps}")

check_state([2, 1, 2], ('up', 'extending'))
check_state([2, 1, 2, 1], ('up', 'forming'))
check_state([0, 1, 0], ('down', 'extending'))
check_state([0, 1, 0, 1], ('down', 'forming'))

def check_trans(ps, p, s, t):
    bars = mk_point_bars(ps)
    bars2 = mk_point_bars(ps + [p])
    ok_free = is_inclusion_free(bars2)
    st1 = pen_online_state(old_rule, bars, 'earlier')
    st2 = pen_online_state(old_rule, bars2, 'earlier')
    assert ok_free and st1 == s and st2 == t, f"FAIL trans {ps}+{p}: free={ok_free} {st1}->{st2} expected {s}->{t}"
    print(f"OK trans {s} -> {t}: {ps} + {p}")

check_trans([2, 1, 2], 3, ('up', 'extending'), ('up', 'extending'))
check_trans([2, 1, 2], 1, ('up', 'extending'), ('up', 'forming'))
check_trans([2, 3, 2], 1, ('down', 'extending'), ('down', 'extending'))
check_trans([0, 1, 0], 1, ('down', 'extending'), ('down', 'forming'))
check_trans([2, 1, 3, 2], 1, ('up', 'forming'), ('up', 'forming'))
check_trans([2, 1, 2, 1], 3, ('up', 'forming'), ('up', 'extending'))
check_trans([2, 1, 2, 1], 0, ('up', 'forming'), ('down', 'extending'))
check_trans([1, 2, 0, 1], 2, ('down', 'forming'), ('down', 'forming'))
check_trans([1, 2, 1, 2], 0, ('down', 'forming'), ('down', 'extending'))
check_trans([1, 2, 1, 2], 3, ('down', 'forming'), ('up', 'extending'))
