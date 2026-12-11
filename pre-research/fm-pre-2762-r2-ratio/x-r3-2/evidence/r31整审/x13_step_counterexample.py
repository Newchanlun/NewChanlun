from fractions import Fraction as Q

prices = [Q(10)] * 13 + [Q(1), Q(30)]
anchor = 13
periods = (5, 13)

def sma(t, period):
    assert t + 1 >= period
    window = prices[t + 1 - period:t + 1]
    assert len(window) == period
    return sum(window, Q(0)) / period

def conquered(t, period):
    return any(prices[n] >= sma(n, period) for n in range(anchor, t + 1))

def zero_based_class(t):
    return next((i for i, period in enumerate(periods) if not conquered(t, period)), len(periods))

for t in (13, 14):
    mas = [sma(t, period) for period in periods]
    events = [conquered(t, period) for period in periods]
    c = zero_based_class(t)
    print(f"t={t}; close={prices[t]}; SMA5={mas[0]}; SMA13={mas[1]}; conquered={events}; c={c}; displayed_class={c + 1}")

c0 = zero_based_class(13)
c1 = zero_based_class(14)
assert (c0, c1) == (0, 2)
assert c1 - c0 == 2
assert not (c1 <= c0 + 1)
print(f"独立结论：c(14)-c(13)={c1-c0}，故 c(t+1)-c(t)<=1 为假；一般保留 c(t)<=c(t+1)<=m 不受此反例影响。")
