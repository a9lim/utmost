"""(4, 4) with a marked wall: the wall cell is written 2 or 3, one bit of
memory per round. Each round gives X in {A, B, C} (the pass state before the
wall cell: A x_{b-1}=0, B x_{b-2}x_{b-1}=01, C =11). Unmarked: the shared
entries send A->B, B->C, C->C, and the blank entries (B,_), (C,_) write the
next marker f(B), f(C). Marked: (X, 3) may go to any Y in {A, B, C}; then
(A, _) halts, (B, _) and (C, _) write f(B), f(C) as before.
Enumerates every (f, Y) and every initial marker: never halts on the settled
ether wall (all phases) but halts during A-glider arrivals.
Usage: python3 marked.py
"""
from itertools import product
def step(x): return (x & ~(x >> 1)) | (x ^ (x << 1))
E = "00010011011111"
def Xseq(x, T):
    out = []
    for _ in range(T):
        b1, b2 = (x >> 1) & 1, (x >> 2) & 1
        out.append('A' if b1 == 0 else ('B' if b2 == 0 else 'C')); x = step(x)
    return out
# settled ether walls (long strip, no arrivals in the window) and walls with A arrivals
settled, hit = [], []
for cut in range(14):
    s = ''.join(E[(i + cut) % 14] for i in range(14 * 20)).rstrip('0')
    xs = Xseq(int(s, 2), 1400)
    settled.append(xs[30:400]); hit.append(xs[30:1400])
def run(f, Y, m0, xs):
    m = m0
    for X in xs:
        if m == 'u': y = 'B' if X == 'A' else 'C'
        else:
            y = Y[X]
            if y == 'A': return True
        m = f[y]
    return False
good = []
for fB, fC, ya, yb, yc, m0 in product('uk', 'uk', 'ABC', 'ABC', 'ABC', 'uk'):
    f = {'B': fB, 'C': fC}; Y = {'A': ya, 'B': yb, 'C': yc}
    if any(run(f, Y, m0, s) for s in settled): continue
    nh = sum(run(f, Y, m0, h) for h in hit)
    if nh: good.append((nh, fB, fC, ya, yb, yc, m0))
print(f"automata silent on the settled ether wall and firing on arrivals: {len(good)}")
for g in sorted(good, reverse=True)[:10]: print('  hits', g[0], 'of 14; f(B),f(C)=', g[1:3], 'Y(A,B,C)=', g[3:6], 'm0=', g[6])
print('ether wall X sequence (one period):', ''.join(settled[0][:7]))
