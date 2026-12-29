"""Minimal Mealy machines for one sweep of Rule 110 (and its square), as
sequential transducers with the least delay: left to right (R110F's
direction) and right to left (a pass that starts at the wall).  State =
the last cells read; minimised by partition refinement."""
from itertools import product
def F(l, c, r): return (c & (1 - l)) | (c ^ r)
def F2(a, b, c, d, e): return F(F(a, b, c), F(b, c, d), F(c, d, e))
def minimize(states, out, nxt):
    # out(s, b) -> output, nxt(s, b) -> state
    part = {}
    for s in states:
        part.setdefault(tuple(out(s, b) for b in (0, 1)), []).append(s)
    blocks = list(part.values())
    while True:
        idx = {s: i for i, bl in enumerate(blocks) for s in bl}
        nb = {}
        for s in states:
            key = (idx[s], tuple(idx[nxt(s, b)] for b in (0, 1)))
            nb.setdefault(key, []).append(s)
        if len(nb) == len(blocks): return len(blocks)
        blocks = list(nb.values())
# Rule 110 L->R, delay 1: state (x_{i-2}, x_{i-1}); reading x_i output new_{i-1}
S = list(product((0, 1), repeat=2))
print('R110 L->R:', minimize(S, lambda s, b: F(s[0], s[1], b), lambda s, b: (s[1], b)))
# Rule 110 R->L, delay 1: state (x_{i+1}, x_{i+2}); reading x_i output new_{i+1}
print('R110 R->L:', minimize(S, lambda s, b: F(b, s[0], s[1]), lambda s, b: (b, s[0])))
S4 = list(product((0, 1), repeat=4))
print('R110^2 L->R:', minimize(S4, lambda s, b: F2(*s, b), lambda s, b: s[1:] + (b,)))
print('R110^2 R->L:', minimize(S4, lambda s, b: F2(b, *s), lambda s, b: (b,) + s[:3]))
