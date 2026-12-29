"""visit with top-level sub-visit records: (q2, word_in, r, len_out, inner)"""
from vis import *
def visit3(M, q, u, steps=200000):
    T2, m, lent, lf = M
    tape = list(u) + [0] * 8; n = len(u)
    ext = n
    while ext and tape[ext - 1] == 0: ext -= 1
    pos = 0; sv = []; cur = None; inner = 0
    for _ in range(steps):
        if pos >= ext and lf[q]: return ('E', None, sv)
        if pos >= len(tape) - 1: tape += [0] * 64
        a = T2[q * 2 + tape[pos]]
        if a is None: return ('H', None, sv + ([tuple(cur) + ('H', None, inner)] if pos >= 1 and cur else []))
        w, d, q2 = a
        tape[pos] = w
        if w and pos >= ext: ext = pos + 1
        elif not w and pos == ext - 1:
            while ext and tape[ext - 1] == 0: ext -= 1
        npos = pos + d
        if pos == 0 and npos == 1: cur = [q2, tuple(tape[1:ext])]; inner = 0
        elif pos == 1 and npos == 2: inner += 1
        elif pos == 1 and npos == 0: sv.append(tuple(cur) + (q2, max(0, ext - 1), inner)); cur = None
        pos = npos; q = q2
        if pos < 0: return (q, tuple(tape[:ext]), sv)
    return ('?', None, sv + ([tuple(cur) + ('?', None, inner)] if cur else []))
