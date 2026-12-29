"""fast visit simulator. Visits go left (cell 0 at the head, cell i deeper)."""
import os
import sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from walkabs import table, mirror, left_forever
S = 'ABCDEFGH'
def mach(spec, side):
    sp = mirror(spec) if side == 'R' else spec
    T, m = table(sp)
    lent = sorted({a[2] for a in T.values() if a and a[1] == 'L'})
    lf = [left_forever(T, q) for q in range(m)]
    # flat table: T2[q*2+x] = (w, +1/-1, q') or None
    T2 = [None] * (2 * m)
    for (q, x), a in T.items():
        if a: T2[q * 2 + x] = (a[0], 1 if a[1] == 'L' else -1, a[2])
    return T2, m, lent, lf
def visit(M, q, u, steps=200000, subs=False):
    """returns (r, word) | ('H', None) | ('E', None) | ('?', None); with subs, also the list of
    top-level sub-visits (q2, len_in, r, len_out) and per-level stuff"""
    T2, m, lent, lf = M
    tape = list(u) + [0] * 8; n = len(u)
    ext = n
    while ext and tape[ext - 1] == 0: ext -= 1
    pos = 0; sv = []; cur = None
    for _ in range(steps):
        if pos >= ext and lf[q]: return ('E', None, sv) if subs else ('E', None)
        if pos >= len(tape) - 1: tape += [0] * 64
        a = T2[q * 2 + tape[pos]]
        if a is None: return ('H', None, sv) if subs else ('H', None)
        w, d, q2 = a
        tape[pos] = w
        if w and pos >= ext: ext = pos + 1
        elif not w and pos == ext - 1:
            while ext and tape[ext - 1] == 0: ext -= 1
        npos = pos + d
        if subs:
            if pos == 0 and npos == 1: cur = (q2, max(0, ext - 1))
            elif pos == 1 and npos == 0: sv.append(cur + (q2, max(0, ext - 1)))
        pos = npos; q = q2
        if pos < 0: 
            word = tuple(tape[:ext])
            return (q, word, sv) if subs else (q, word)
    return ('?', None, sv) if subs else ('?', None)
def words(n, dfa, R):
    """all words of extent exactly n whose class (reverse DFA from the far end) is in R"""
    # build from the far end: last cell nonblank
    out = []
    def rec(suffix, l):
        if len(suffix) == n:
            if l in R: out.append(tuple(suffix))
            return
        for x in (0, 1):
            if not suffix and x == 0: continue
            l2 = dfa[l][x]
            rec([x] + suffix, l2)
    if n == 0: return [()]
    rec([], 0)
    return out
def wordsR(n, dfa, R):
    """only words all of whose suffixes are in R (tails are suffix closed)"""
    out = []
    def rec(suffix, l):
        if len(suffix) == n: out.append(tuple(suffix)); return
        for x in (0, 1):
            if not suffix and x == 0: continue
            l2 = dfa[l][x]
            if l2 in R: rec([x] + suffix, l2)
    if n == 0: return [()]
    rec([], 0)
    return out
