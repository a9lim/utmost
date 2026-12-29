"""Single-object payloads in an A stream as Mealy machines.

An object X (vector v mod its period) is hit by A's arriving at vectors
w_0, w_1, ... (mod (3, 2)); the increments G_j = w_{j+1} - w_j are the
stream's input.  The collision class of A_j with X is c = (v - w_j) mod
L_X, L_X = <(3, 2), period of X> (swap lane's klass).  The swap catalog
gives, for each class, the outcome of the reference collision (A at v1,
X at v2): outputs [(name, v)].  For a single surviving non-A object Y at
v_Y (and possibly an A at w'), the next class is

    c' = (v_Y - v1 - G) mod L_Y,

independent of where the collision happened, and the A leaves displaced by
eps = phi(w' - v1) - phi(r) ... (an exact integer: phi = 2t - 3x vanishes
on (3, 2)).  So a payload of well-separated objects is a cascade of finite
transducers on increment words, which this script tabulates and runs.

python3 -I mealy.py table             # transitions of every (X, class)
python3 -I mealy.py run G...          # run every start state on a periodic
                                      # input word of increments (t,x;...)
"""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'swap'))
import st                                   # noqa: E402
import catalog                              # noqa: E402
from st import LIB                          # noqa: E402

TYPES = ['Ebar', 'E1', 'E2', 'E3', 'C1', 'C2', 'C3', 'D1', 'D2', 'F', 'G1',
         'Bbar']
GUN = (77, -20)


def phi(v):
    return 2 * v[0] - 3 * v[1]


def basis(X):
    G = LIB[X]
    return st.hnf([(3, 2), (G.p, G.d)])


def red(X, v):
    return st.reduce(v, basis(X))


_TAB = {}


def table(X):
    """{class: (kind, data)}: kind 'cross' (dX vector, eps), 'one' (Y, vY -
    v1, eps or None), 'other' (names)."""
    if X in _TAB:
        return _TAB[X]
    seen = catalog.classes('A', X)
    out = {}
    for c, (v1, v2, outs, ok) in seen.items():
        names = [n for n, v in outs]
        nonA = [(n, v) for n, v in outs if n != 'A']
        As = [(n, v) for n, v in outs if n == 'A']
        eps = None
        if len(As) == 1:
            w = As[0][1]
            eps = phi((w[0] - v1[0], w[1] - v1[1]))
        if not ok:
            out[c] = ('unsettled', names)
        elif len(nonA) == 1 and len(As) <= 1:
            Y, vY = nonA[0]
            rel = (vY[0] - v1[0], vY[1] - v1[1])
            kind = 'cross' if (Y == X and len(As) == 1) else 'one'
            out[c] = (kind, (Y, rel, eps, len(As)))
        elif not outs:
            out[c] = ('vanish', [])
        else:
            out[c] = ('other', names)
    _TAB[X] = out
    return out


def step(X, c, G):
    """One A arrives at class c of X; G = increment to the next A.  Returns
    (kind, (Y, c'), eps) with c' the class the next A meets, or (kind,
    names, None) when the outcome isn't a single object."""
    tab = table(X)
    if c not in tab:
        return ('?', None, None)
    kind, d = tab[c]
    if kind in ('cross', 'one'):
        Y, rel, eps, nA = d
        if Y not in LIB or LIB[Y].fam == 'A':
            return ('leaves', Y, eps)
        nc = red(Y, (rel[0] - G[0], rel[1] - G[1]))
        return (kind, (Y, nc), eps if nA else None)
    return (kind, d, None)


def run(X, c, word, n=200):
    """Run state (X, c) on the periodic input word; returns the trace of
    (state, kind, eps) until a state repeats at the same input phase or the
    object leaves the single-object world."""
    seen = {}
    trace = []
    st_ = (X, c)
    for j in range(n):
        key = (st_, j % len(word))
        if key in seen:
            return trace, seen[key]
        seen[key] = j
        kind, nxt, eps = step(st_[0], st_[1], word[j % len(word)])
        trace.append((st_, kind, eps))
        if kind not in ('cross', 'one'):
            return trace, None
        st_ = nxt
    return trace, None


def parse_word(s):
    return [tuple(int(z) for z in p.split(',')) for p in s.split(';')]


if __name__ == '__main__':
    if sys.argv[1] == 'table':
        for X in TYPES:
            tab = table(X)
            print('%s (%d classes)' % (X, len(tab)))
            for c in sorted(tab):
                print('   ', c, tab[c][0], tab[c][1])
    elif sys.argv[1] == 'run':
        word = parse_word(sys.argv[2]) if len(sys.argv) > 2 else [GUN]
        for X in TYPES:
            for c in sorted(table(X)):
                tr, loop = run(X, c, word)
                if loop is None:
                    last = tr[-1]
                    print('%-5s %-9s -> %s %s after %d' % (X, c, last[1], step(*last[0], word[0])[1], len(tr)))
                else:
                    cyc = tr[loop:]
                    sts = ' '.join('%s%s' % (s[0], s[1]) for s, k, e in cyc)
                    eps = [e for s, k, e in cyc]
                    print('%-5s %-9s -> cycle len %d (after %d): %s  eps %s' % (X, c, len(cyc), loop, sts, eps))
