"""Which single-A streams can clean single-object stages make from a given
one?  The closure of a set of periodic A streams under the transducers of
mealy.py, in exact integer arithmetic.

Everything is mod (3, 2): phi(t, x) = 2t - 3x is an isomorphism
Z^2 / <(3, 2)> -> Z, so an A's position is an integer and a stream is a
periodic word of increments phi(G_j) = phi(w_{j+1} - w_j) (w_{j+1} arrives
after w_j).  An object of type X with vector v has class phi(v - w) mod
m_X, m_X = phi(period of X) (84 for Ebar, F; 42 for E, Bbar; 14 for C, D,
B; 126 for G).  So only increments mod 252 matter in the clean model, and
the source lane's gap class is k = (phi(-G) - 10)/14 mod 6.

python3 -I closure.py [start ...]   start: 'gun', or a word of increments
                                   mod 252 like 214 or 60,32 (default gun)
"""
import os
import sys
from collections import deque
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'source'))
import mealy                                     # noqa: E402
from mealy import LIB, phi                      # noqa: E402
from srclib import good_cyclic                   # noqa: E402

MOD = 252
_PT = {}


def mX(X):
    G = LIB[X]
    return abs(phi((G.p, G.d)))


def ptable(X):
    """{class phi mod m_X: (kind, Y, rel phi mod m_Y, eps or None)}"""
    if X in _PT:
        return _PT[X]
    tab = mealy.table(X)
    m = mX(X)
    out = {}
    for c, (kind, d) in tab.items():
        k = phi(c) % m
        assert k not in out, (X, c)
        if kind in ('cross', 'one'):
            Y, rel, eps, nA = d
            if Y in LIB and LIB[Y].fam == 'A':
                out[k] = ('leaves', Y, None, eps)
            else:
                out[k] = (kind, Y, phi(rel), eps if nA else None)
        else:
            out[k] = (kind, d, None, None)
    _PT[X] = out
    return out


def kword(word):
    ks = []
    for g in word:
        p = (-g) % 84
        if p % 14 != 10:
            return None
        ks.append((p - 10) // 14)
    return tuple(ks)


def canon(word):
    n = len(word)
    for d in range(1, n + 1):
        if n % d == 0 and all(word[i] == word[i % d] for i in range(n)):
            word = word[:d]
            break
    n = len(word)
    return min(tuple(word[i:] + word[:i]) for i in range(n))


def run(X, c, word, maxsteps=5000):
    """Run object (X, c) on the periodic word.  Returns ('cycle', output
    word or (), eaten per cycle, cycle length, states) or (kind, info)."""
    m = mX(X)
    state = (X, c % m)
    seen = {}
    pos = 0                       # phi of the arriving A (exact, mod MOD)
    trace = []
    for j in range(maxsteps):
        key = (state, j % len(word))
        if key in seen:
            j0 = seen[key]
            cyc = trace[j0:]
            outs = [p for (st, p_in, e) in cyc for p in ([p_in + e] if e is not None else [])]
            L = len(cyc)
            adv = sum(word[(j0 + i) % len(word)] for i in range(L))
            if not outs:
                return ('absorber', L, [s for s, _, _ in cyc])
            inc = [(outs[i + 1] - outs[i]) % MOD for i in range(len(outs) - 1)]
            inc.append((outs[0] + adv - outs[-1]) % MOD)
            return ('cycle', tuple(inc), L - len(outs), L, [s for s, _, _ in cyc])
        seen[key] = j
        X_, c_ = state
        tab = ptable(X_)
        if c_ not in tab:
            return ('noclass', state)
        kind, Y, rel, eps = tab[c_]
        g = word[j % len(word)]
        trace.append((state, pos, eps))
        if kind not in ('cross', 'one'):
            return (kind, state, Y)
        state = (Y, (rel - g) % mX(Y))
        pos = (pos + g) % MOD
    return ('long', state)


def stream_of(spec):
    if spec == 'gun':
        return (214,)
    return tuple(int(z) % MOD for z in spec.split(','))


if __name__ == '__main__':
    starts = [stream_of(s) for s in (sys.argv[1:] or ['gun'])]
    todo = deque(canon(list(s)) for s in starts)
    seen = set(todo)
    edges = []
    while todo:
        s = todo.popleft()
        outs = {}
        other = {}
        for X in mealy.TYPES:
            for c in ptable(X):
                r = run(X, c, list(s))
                if r[0] == 'cycle':
                    w = canon(list(r[1]))
                    outs.setdefault((w, r[2]), []).append('%s%d' % (X, c))
                else:
                    other[r[0]] = other.get(r[0], 0) + 1
        ks = kword(s)
        print('stream', s, 'k', ks, 'pluggable' if ks and good_cyclic(list(ks)) else '', flush=True)
        for (w, eaten), who in sorted(outs.items(), key=lambda z: -len(z[1])):
            kw = kword(w)
            good = kw is not None and good_cyclic(list(kw))
            print('   -> %-28s k %-22s eats %d/cycle  from %d starts (%s)%s' % (
                w, kw, eaten, len(who), ' '.join(who[:4]), '  PLUGGABLE' if good else ''), flush=True)
            if w not in seen and len(w) <= 24:
                seen.add(w)
                todo.append(w)
        print('    other:', other, flush=True)
