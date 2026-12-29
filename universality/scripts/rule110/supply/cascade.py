"""Clean-collision simulator for a list of objects in an A stream, splits
included.

Objects are kept left to right as (type, P) with P = phi(v) mod m_type
(phi(t, x) = 2t - 3x; mod (3, 2) it is an isomorphism to Z, so an A's
position is an exact integer).  Each arriving A (integer position p) meets
the objects in order: class (P - p) mod m_X, catalog outcome; products are
placed at p + phi(rel) (rel = product vector minus the A's reference vector
in the catalog collision), an A that survives moves to p + eps and goes on
to the next object.  A two-product outcome (a split) inserts both, in the
catalog's left-to-right order; left-moving B-family products sit upstream
and eat the next A's (A + B -> nothing, A + Bbar -> B).  This is exact
when every collision is the catalog's isolated two-body collision, i.e.
the objects are far enough apart.

Then the closure of a set of periodic streams under one-object starts
(every type and class), with the cascade run until its state (relative to
the next arriving A) repeats.

python3 -I cascade.py [stream ...]    (as closure.py; default gun)
"""
import os
import sys
from collections import deque
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'swap'))
sys.path.insert(0, os.path.join(HERE, '..', 'source'))
import catalog                                   # noqa: E402
import st                                        # noqa: E402
from st import LIB                               # noqa: E402
from srclib import good_cyclic                   # noqa: E402

MOD = 2520            # a multiple of every m (14, 42, 84, 126) and of 252
TYPES = ['Ebar', 'E1', 'E2', 'E3', 'C1', 'C2', 'C3', 'D1', 'D2', 'F', 'G1',
         'Bbar']


def phi(v):
    return 2 * v[0] - 3 * v[1]


def m_of(X):
    G = LIB[X]
    return abs(phi((G.p, G.d)))


_T = {}


def table(X):
    """{class phi: (products [(name, rel phi)], eps or None, settled)}"""
    if X in _T:
        return _T[X]
    seen = catalog.classes('A', X)
    m = m_of(X)
    out = {}
    for c, (v1, v2, outs, ok) in seen.items():
        prods = []
        eps = None
        nA = 0
        for n, v in outs:
            rel = phi((v[0] - v1[0], v[1] - v1[1]))
            if n == 'A':
                nA += 1
                eps = rel
            else:
                prods.append((n, rel))
        if nA > 1:
            eps = None
        out[phi(c) % m] = (prods, eps if nA == 1 else None, ok and nA <= 1)
    _T[X] = out
    return out


def is_A(n):
    return LIB[n].fam == 'A'


class Cascade:
    def __init__(self, objs):
        self.objs = list(objs)          # [(name, P)] left to right
        self.bad = None

    def feed(self, p):
        """One A at position p arrives from the left; returns the exit
        position or None if absorbed.  Sets self.bad on an outcome the
        model can't follow."""
        i = 0
        while i < len(self.objs):
            X, P = self.objs[i]
            if is_A(X):
                self.bad = 'A-family product %s' % X
                return None
            tab = table(X)
            m = m_of(X)
            c = (P - p) % m
            if c not in tab:
                self.bad = 'no class %s %d' % (X, c)
                return None
            prods, eps, ok = tab[c]
            if not ok:
                self.bad = 'unsettled %s %d' % (X, c)
                return None
            new = []
            for n, rel in prods:
                if is_A(n):
                    self.bad = 'A-family product %s' % n
                    return None
                new.append((n, (p + rel) % MOD))
            self.objs[i:i + 1] = new
            if eps is None:
                return None
            p = p + eps
            i += len(new)
        return p

    def key(self, p):
        return tuple((X, (P - p) % m_of(X)) for X, P in self.objs)


def run(start, word, maxA=4000, maxobj=8):
    """start: [(name, class)] with classes relative to the first A (at 0)."""
    cas = Cascade([(X, c % MOD) for X, c in start])
    seen = {}
    p = 0
    outs = []
    for j in range(maxA):
        key = (cas.key(p), j % len(word))
        if key in seen:
            j0, o0 = seen[key]
            if not cas.objs:
                return ('gone', j0)
            cyc = outs[o0:]
            L = j - j0
            adv = p - P0[j0]
            if not cyc:
                return ('absorber', L, cas.key(p))
            inc = [cyc[i + 1] - cyc[i] for i in range(len(cyc) - 1)]
            inc.append(cyc[0] + adv - cyc[-1])
            return ('cycle', tuple(z % 252 for z in inc), L - len(cyc), L, cas.key(p))
        seen[key] = (j, len(outs))
        P0[j] = p
        q = cas.feed(p)
        if cas.bad:
            return ('bad', cas.bad, j)
        if q is not None:
            outs.append(q)
        if len(cas.objs) > maxobj:
            return ('grows', j)
        p += word[j % len(word)]
    return ('long', len(cas.objs))


P0 = {}


def kword(word):
    ks = []
    for g in word:
        q = (-g) % 84
        if q % 14 != 10:
            return None
        ks.append((q - 10) // 14)
    return tuple(ks)


def canon(word):
    word = list(word)
    n = len(word)
    for d in range(1, n + 1):
        if n % d == 0 and all(word[i] == word[i % d] for i in range(n)):
            word = word[:d]
            break
    n = len(word)
    return min(tuple(word[i:] + word[:i]) for i in range(n))


def stream_of(spec):
    if spec == 'gun':
        return (214,)
    return tuple(int(z) for z in spec.split(','))


def starts():
    for X in TYPES:
        for c in sorted(table(X)):
            yield [(X, c)]


if __name__ == '__main__' and sys.argv[1:2] != ['allwords']:
    todo = deque(canon(stream_of(s)) for s in (sys.argv[1:] or ['gun']))
    seen = set(todo)
    while todo:
        s = todo.popleft()
        res = {}
        other = {}
        for st0 in starts():
            r = run(st0, list(s))
            name = '%s%d' % st0[0]
            if r[0] == 'cycle':
                w = canon(r[1])
                res.setdefault((w, r[2]), []).append(name)
            else:
                k = r[0] if r[0] != 'bad' else 'bad:' + r[1].split()[0]
                other.setdefault(k, []).append(name)
        ks = kword(s)
        print('stream', s, 'k', ks, 'pluggable' if ks and good_cyclic(list(ks)) else '', flush=True)
        for (w, eaten), who in sorted(res.items(), key=lambda z: -len(z[1])):
            kw = kword(w)
            good = kw is not None and good_cyclic(list(kw))
            print('   -> %-30s k %-24s eats %d/cycle, %d starts (%s)%s' % (
                w, kw, eaten, len(who), ' '.join(who[:5]), '  PLUGGABLE' if good else ''), flush=True)
            if w not in seen and len(w) <= 24:
                seen.add(w)
                todo.append(w)
        print('    other:', {k: len(v) for k, v in other.items()}, flush=True)
        for k, v in other.items():
            if k not in ('gone',):
                print('      %s: %s' % (k, ' '.join(v[:12])), flush=True)


def allwords(n):
    """Every single-object start on every periodic word of n increments mod
    252 (all ether-consistent values): which non-pluggable inputs give a
    pluggable output?"""
    from itertools import product
    vals = list(range(4, 252, 14))
    words = sorted({canon(w) for w in product(vals, repeat=n)})
    words = [w for w in words if len(w) == n]
    hits = 0
    tally = {}
    for w in words:
        kin = kword(w)
        gin = good_cyclic(list(kin))
        for st0 in starts():
            r = run(st0, list(w))
            if r[0] != 'cycle':
                tally[r[0]] = tally.get(r[0], 0) + 1
                continue
            out = canon(r[1])
            kout = kword(out)
            gout = kout is not None and good_cyclic(list(kout))
            key = ('good' if gin else 'bad') + '->' + ('good' if gout else 'bad')
            tally[key] = tally.get(key, 0) + 1
            if gout and not gin:
                hits += 1
                print('HIT', w, kin, '->', out, kout, 'start %s%d' % st0[0],
                      'eats', r[2], 'of', r[3], flush=True)
    print('words', len(words), 'tally', tally, 'hits', hits, flush=True)


if __name__ == '__main__' and sys.argv[1:2] == ['allwords']:
    allwords(int(sys.argv[2]))
