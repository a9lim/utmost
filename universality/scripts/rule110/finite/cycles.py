"""Type-level loops under phases: how many turns each survives, at every
placement, and whether the survivors are causal.

A loop from loops.py is a path of words u = w_0 -> w_1 -> ... -> w_n
containing u again.  Under phases the path is a constraint: each step's
class must give exactly that step's products.  Following the path for T
turns with every relative placement of u free (symb.py) leaves a set of
cosets of placements on which it runs T turns; when it is empty the loop
dies within T turns at every placement.  For a pure cycle (w_n = u) the
survivors are then followed in time order with exact world lines (the
meeting time of two world lines; an event before the birth of one of its
inputs is acausal) from a few points of each surviving coset.

python3 -I cycles.py BASE.pkl COMP.pkl LOOPS.txt [T]
LOOPS.txt: loops.py output.
"""
import os
import sys
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import wl                     # noqa: E402
import symb                   # noqa: E402


def parse(path):
    loops = []
    for block in open(path).read().split('LOOP ')[1:]:
        lines = block.strip().split('\n')
        words = [l.split() for l in lines[1:] if l.startswith('      ')]
        loops.append((lines[0], words))
    return loops


def steps_of(words):
    """[(i, (x, y), products)] turning each word into the next."""
    out = []
    for a, b in zip(words, words[1:]):
        hit = None
        for i in range(len(a) - 1):
            k = len(b) - len(a) + 2
            if a[:i] == b[:i] and a[i + 2:] == b[i + k:] and k >= 0:
                hit = (i, (a[i], a[i + 1]), tuple(b[i:i + k]))
                break
        assert hit, (a, b)
        out.append(hit)
    return out


def follow(sy, seed, steps, turns):
    """Cosets (as the seed objects on them) on which the path runs `turns`
    times; the path must be a pure cycle for turns > 1 (w_n = u)."""
    live = [(list(seed), list(seed))]
    for t in range(turns):
        for (i, (x, y), prods) in steps:
            nxt = []
            for w, sd in live:
                X, Y = w[i], w[i + 1]
                assert (X.n, Y.n) == (x, y)
                for cls, z0, K in sy.branches(X, Y):
                    w2 = [o.sub(z0, K) for o in w]
                    pr = sy.fire(w2[i], w2[i + 1], cls)
                    if pr is None or tuple(o.n for o in pr) != prods:
                        continue
                    nxt.append((w2[:i] + pr + w2[i + 2:], [o.sub(z0, K) for o in sd]))
            live = nxt
        yield t + 1, live


def meet(m, x, vx, y, vy):
    sx, sy_ = m.vel(x), m.vel(y)
    return (Fr(vy[1]) - vy[0] * sy_ - vx[1] + vx[0] * sx) / (sx - sy_)


def timed(m, word, cap=2000):
    """Time-ordered run of a concrete word: earliest meeting first.  Returns
    (events, end, first acausal event or None)."""
    w = [(n, v, None) for n, v in word]
    n = 0
    acausal = None
    while n < cap:
        cand = [(meet(m, w[i][0], w[i][1], w[i + 1][0], w[i + 1][1]), i)
                for i in range(len(w) - 1) if m.approaching(w[i][0], w[i + 1][0])]
        if not cand:
            return n, 'END ' + ' '.join(o[0] for o in w), acausal
        tm, i = min(cand)
        (x, vx, bx), (y, vy, by) = w[i], w[i + 1]
        if acausal is None and ((bx is not None and tm < bx) or (by is not None and tm < by)):
            acausal = n
        p = m.fire(x, vx, y, vy)
        if p is None:
            return n, 'EXIT %s+%s' % (x, y), acausal
        w = w[:i] + [(nm, v, tm) for nm, v in p] + w[i + 2:]
        n += 1
    return n, 'RUNS', acausal


if __name__ == '__main__':
    m = wl.Model(sys.argv[1:3])
    sy = symb.Symb(m)
    T = int(sys.argv[4]) if len(sys.argv) > 4 else 6
    seen = set()
    for head, words in parse(sys.argv[3]):
        u = tuple(head.split(' => ')[0].split())
        pure = words[-1] == list(u)
        key = (u, tuple(map(tuple, words)))
        if key in seen or 'W' in u:     # W is the right edge of the row, not a glider
            continue
        seen.add(key)
        steps = steps_of(words)
        seed = symb.seed_free(m, list(u))
        counts = []
        last = None
        for t, live in follow(sy, seed, steps, T if pure else 1):
            counts.append(len(live))
            last = live
            if not live:
                break
        line = '%-24s %s %d steps: cosets surviving turns 1..: %s' % (
            ' '.join(u), 'pure' if pure else 'ctx ', len(steps), counts)
        if pure and last:
            k = len(seed[0].A[0])
            res = []
            for w, sd in last[:2]:
                for z in [(0,) * k] + [tuple(-1 if j == q else 0 for j in range(k)) for q in range(k)]:
                    conc = [(o.n, m.canon(o.n, o.at(z))) for o in sd]
                    n, end, ac = timed(m, conc)
                    res.append('%d%s' % (n, '' if ac is None else 'a'))
            line += '  timed events from coset points (a = acausal): ' + ' '.join(res)
        print(line, flush=True)
