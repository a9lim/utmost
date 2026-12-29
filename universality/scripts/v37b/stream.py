"""V37b as one self-generating stream (v37b-medium.md section 1).

The queue is groups s^a t.  Number the groups of the whole stream (the
initial word, then everything appended) n = 1, 2, ...; group n is read at the
entry q_n = qs[(p0 + n - 1) % P] and emits t^(b_n) s with b_n = q_n - a_n
(a_n > q_n is the halt).  With D(0) = X0 and D(n) = D(n - 1) + b_n,

    a_m = #{k >= 1 : D(k) = m - 1}  (+ the initial word's trailing s at m = X0 + 1)

for m > X0, so A(m) = a_1 + ... + a_m = S0 + #{k >= 1 : D(k) < m}.

`run` returns the a and b of the stream (index 0 is group 1) and how it
ended.  `check_group_run` compares it with scripts/7x3var/v37b.py.
"""
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '7x3var'))


def run(qs, groups, tail, p0, nmax, cap=None):
    """Read up to nmax groups.  Returns (a, b, end) with end 'halt', 'empty',
    'cap' or 'ok'; on a halt b is one shorter than the groups read."""
    P = len(qs)
    a = list(groups)
    b = []
    pend = tail
    cap = cap or 10 * nmax + 10
    n = 0
    while n < nmax:
        if n >= len(a):
            # only s left: they all meet the next entry
            return a, b, ('halt' if pend > qs[(p0 + n) % P] else 'empty')
        q = qs[(p0 + n) % P]
        x = q - a[n]
        if x < 0:
            return a, b, 'halt'
        b.append(x)
        if x >= 1:
            a.append(pend)
            a.extend([0] * (x - 1))
            pend = 1
        else:
            pend += 1
        n += 1
        if len(a) > cap:
            return a, b, 'cap'
    return a, b, 'ok'


def D_of(b, X0):
    out, d = [X0], X0
    for x in b:
        d += x
        out.append(d)
    return out


def generations(b, X0):
    """Boundaries G_0 = X0, G_{g+1} = D(G_g)."""
    D = D_of(b, X0)
    G = [X0]
    while G[-1] < len(D) and D[G[-1]] > G[-1]:
        G.append(D[G[-1]])
        if G[-1] >= len(D):
            break
    return G


def check_identity(trials=500, seed=3):
    """a_m = #{k : D(k) = m - 1} beyond the initial word, on random runs."""
    rng = random.Random(seed)
    checked = 0
    for _ in range(trials):
        P = rng.randint(1, 6)
        qs = [rng.randint(0, 5) for _ in range(P)]
        X0 = rng.randint(1, 8)
        groups = [rng.randint(0, 2) for _ in range(X0)]
        tail = rng.randint(0, 2)
        p0 = rng.randrange(P)
        a, b, end = run(qs, groups, tail, p0, 400)
        D = D_of(b, X0)
        from collections import Counter
        mult = Counter(D[1:])
        top = D[-1]
        for m in range(X0 + 1, min(len(a), top) + 1):
            want = mult[m - 1] + (tail if m == X0 + 1 else 0)
            assert a[m - 1] == want, (qs, groups, tail, p0, m)
            checked += 1
    return checked


def check_group_run(trials=500, seed=4):
    """Against v37b.group_run on the same runs."""
    import v37b
    rng = random.Random(seed)
    agree = 0
    for _ in range(trials):
        P = rng.randint(1, 6)
        qs = [rng.randint(0, 5) for _ in range(P)]
        X0 = rng.randint(1, 8)
        groups = [rng.randint(0, 2) for _ in range(X0)]
        tail = rng.randint(0, 2)
        p0 = rng.randrange(P)
        nr = rng.randint(1, 80)
        ref = v37b.group_run(qs, groups, tail, p0, nr)
        a, b, end = run(qs, groups, tail, p0, nr)
        if ref in ('halt', 'empty'):
            assert end == ref, (qs, groups, tail, p0, nr, ref, end)
        else:
            assert end == 'ok', (qs, groups, tail, p0, nr, end)
            rest, ptr = ref
            g, t = v37b.groups_of(rest)
            assert g == a[nr:], (qs, groups, tail, p0, nr)
        agree += 1
    return agree


if __name__ == '__main__':
    print('identity checks', check_identity())
    print('agree with group_run', check_group_run())
