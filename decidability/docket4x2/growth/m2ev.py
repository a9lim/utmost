# M2 visit recursion F(x) = beta(00x) (4x2-tcounters.md 7.2) with an event log in
# absolute positions.  A call "at q" has x starting at tape cell q (the visit starts
# at q-2).  Words are near-first tuples, stripped.  Events, in time order:
#   ('land', q)   leaf F(1) at q: far end q -> q+1
#   ('drop', q)   leaf F(11) at q: far end q+1 -> q-2
#   ('leaf', q)   other leaf (far end unchanged)
#   ('nest', q)   the nested call F(u) of F(00x') at q starts (u at q+2)
#   ('esc', q)
import sys, itertools
sys.setrecursionlimit(1000000)

def strip(w):
    w = list(w)
    while w and w[-1] == 0:
        w.pop()
    return tuple(w)

class Esc(Exception):
    pass

def F(x, q, log):
    x = strip(x)
    if not x:
        log.append(('esc', q)); raise Esc
    if x[0] == 1:
        if len(x) == 1:
            log.append(('land', q)); return ('A', (1, 0, 0, 1))
        if len(x) == 2 and x[1] == 1:
            log.append(('drop', q)); return ('A', (1,))
        log.append(('leaf', q))
        if x[1] == 0:
            return ('A', strip((1, 0, 0, 1) + x[2:]))
        return ('A', strip((1, 0, 0, 0) + x[2:]))
    k = 0
    while 1 + k < len(x) and x[1 + k] == 1:
        k += 1
    if k >= 1:
        if 1 + k >= len(x):
            log.append(('esc', q)); raise Esc
        T, v = F(x[2 + k:], q + 2 + k, log)
        return ('A', strip((1, 0) + (0,) * k + v))
    T, v = F(x[2:], q + 2, log)
    if T == 'D':
        return ('A', strip((1, 0) + v))
    u = v[2:]
    log.append(('nest', q))
    T2, v2 = F(u, q + 2, log)
    return ('D', strip((0, 0) + v2))

def run(x):
    """returns (outcome, word or None, log)"""
    log = []
    try:
        T, v = F(x, 0, log)
        return T, v, log
    except Esc:
        return 'E', None, log

def runs1(w):
    return sum(1 for i, c in enumerate(w) if c == 1 and (i == 0 or w[i - 1] == 0))

def farprofile(x, log):
    """far end (index of last 1, in x's coordinates) after each event; start |x|-1"""
    f = len(strip(x)) - 1
    prof = [f]
    for e, q in log:
        if e == 'land':
            assert q == f, (x, log, q, f)
            f = q + 1
        elif e == 'drop':
            assert q + 1 == f, (x, q, f)
            f = q - 2
        prof.append(f)
    return prof

def words(n):
    for x in itertools.product((0, 1), repeat=n):
        if n == 0 or x[-1] == 1:
            yield x

if __name__ == '__main__':
    N = int(sys.argv[1])
    for n in range(1, N + 1):
        worst = {}
        for x in words(n):
            o, v, log = run(x)
            prof = farprofile(x, log)
            X = max(prof) - prof[0]
            lam = sum(1 for e, _ in log if e == 'land')
            R = runs1(x)
            for key, val in (('X-R', X - R), ('lam-R', lam - R)):
                if key not in worst or val > worst[key][0]:
                    worst[key] = (val, x)
        print(n, {k: (v[0], ''.join('1' if c else '.' for c in v[1])) for k, v in worst.items()})
