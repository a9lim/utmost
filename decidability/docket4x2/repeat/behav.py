"""A Nerode table whose experiments are visit outcomes, not only tail membership (4x2-repeat.md section 3).

python3 behav.py SPEC SIDE L d [K ...]: the classes of the tails of up to L - d cells by the rows
(e u in the tails, and the return state of the visit from each left-entered state on e u) for every
e of up to d cells; then Extent and the non-strict variant (repcert.RM) on that DFA."""
import sys, os, itertools, time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import extcert as E, tailccert as TCC, repcert as RC
from walkabs import table, mirror
E.STEPS = 20000

def behav_dfa(spec, side, L, d, steps=20000):
    T, _ = table(mirror(spec) if side == 'R' else spec)
    lent = sorted({a[2] for a in T.values() if a and a[1] == 'L'})
    S = TCC.closure(spec, side, L)
    memo = {}
    def f(w):
        w = E.norm(w)
        if w not in memo:
            memo[w] = (w in S,) + tuple(E.run_visit(T, w, q, steps)[0] for q in lent)
        return memo[w]
    Es = [e for k in range(d + 1) for e in itertools.product((0, 1), repeat=k)]
    U = sorted((u for u in S if len(u) <= L - d), key=lambda u: (len(u), u))
    ids = {('blank',): 0}; cls = {}; tailrow = {0: True}
    for u in U:
        key = ('blank',) if u == () else tuple(f(e + u) for e in Es)
        cls[u] = ids.setdefault(key, len(ids))
        tailrow[cls[u]] = True
    dead = len(ids); ids[('dead',)] = dead
    tr = {}
    for u in U:
        for x in (0, 1):
            v = E.norm((x,) + u)
            if v not in cls:
                if len(v) <= L - d and tr.setdefault((cls[u], x), dead) != dead: return None, len(U)
                continue
            if tr.setdefault((cls[u], x), cls[v]) != cls[v]: return None, len(U)
    dfa = tuple(tuple(0 if (a == 0 and x == 0) else dead if a == dead else tr.get((a, x), dead)
                      for x in (0, 1)) for a in range(len(ids)))
    return (dfa, frozenset(a for a in range(len(ids)) if a != dead)), len(U)

if __name__ == '__main__':
    spec, side, L, d = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
    Ks = [int(k) for k in sys.argv[5:]] or [3, 5]
    t0 = time.time()
    got, nu = behav_dfa(spec, side, L, d)
    print('tails', nu, 'time %.0fs' % (time.time() - t0), flush=True)
    if got is None: print('rows do not make a DFA'); sys.exit()
    dfa, R = got
    print('classes', len(dfa), flush=True)
    sp = mirror(spec) if side == 'R' else spec
    for K in Ks:
        for name, cls in (('Extent', E.Machine), ('Rep', RC.RM)):
            t1 = time.time()
            try:
                r = cls(sp, K, dfa=dfa, R=R, strata=True, sim=K).analyze()
            except E.Fail as e: r = str(e)
            print(K, name, r, '%.0fs' % (time.time() - t1), flush=True)
