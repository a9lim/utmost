"""well-founded derivations in extcert's table: run the fixpoint in rounds (Jacobi), record for each
new outcome the cell-process path that made it, then print the derivation tree of a target outcome,
marking cell processes where two sub-visits both grow"""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'catd'))
import extcert as E
from walkabs import mirror
from why import fmt, key_s
spec, side, K = sys.argv[1], sys.argv[2], int(sys.argv[3]); dfa = eval(sys.argv[4]); R = frozenset(eval(sys.argv[5]))
M = E.Machine(mirror(spec) if side == 'R' else spec, K, dfa=dfa, R=R, strata=True, sim=K, cap=8)
try: M.analyze()
except E.Fail as e: print('verdict', e)
keys = list(M.S)
# Jacobi rounds from empty, keys fixed
S = {k: {} for k in keys}   # outcome -> (round, path)
def paths(q, x, a, G, cur, path):
    t = M.T[(q, x)]
    if t is None: yield None, path; return
    w, dr, q2 = t
    if dr == 'R': yield (q2, M.cons(w, a), G), path; return
    k2 = (q2, a)
    for o in list(cur.get(k2, {})):
        if o is None: yield None, path + ((k2, None),); continue
        yield from paths(o[0], w, o[1], M.gadd(G, o[2]), cur, path + ((k2, o),))
rnd = 0
while True:
    rnd += 1; cur = {k: dict(v) for k, v in S.items()}; ch = False
    for k in keys:
        q, A = k
        if M.isblank(A) or M.issim(A):
            for o in M.S[k]:
                if o not in S[k]: S[k][o] = (rnd, 'sim'); ch = True
            continue
        for x, a0 in M.heads(A):
            for o, path in paths(q, x, a0, 0, cur, ()):
                oo = None if o is None else (o[0], o[1], M.wgrow(A, x, a0, o))
                if oo not in S[k]: S[k][oo] = (rnd, (x, a0, path)); ch = True
    if not ch: break
print('rounds', rnd)
def os_(o): return 'H' if o is None else '%s:%s g%d' % ('ABCDEFGH'[o[0]], fmt(o[1]), o[2])
def show(k, o, d, ind=0):
    rnd, how = S[k][o]
    pad = '  ' * ind
    if how == 'sim': print(pad + key_s(k), '->', os_(o), '(simulated)'); return
    x, a0, path = how
    gs = [p[1][2] for p in path if p[1] is not None]
    mark = '  <== two growths' if sum(1 for g in gs if g > 0) >= 2 else ''
    print(pad + '%s -> %s  [round %d] top %d over %s: %s%s' % (key_s(k), os_(o), rnd, x, fmt(a0),
          ', '.join('%s->%s' % (key_s(p[0]), os_(p[1])) for p in path), mark))
    if d > 0:
        for p in path:
            if p[1] is not None and p[1][2] > 0: show(p[0], p[1], d - 1, ind + 1)
best = None
for k in keys:
    for o, (r, how) in S[k].items():
        if o and o[2] >= 3 and (best is None or r < best[0]): best = (r, k, o)
if best: show(best[1], best[2], int(sys.argv[6]) if len(sys.argv) > 6 else 10)
else: print('no growth >= 3')
