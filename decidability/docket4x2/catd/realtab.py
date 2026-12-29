"""table outcomes against real outcomes: for each key of the table, the real visits on every word it
describes up to N cells; report keys whose table growth exceeds every real growth by much
python3 realtab.py SPEC SIDE K DFA R sim N"""
import sys, itertools, collections
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import extcert as E
from walkabs import mirror
from why import fmt, key_s
from vp import visit, norm, mach
a = sys.argv[1:]
spec, side, K = a[0], a[1], int(a[2]); dfa = eval(a[3]); R = frozenset(eval(a[4])); sim = int(a[5]); N = int(a[6])
import os
M = E.Machine(mirror(spec) if side == "R" else spec, K, dfa=dfa, R=R, strata=True, sim=sim, cap=int(os.environ.get("CAP", "4")))
try: M.analyze()
except E.Fail as e: print('verdict', e)
T = M.T
words = [norm(u) for n in range(0, N + 1) for u in itertools.product((0, 1), repeat=n) if n == 0 or u[-1] == 1]
words = [u for u in words if M.clsfrom(u, 0) in M.R]
real = {}
for (q, A), outs in M.S.items():
    rg = collections.defaultdict(lambda: -99); cnt = 0
    for u in words:
        if not M.describes(A, u): continue
        cnt += 1
        r = visit(T, q, u, steps=50000)
        if isinstance(r[0], int):
            rg[r[0]] = max(rg[r[0]], len(r[1]) - len(u))
    tg = collections.defaultdict(lambda: -99)
    for o in outs:
        if o: tg[o[0]] = max(tg[o[0]], o[2])
    real[(q, A)] = (dict(rg), dict(tg), cnt)
bad = [(k, v) for k, v in real.items() if any(v[1][r] > v[0].get(r, -99) + 1 for r in v[1])]
bad.sort(key=lambda kv: (len(kv[0][1][0]), kv[0][1]))
for k, (rg, tg, cnt) in bad[:40]:
    print(key_s(k), 'words', cnt, 'real', {'ABCD'[r]: g for r, g in rg.items()}, 'table', {'ABCD'[r]: g for r, g in tg.items()})
print(len(bad), 'of', len(real))
