"""Are the real per-key weight bounds closed? Replace lexcert's table by the real outcomes (on
tails up to N cells) of every key, each with its real largest change of the weight past the
prefix, and read each key's cell process through it: a computed bound above the real one is where
per-key weight bounds pump.

realw.py SPEC SIDE K N [WT] [SIM]   (WT ones | zeros | ext | a Python literal; default ones)
"""
import os, sys, collections
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..'))
sys.path.insert(0, os.path.join(HERE, '..', 'catd'))
import extcert as E
import lexcert as LX
from walkabs import mirror
from why import fmt, key_s
from cg import Side

spec, side, K, N = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
wt = sys.argv[5] if len(sys.argv) > 5 else 'ones'
if wt not in ('ones', 'zeros', 'ext'):
    wt = eval(wt)
sim = int(sys.argv[6]) if len(sys.argv) > 6 else 0
sd = Side(spec, side)
rows, tl = sd.dfa
dfa = tuple(tuple(r) for r in rows)
M = LX.Machine(mirror(spec) if side == 'R' else spec, K, dfa=dfa, R=frozenset(tl | {0}), wt=wt, sim=sim, cap=8)
try:
    print('lexcert:', M.analyze())
except E.Fail as e:
    print('lexcert:', e)


def mu(w):
    return M.mu(tuple(w), 0)


real = collections.defaultdict(dict)
cnt = collections.Counter()
words = sd.tails(N)
for (q, A) in list(M.S):
    for u in words:
        if not M.describes(A, u):
            continue
        cnt[(q, A)] += 1
        r = sd.visit(q, u)
        if r[0] == 'H':
            real[(q, A)][None] = None
        elif r[0] == 'R':
            w = r[2]
            f = M.full(w)
            o = (r[1], f, min(M.cap, max(0, len(w) - len(u))))
            d = mu(w[len(f[0]):]) - mu(u[len(A[0]):])
            real[(q, A)][o] = max(real[(q, A)].get(o, -99), d)
M.S = {k: set(v) for k, v in real.items()}
M.D = {}
for k, v in real.items():
    for o, d in v.items():
        M.D[(k, o)] = d
for k in M.S:
    M.deps.setdefault(k, set())
bad = 0
for k in sorted(M.S, key=lambda k: (len(k[1][0]), str(k))):
    if M.isblank(k[1]) or M.issim(k[1]) or cnt[k] < 3:
        continue
    try:
        ev = M.evaluate(k)
    except KeyError:
        continue
    except E.Fail as e:
        print(key_s(k), e)
        continue
    for o, d in ev.items():
        if o is None:
            continue
        rd = real[k].get(o)
        if rd is None:
            # an outcome the real table lacks
            bad += 1
            if bad <= 8:
                print('%-14s new outcome %s:%s g%d d=%s' % (key_s(k), 'ABCDEFGH'[o[0]], fmt(o[1]), o[2], d))
        elif d is None or d > rd:
            bad += 1
            if bad <= 8:
                print('%-14s outcome %s:%s g%d real d=%d, read through the real table d=%s' % (key_s(k), 'ABCDEFGH'[o[0]], fmt(o[1]), o[2], rd, d))
print('pumped:', bad, 'keys', len(M.S))
