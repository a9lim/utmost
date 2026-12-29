"""Is the real table closed? Replace extcert's table by the real outcomes (on tails up to N cells)
of every key, at the real growth, and read each key's cell process through it: an outcome the
real table lacks, at a growth above every real one, is where per-key growth bounds pump."""
import os
import sys, itertools, collections
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'catd'))
import extcert as E
from walkabs import mirror
from why import fmt, key_s
from vis import mach, visit, wordsR
from surv import D as DF
spec, side, K, N = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
dfa, R = DF[(spec, side)]
M = E.Machine(mirror(spec) if side == 'R' else spec, K, dfa=dfa, R=frozenset(R), strata=True, sim=K, cap=8)
try: M.analyze(); print('passes?')
except E.Fail as e: print('extcert:', e)
VM = mach(spec, side)
words = [w for n in range(0, N + 1) for w in wordsR(n, dfa, set(R))]
real = collections.defaultdict(set); cnt = collections.Counter()
for (q, A) in list(M.S):
    for u in words:
        if not M.describes(A, u): continue
        cnt[(q, A)] += 1
        r, w = visit(VM, q, u)
        if r == 'H': real[(q, A)].add(None)
        elif isinstance(r, int): real[(q, A)].add((r, M.full(w), max(0, len(w) - len(u))))
M.S = {k: set(v) for k, v in real.items()}
for k in list(M.S):
    for o in M.S[k]: M.D[(k, o)] = 0
for k in M.S: M.deps.setdefault(k, set())
bad = 0
for k in sorted(M.S, key=lambda k: (len(k[1][0]), str(k))):
    if M.isblank(k[1]) or M.issim(k[1]) or cnt[k] < 3: continue
    try: ev = M.evaluate(k)
    except KeyError as e: continue
    gr = max([o[2] for o in real[k] if o], default=-1)
    ge = max([o[2] for o in ev if o], default=-1)
    if ge > gr:
        bad += 1
        if bad <= 6:
            print(key_s(k), 'words', cnt[k], 'real max growth', gr, 'read through the real table', ge)
print('keys whose cell process, read through the real table, grows more than they really do:', bad, 'of', len(M.S))
