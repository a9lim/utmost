"""Which keys and bounds make lexcert's 'the weight may rise on a cycle'.
lexdiag.py SPEC SIDE K DFA WT [SIM]"""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import lexcert as LX
import extcert as E
from walkabs import mirror
spec, side, K = sys.argv[1], sys.argv[2], int(sys.argv[3])
dfa = eval(sys.argv[4]); wt = sys.argv[5] if sys.argv[5] in ('ones', 'zeros', 'ext') else eval(sys.argv[5])
sim = int(sys.argv[6]) if len(sys.argv) > 6 else 0
M = LX.Machine(mirror(spec) if side == 'R' else spec, K, dfa=dfa, wt=wt, sim=sim)
try:
    print(M.analyze())
except E.Fail as e:
    print(e)
S = 'ABCDEFGH'
def ks(k):
    q, (p, l) = k
    return '%s:%s|%d' % (S[q], ''.join(map(str, p)), l)
# the outcomes and weight bounds of every key
bad = [(k, o, M.D[(k, o)]) for k in M.S for o in M.S[k] if o is not None and (M.D[(k, o)] is None or M.D[(k, o)] > 1)]
print('outcomes with bound none or > 1:', len(bad))
for k, o, d in sorted(bad, key=lambda t: ks(t[0]))[:40]:
    print('  %-14s -> %s:%s|%d g%d  d=%s' % (ks(k), S[o[0]], ''.join(map(str, o[1][0])), o[1][1], o[2], d))
