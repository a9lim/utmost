import sys, inspect, textwrap
sys.path.insert(0, '/private/tmp/claude-501/s/108434598446/scratchpad/tailc')
import rep, extcert as E, tailcert as TC
from walkabs import mirror
E.STEPS = 20000
src = textwrap.dedent(inspect.getsource(E.Machine.potential)).replace('(g1 - 1) * B + 1', '(g1 - 1) * B').replace('(ext(f2[0]) - self.lo(f)) * B + 1', '(ext(f2[0]) - self.lo(f)) * B')
src = src.replace("self.nedges = sum", "self.edges = edges; self.nedges = sum")
ns = dict(E.__dict__); exec(src, ns)
class TM(E.Machine): potential = ns['potential']
spec, side = sys.argv[1], sys.argv[2]
dfa, R = TC.tail_dfa(spec, side)[:2]
M = TM(mirror(spec) if side == 'R' else spec, 3, dfa=dfa, R=R, strata=True, sim=3)
print(M.analyze(), len(dfa), 'B', M.B)
tight = [(k, k2, wt) for k, out in M.edges.items() for k2, wt in out.items()
         if wt is not None and M.rank[k2] == M.rank[k] and M.pot[k] == M.pot[k2] + wt]
# zero-weight cycles among tight edges
import collections
g = collections.defaultdict(list)
for k, k2, wt in tight: g[k].append(k2)
def reach(a, b):
    seen = {a}; st = [a]
    while st:
        x = st.pop()
        for y in g[x]:
            if y == b: return True
            if y not in seen: seen.add(y); st.append(y)
    return False
cyc = [(k, k2, wt) for k, k2, wt in tight if reach(k2, k)]
print(len(tight), 'tight edges,', len(cyc), 'on tight cycles')
for k, k2, wt in cyc[:30]:
    print('  ', 'ABCD'[k[0]], k[1], '->', 'ABCD'[k2[0]], k2[1], 'wt', wt, 'pot', M.pot[k], M.pot[k2])
