"""Why ExtentLex fails: the edges inside a stratum component on which the weight may rise, with
the cell-process path and the weight bounds along it.
python3 lexwhy.py SPEC SIDE K DFA WT [sim=S]   (DFA, WT literals or dfa2/dfa3/ones/zeros)"""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import extcert as E
import lexcert as LX
from walkabs import mirror
from why import fmt, key_s

def lit(s):
    if s == 'dfa2': return E.DFA2
    if s == 'dfa3': return LX.DFA3
    if s in ('ones', 'zeros', 'ext'): return s
    return eval(s)

def edges_of(M, k):
    q, f = k
    mf = M.mu(f[0], f[1])
    todo = [(q, x, a0, 0, 0 if f[0] else -M.wt[a0[1]][x], ()) for x, a0 in M.heads(f)]
    done = set()
    while todo:
        q1, x1, a1, g1, D1, path = todo.pop()
        if (q1, x1, a1, g1, D1) in done: continue
        done.add((q1, x1, a1, g1, D1))
        t = M.T[(q1, x1)]
        if t is None or t[1] == 'R': continue
        w, _, q2 = t
        delta = None if D1 is None else M.mu(a1[0], a1[1]) - mf + D1
        for f2 in M.refine(a1):
            if M.issim(f2): continue
            yield (q2, f2), delta, g1, path + (('call', key_s((q2, a1)), 'g%d' % g1, 'D1=%s' % D1),)
        for o in M.S[(q2, a1)]:
            if o is None: continue
            d = M.D[((q2, a1), o)]
            todo.append((o[0], w, o[1], M.gadd(g1, o[2]), E.dadd(D1, d),
                         path + (('ret', key_s((q2, a1)), key_s((o[0], o[1])), 'g%d' % o[2], 'd=%s' % d),)))

def main():
    a = sys.argv[1:]
    spec, side, K, dfa, wt = a[0], a[1], int(a[2]), lit(a[3]), lit(a[4])
    sim = 0
    for x in a[5:]:
        if x.startswith('sim='): sim = int(x[4:])
    sp = mirror(spec) if side == 'R' else spec
    M = LX.Machine(sp, K, dfa=dfa, wt=wt, sim=sim)
    orig = M.potential
    def pot():
        try: orig()
        except E.Fail as e:
            print('FAIL', e)
            vkeys = [k for k in M.fullkeys if not M.issim(k[1])]
            adj = {k: {} for k in vkeys}
            for k in vkeys:
                for k2, delta, g, path in edges_of(M, k):
                    up = delta is None or delta > 0
                    if up and k2 not in adj[k]: adj[k][k2] = (delta, g, path)
                    adj[k].setdefault(k2, None)
            comps = LX.tarjan(vkeys, lambda v: list(adj[v]))
            n = 0
            for comp in comps:
                cs = set(comp)
                for v in comp:
                    for w2, info in adj[v].items():
                        if w2 in cs and info is not None:
                            n += 1
                            if n <= int(os.environ.get('SHOW', '3')):
                                print(' ', key_s(v), '->', key_s(w2), 'delta', info[0], 'g', info[1])
                                for s in info[2]: print('      ', s)
            print('  UP edges inside components:', n)
            raise
    M.potential = pot
    try:
        print(M.analyze(), M.cost)
    except E.Fail as e:
        print('verdict', e)

if __name__ == '__main__':
    main()
