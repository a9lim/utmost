"""Run extcert on a side and, when V' fails in the potential, print the failing component's
offending edges with the cell-process path that reaches them (the sub-visits and growth).
python3 why.py SPEC SIDE K [DFA R] [sim=S] [wt=W vw]"""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import extcert as E
from walkabs import mirror

def fmt(a):
    p, l = a
    return ''.join(map(str, p)) + ('|%d' % l if l else '$')

def key_s(k):
    return 'ABCDEFGH'[k[0]] + ':' + fmt(k[1])

def paths_from(M, k, B, cap):
    """yield (k2, g1, path) for every sub-visit edge from full key k"""
    q, f = k
    todo = [(q, x, a0, 0, ()) for x, a0 in M.heads(f)]
    done = set()
    while todo:
        st = todo.pop()
        q1, x1, a1, g1, path = st
        if (q1, x1, a1, g1) in done: continue
        done.add((q1, x1, a1, g1))
        t = M.T[(q1, x1)]
        if t is None or t[1] == 'R': continue
        w, _, q2 = t
        for f2 in M.refine(a1):
            if M.issim(f2): continue
            yield (q2, f2), g1, path + (('call', key_s((q2, a1)), g1),)
        for o in M.S[(q2, a1)]:
            if o is None: continue
            todo.append((o[0], w, o[1], M.gadd(g1, o[2]),
                         path + (('ret', key_s((q2, a1)), 'ABCDEFGH'[o[0]] + ':' + fmt(o[1]), o[2]),)))

def main():
    args = sys.argv[1:]
    spec, side, K = args[0], args[1], int(args[2])
    rest = args[3:]
    dfa, R = E.DFA2, None
    kw = {}
    pos = [a for a in rest if '=' not in a and a != 'vw']
    if pos:
        dfa = eval(pos[0]); R = frozenset(eval(pos[1])) if len(pos) > 1 else None
    for a in rest:
        if a.startswith('sim='): kw['sim'] = int(a[4:])
        if a.startswith('wt='): kw['wt'] = E.parse_wt(a[3:])
        if a == 'vw': kw['vw'] = True
        if a.startswith('cap='): kw['cap'] = int(a[4:])
    sp = mirror(spec) if side == 'R' else spec
    M = E.Machine(sp, K, dfa=dfa, R=R, strata=True, **kw)
    orig = M.potential
    def pot():
        try:
            orig()
        except E.Fail as e:
            print('FAIL', e)
            # recompute edges and components, report edges with None weight inside a component
            B = len(M.fullkeys) + 1
            bad = []
            vkeys = [k for k in M.fullkeys if not M.issim(k[1])]
            for k in vkeys:
                for k2, g1, path in paths_from(M, k, B, M.cap):
                    if g1 >= M.cap and k2[1][1] != 0:
                        bad.append((k, k2, path))
            # which of these are in a cycle: k2 reaches k?
            adj = {}
            for k in vkeys:
                adj[k] = {k2 for k2, g, p in paths_from(M, k, B, M.cap)}
            def reach(a, b):
                seen = {a}; st = [a]
                while st:
                    u = st.pop()
                    if u == b: return True
                    for v in adj.get(u, ()):
                        if v not in seen: seen.add(v); st.append(v)
                return False
            n = 0
            for k, k2, path in bad:
                if reach(k2, k):
                    n += 1
                    if n <= int(os.environ.get('SHOW', '4')):
                        print(' ', key_s(k), '->', key_s(k2))
                        for step in path: print('     ', step)
            print('  in-cycle bad edges:', n, 'of', len(bad))
            raise
    M.potential = pot
    try:
        r = M.analyze()
        print('pass cost', M.cost, 'keys', len(M.S))
    except E.Fail as e:
        print('verdict', e)

if __name__ == '__main__':
    main()
