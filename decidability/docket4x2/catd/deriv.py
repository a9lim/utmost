"""derivations of table outcomes: for a key and an outcome with growth g, a cell-process path that
produces it, recursively (the sub-visit outcomes used), down to depth D
python3 deriv.py SPEC SIDE K DFA R sim KEY [D]   KEY like 'A:10|1'"""
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import extcert as E
from walkabs import mirror
from why import fmt, key_s
SS = 'ABCDEFGH'
def parse_key(s):
    q, a = s.split(':')
    if '|' in a: p, l = a.split('|'); l = int(l)
    else: p, l = a.rstrip('$'), 0
    return (SS.index(q), (tuple(int(c) for c in p), l))
def derive(M, k, o, depth, ind=0, seen=None):
    """print one derivation of outcome o (r, a', g) of key k"""
    q, A = k
    pad = '  ' * ind
    if M.isblank(A):
        print(pad + 'blank word, simulated'); return
    for x, a0 in M.heads(A):
        # search the cell process for a path giving o
        path = find(M, q, x, a0, 0, o, A)
        if path is not None:
            print(pad + '%s reads %d over %s:' % (key_s(k), x, fmt(a0)))
            for step in path:
                print(pad + '   sub %s -> %s g%d (G=%d)' % (key_s(step[0]), key_s((step[1][0], step[1][1])), step[1][2], step[2]))
            if depth > 0:
                for step in path:
                    if step[1][2] > 0: derive(M, step[0], step[1], depth - 1, ind + 2)
            return
    print(pad + 'no derivation found')
def find(M, q, x, a, G, target, A, stack=()):
    t = M.T[(q, x)]
    if t is None: return None
    w, dr, q2 = t
    if dr == 'R':
        o = (q2, M.cons(w, a), G)
        oo = (o[0], o[1], M.wgrow(A, x, a, o)) if True else o
        return () if oo == target else None
    k2 = (q2, a)
    if (q, x, a, G) in stack: return None
    for o in sorted(M.S[k2], key=lambda o: -1 if o is None else -o[2]):
        if o is None: continue
        r = find(M, o[0], w, o[1], M.gadd(G, o[2]), target, A, stack + ((q, x, a, G),))
        if r is not None: return ((k2, o, M.gadd(G, o[2])),) + r
    return None
if __name__ == '__main__':
    a = sys.argv[1:]
    spec, side, K = a[0], a[1], int(a[2]); dfa = eval(a[3]); R = frozenset(eval(a[4])); sim = int(a[5]); key = parse_key(a[6])
    D = int(a[7]) if len(a) > 7 else 3
    M = E.Machine(mirror(spec) if side == 'R' else spec, K, dfa=dfa, R=R, strata=True, sim=sim)
    try: M.analyze()
    except E.Fail as e: print('verdict', e)
    outs = M.S.get(key)
    print(key_s(key), 'outcomes:', sorted([key_s((o[0], o[1])) + ' g%d' % o[2] for o in outs if o]))
    o = max((o for o in outs if o), key=lambda o: o[2])
    derive(M, key, o, D)
