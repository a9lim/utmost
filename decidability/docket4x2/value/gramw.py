"""lexcert (ExtentLex: weight first) with k-gram weights over the side's tail DFA.

gramw.py SPEC SIDE K SIM 'GRAMS'      e.g. '01:1 10:1 11:2'
The classes are the tail DFA (../catd/dfas.tsv) times the k-1 cells nearest the far end of
the rest (the first k-1 cells of the word below a cell); a cell x on a rest whose first cells
are s weighs GRAMS[x s] (missing grams weigh 0), the far end padded with blanks.
"""
import os, sys, itertools
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..'))
import extcert as E
import lexcert as LX
from walkabs import mirror
from cg import load_dfa


def product(rows, tl, k):
    """states (t, s), s the last k-1 symbols read (most recent first); state 0 = (0, 0...0)"""
    z = (0,) * (k - 1)
    idx = {(0, z): 0}
    order = [(0, z)]
    i = 0
    while i < len(order):
        t, s = order[i]
        i += 1
        for x in (0, 1):
            nt = rows[t][x]
            ns = ((x,) + s)[:k - 1]
            if (nt, ns) not in idx:
                idx[(nt, ns)] = len(order)
                order.append((nt, ns))
    dfa = tuple(tuple(idx[(rows[t][x], ((x,) + s)[:k - 1])] for x in (0, 1)) for t, s in order)
    R = frozenset(j for j, (t, s) in enumerate(order) if t in tl or t == 0)
    return dfa, R, order


def gram_weights(order, grams, k):
    wt = []
    for j, (t, s) in enumerate(order):
        row = []
        for x in (0, 1):
            if j == 0 and x == 0:
                row.append(0)
            else:
                row.append(grams.get((x,) + s, 0))
        wt.append(tuple(row))
    return tuple(wt)


def run(spec, side, K, sim, gs, cap=4):
    grams = {}
    for part in gs.split():
        g, v = part.split(':')
        grams[tuple(int(c) for c in g)] = int(v)
    k = max(len(g) for g in grams)
    rows, tl = load_dfa(spec, side) or ([[0, 1], [1, 1]], {0, 1})
    dfa, R, order = product(rows, set(tl), k)
    # keep only classes whose tail state is live (in tl) for R; dead ones stay out
    wt = gram_weights(order, grams, k)
    M = LX.Machine(mirror(spec) if side == 'R' else spec, K, dfa=dfa, R=R, wt=wt, sim=sim, cap=cap)
    try:
        r = M.analyze()
    except E.Fail as e:
        r = str(e)
    return r, M, dfa, R, wt


if __name__ == '__main__':
    spec, side, K, sim, gs = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
    r, M, dfa, R, wt = run(spec, side, K, sim, gs)
    print(r, 'classes', len(dfa), 'keys', len(M.S))
