"""Hankel ranks of the D-visit count (and the total step count) for AT1/AT2, from D on the
blank right of a word w. H[p, s] = count(p s)."""
import sys, itertools
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from tm import MEMBERS, parse, visit
from hankel import words, rank_mod

def count(T, w, cap=10**7):
    res = visit(T, w, 3, cap); nd = 1; steps = 0
    while res[0] == 'V':
        steps += res[3]
        if res[2] == 3: nd += 1
        res = visit(T, res[1], res[2], cap)
    steps += res[1]
    return res[0], nd, steps

if __name__ == '__main__':
    mem, lp, ls, mode = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    T = parse(MEMBERS[mem])
    P = words(lp); S = [s for s in words(ls) if s]
    memo = {}
    def c(w):
        w = w.lstrip('0')
        if w not in memo: memo[w] = count(T, [int(x) for x in w])
        return memo[w]
    def val(r):
        k, nd, st = r
        return {'d': nd, 'steps': st, 'ind': int(k == 'H')}[mode]
    H = [[val(c(p + s)) for s in S] for p in P]
    print(mem, mode, len(P), 'x', len(S), 'rank', rank_mod(H), 'caps', sum(1 for r in memo.values() if r[0] == 'CAP'))
