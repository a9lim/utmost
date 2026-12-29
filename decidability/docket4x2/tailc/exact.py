import sys, collections
sys.path.insert(0, '/Users/a9lim/Work/utmost/.claude/worktrees/agent-a4d713cca74ce0bad/decidability/docket4x2')
import extcert as E
from walkabs import table, mirror

def exact_tails(spec, side, L, steps=100000):
    """the least set of words of up to L cells holding blank, closed under visits whose result
    has at most L cells (and under suffixes); also the visits that shrink, and the ones that don't end"""
    T, m = table(mirror(spec) if side == 'R' else spec)
    lent = sorted({a[2] for a in T.values() if a and a[1] == 'L'})
    S = {(): None}; todo = [()]; shrink = 0; unk = 0
    while todo:
        u = todo.pop()
        for q in lent:
            r, v = E.run_visit(T, u, q, steps)
            if r == '?': unk += 1
            if v is None: continue
            if len(v) < len(u): shrink += 1
            if len(v) <= L:
                for i in range(len(v) + 1):
                    w = E.norm(v[i:])
                    if w not in S: S[w] = None; todo.append(w)
    return T, lent, set(S), shrink, unk

if __name__ == '__main__':
    L = int(sys.argv[2])
    for line in open(sys.argv[1]):
        spec, side = line.split()
        T, lent, S, sh, unk = exact_tails(spec, side, L)
        c = collections.Counter(len(t) for t in S)
        print(spec, side, 'shrink', sh, 'unk', unk, ' '.join(str(c[i]) for i in range(L + 1)), flush=True)
