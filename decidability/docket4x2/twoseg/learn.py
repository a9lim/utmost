"""RPNI-style learner of a reverse DFA (class 0 = blank word alone) from a suffix-closed sample of
words labelled by lab(w); merges keep labels equal. Unseen transitions go to a catch-all class."""
import sys, itertools, collections
from sim import *
def norm(w):
    w = list(w)
    while w and w[-1] == 0: w.pop()
    return tuple(w)
def learn(words, lab, n=2):
    S = sorted({norm(w) for w in words}, key=lambda u: (len(u), u))
    idx = {u: i for i, u in enumerate(S)}
    tr = {i: {} for i in range(len(S))}
    for u in S:
        for x in range(n):
            v = norm((x,) + u)
            if v != u and v in idx: tr[idx[u]][x] = idx[v]
    L = {idx[u]: lab(u) for u in S}
    # union-find with folding
    par = list(range(len(S)))
    def find(i):
        while par[i] != i:
            par[i] = par[par[i]]; i = par[i]
        return i
    red = [0]; redset = {0}
    def try_merge(a, b):
        """merge b into a (both roots) with folding; return the list of changes or None"""
        saved = list(par)
        stack = [(a, b)]
        # transitions of a root = union of members' transitions
        members = collections.defaultdict(list)
        for i in range(len(S)): members[find(i)].append(i)
        trans = {r: {} for r in members}
        for r, ms in members.items():
            for i in ms:
                for x, j in tr[i].items():
                    trans[r].setdefault(x, []).append(j)
        while stack:
            a, b = stack.pop()
            a, b = find(a), find(b)
            if a == b: continue
            if L[a] != L[b] or (a == 0) != (b == 0) and (0 in (a, b)):
                par[:] = saved; return False
            par[b] = a
            for x, js in trans.get(b, {}).items():
                if x in trans[a]:
                    stack.append((trans[a][x][0], js[0]))
                trans[a].setdefault(x, []).extend(js)
        return True
    # blue states: successors of red not red
    changed = True
    while True:
        blue = sorted({find(j) for r in red for i in range(len(S)) if find(i) == r for j in tr[i].values()} - set(find(r) for r in red))
        if not blue: break
        b = blue[0]
        for r in red:
            if r == 0: continue   # the blank word stays alone
            if try_merge(find(r), b): break
        else:
            red.append(b)
    roots = sorted({find(i) for i in range(len(S))}, key=lambda r: (len(S[r]), S[r]))
    assert roots[0] == 0
    cid = {r: k for k, r in enumerate(roots)}
    catch = len(roots)
    rows = [[catch] * n for _ in range(len(roots) + 1)]
    for i in range(len(S)):
        for x, j in tr[i].items():
            rows[cid[find(i)]][x] = cid[find(j)]
    rows[0][0] = 0
    for x in range(1, n):
        if rows[0][x] == 0: rows[0][x] = catch
    return tuple(tuple(r) for r in rows), [S[r] for r in roots]
if __name__ == '__main__':
    spec, side, N, J = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
    qs = sys.argv[5] if len(sys.argv) > 5 else None
    M = mach(spec, side)
    pre = [v for k in range(J+1) for v in itertools.product((0,1), repeat=k)]
    qq = M[2] if qs is None else [S.index(c) for c in qs]
    def lab(w):
        out = []
        for v in pre:
            for q in qq:
                r, o, mx = visit(M, q, v + w, steps=20000)
                g = min(3, max(-1, len(o) - ext_(v + w))) if isinstance(r, int) else None
                out.append((r, g))
        return tuple(out)
    def ext_(w):
        k = len(w)
        while k and w[k-1] == 0: k -= 1
        return k
    words = [u for n in range(0, N+1) for u in wordsR(n, ((0,1),(1,1)), {0,1})]
    rows, reps = learn(words, lab)
    print(len(rows))
    print(rows)
