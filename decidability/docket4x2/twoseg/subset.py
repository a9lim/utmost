"""X(T, D): the reverse DFA whose class of a word is the set of ways it splits as m . d (m read by T
from its far end, starting at class 0 = empty region; d of tail class l). Every T_t . D_l is a union of
X classes, so Extent with X is at least as precise as the two-segment table with T."""
def subset_dfa(T, D, n=2):
    def step(S, x):
        out = set()
        for e in S:
            if e[0] == 'D':
                l2 = D[e[1]][x]; out.add(('D', l2)); out.add(('T', 0, l2))   # a cut below x
            else:
                out.add(('T', T[e[1]][x], e[2]))
        return frozenset(out)
    start = frozenset({('D', 0), ('T', 0, 0)})
    states = [start]; idx = {start: 0}; rows = []
    i = 0
    while i < len(states):
        S = states[i]; row = []
        for x in range(n):
            if i == 0 and x == 0: row.append(0); continue
            S2 = step(S, x)
            if S2 not in idx: idx[S2] = len(states); states.append(S2)
            row.append(idx[S2])
        rows.append(tuple(row)); i += 1
    return tuple(rows), states
def minimize(rows, sig):
    """Moore: classes with equal sig and equal successor classes"""
    part = {}
    lab = [sig(i) for i in range(len(rows))]
    cur = {i: lab[i] for i in range(len(rows))}
    while True:
        new = {i: (cur[i],) + tuple(cur[rows[i][x]] for x in range(len(rows[i]))) for i in range(len(rows))}
        ids = {}; nn = {}
        for i in range(len(rows)):
            nn[i] = ids.setdefault(new[i], len(ids))
        if len(ids) == len(set(cur.values())): break
        cur = nn
    # class 0 first
    order = sorted(set(cur.values()), key=lambda c: (c != cur[0], c))
    ren = {c: k for k, c in enumerate(order)}
    nr = [None] * len(order)
    for i in range(len(rows)):
        nr[ren[cur[i]]] = tuple(ren[cur[rows[i][x]]] for x in range(len(rows[i])))
    return tuple(nr), ren, cur
if __name__ == '__main__':
    import sys
    from seg import Twin
    T, names = Twin(int(sys.argv[1]))
    D = eval(sys.argv[2]) if len(sys.argv) > 2 else ((0, 1), (1, 1))
    rows, states = subset_dfa(T, D)
    print(len(rows))
    mr, ren, cur = minimize(rows, lambda i: states[i] == states[0])
    print(len(mr))
