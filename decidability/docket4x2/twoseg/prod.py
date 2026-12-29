"""product of a tail DFA D (classes R) with a candidate reverse DFA C: classes (l, c), (0, 0) first"""
def product(D, R, C):
    start = (0, 0); states = [start]; idx = {start: 0}; rows = []
    i = 0
    while i < len(states):
        l, c = states[i]; row = []
        for x in range(len(D[0])):
            ns = (D[l][x], C[c][x])
            if ns not in idx: idx[ns] = len(states); states.append(ns)
            row.append(idx[ns])
        rows.append(tuple(row)); i += 1
    Rp = [k for k, (l, c) in enumerate(states) if l in R]
    return tuple(rows), Rp, states
