def dominfo(tape):
    nz = [k for k in tape if tape[k]]
    if not nz: return [], []
    lo, hi = min(nz), max(nz)
    t = [(tape.get(i, 0) ^ (i & 1)) for i in range(lo, hi + 1)]
    walls = [i for i in range(len(t) - 1) if t[i] != t[i + 1]]
    d = []; prev = -1
    for w in walls + [len(t) - 1]: d.append(w - prev); prev = w
    return d, walls
