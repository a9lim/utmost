def altc(c):
    """alternating words ending (far end) in 1, by first cell and length capped at c; other"""
    states = ['$']; idx = {'$': 0}; rows = []
    def get(s):
        if s not in idx: idx[s] = len(states); states.append(s)
        return idx[s]
    get('X')
    i = 0
    while i < len(states):
        s = states[i]; row = []
        for x in (0, 1):
            if s == '$': ns = '$' if x == 0 else (1, 1)
            elif s == 'X': ns = 'X'
            else:
                f, n = s
                ns = (x, min(n + 1, c)) if x != f else 'X'
            row.append(get(ns))
        rows.append(tuple(row)); i += 1
    return tuple(rows), states
