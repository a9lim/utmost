"""zero-skipping window DFA: class of a word = (z, w): z leading zeros (capped at j), then the window
w of the next j cells starting with the first 1 (shorter if the word ends)"""
def zsw(j):
    states = ['$']; idx = {'$': 0}; rows = []
    def get(s):
        if s not in idx: idx[s] = len(states); states.append(s)
        return idx[s]
    i = 0
    while i < len(states):
        s = states[i]; row = []
        for x in (0, 1):
            if s == '$': ns = '$' if x == 0 else (0, (1,))
            else:
                z, w = s
                if x == 0: ns = (min(z + 1, j), w)
                else: ns = (0, ((1,) + (0,) * z + w)[:j])
            row.append(get(ns))
        rows.append(tuple(row)); i += 1
    return tuple(rows), states
if __name__ == '__main__':
    import sys
    r, s = zsw(int(sys.argv[1])); print(len(r)); print(r)
