"""run DFAs: the class of a word read from the far end is its list of runs (symbol, length class),
kept whole up to rf + rn runs, else the first rf (far end) and the last rn (near end) around '...'.
Length class: exact below c, then c + (n - c) % m (m = 1: capped)."""
def runs_dfa2(rf, rn, c, m=2):
    def inc(l):
        return l + 1 if l < c else c + ((l - c + 1) % m)
    # state: ('w', runs) whole, or ('s', far, near)
    start = ('e',)
    states = [start]; idx = {start: 0}; rows = []
    def get(s):
        if s not in idx: idx[s] = len(states); states.append(s)
        return idx[s]
    i = 0
    while i < len(states):
        s = states[i]; row = []
        for x in (0, 1):
            if s[0] == 'e':
                ns = s if x == 0 else ('w', ((1, 1),))
            else:
                if s[0] == 'w': far, near, split = (), s[1], False
                else: far, near, split = s[1], s[2], True
                near = list(near)
                if near[-1][0] == x: near[-1] = (x, inc(near[-1][1]))
                else: near.append((x, 1))
                if not split and len(near) > rf + rn:
                    far, near, split = tuple(near[:rf]), near[rf:], True
                if split and len(near) > rn: near = near[-rn:]
                ns = ('s', far, tuple(near)) if split else ('w', tuple(near))
            row.append(get(ns))
        rows.append(tuple(row)); i += 1
    return tuple(rows), states
if __name__ == '__main__':
    import sys
    r, s = runs_dfa2(*map(int, sys.argv[1:]))
    print(len(r))
