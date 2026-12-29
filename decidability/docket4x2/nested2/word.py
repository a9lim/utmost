"""The A member's rule on binary words (tape order, the word at a D visit), as in Nested.lean's
`Next`: w = v 11 y -> v 000 g(y) 1, y in {0, 001}*, g(0) = 1, g(001) = 100. The left end is fixed:
cells before the word are blank, so a token 001 may run into it."""

def nxt(w):
    """returns ('N', w', c) with c the position of the first 1 of the 11, or ('H',) / ('C',)"""
    i = len(w) - 1
    toks = []
    while i >= 0:
        if w[i] == '0':
            toks.append('0'); i -= 1
        elif i >= 1 and w[i - 1] == '1':
            c = i - 1
            y = w[i + 1:]
            return ('N', w[:c] + '000' + g(y) + '1', c)
        elif i >= 2 and w[i - 1] == '0' and w[i - 2] == '1':
            return ('H',)
        else:
            toks.append('001'); i -= 3
    return ('C',)

def g(y):
    out = []; j = 0
    while j < len(y):
        if y[j] == '1':  # cannot start a token
            raise ValueError(y)
        if y.startswith('001', j): out.append('100'); j += 3
        else: out.append('1'); j += 1
    return ''.join(out)

def run(w, cap=10**6):
    n = 0
    while n < cap:
        r = nxt(w)
        if r[0] != 'N': return r[0], n, w
        w = r[1]; n += 1
    return 'CAP', n, w

if __name__ == '__main__':
    import sys, random
    sys.path.insert(0, __file__.rsplit('/', 1)[0])
    from enc import enc, estep
    from tm import runs
    rnd = random.Random(3); bad = 0
    for t in range(3000):
        w = '1' + ''.join(rnd.choice('01') for _ in range(rnd.randint(0, 14))) + '1'
        r = nxt(w)
        e = enc(runs([int(c) for c in w]))
        s = estep(e)
        if r[0] == 'N':
            w2 = r[1].lstrip('0')
            ok = not isinstance(s, str) and enc(runs([int(c) for c in w2])) == s
        else:
            ok = s == r[0]
        if not ok:
            bad += 1
            if bad < 5: print(w, r, s)
    print('bad', bad)
