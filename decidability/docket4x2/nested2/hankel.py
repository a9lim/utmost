"""Hankel rank of the A member's D-visit count V(word): is V a rational series (a weighted
automaton) on the words at D visits? H[p, s] = V(p s) for prefixes p and suffixes s ending in 1."""
import sys, itertools, subprocess
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from tm import runs
from enc import enc

def words(maxlen, end1=False):
    out = ['']
    for L in range(1, maxlen + 1):
        for t in itertools.product('01', repeat=L):
            s = ''.join(t)
            if end1 and s[-1] != '1': continue
            out.append(s)
    return out

def encode(w):
    w = w.lstrip('0')
    P = runs([int(c) for c in w])
    return enc(P)

def counts(ws, cap=10**9):
    inp = '\n'.join(' '.join(map(str, encode(w))) for w in ws) + '\n'
    out = subprocess.run([__file__.rsplit('/', 1)[0] + '/encv', str(cap)], input=inp,
                         capture_output=True, text=True).stdout.split()
    res = []
    for o in out:
        if o.startswith('H'): res.append(('H', int(o[1:])))
        elif o == 'CAP': res.append(('CAP', 0))
        else: res.append(('C', int(o)))
    return res

def rank_mod(M, p=(1 << 61) - 1):
    M = [[x % p for x in row] for row in M]
    r = 0; rows = len(M); cols = len(M[0]) if M else 0
    for c in range(cols):
        piv = next((i for i in range(r, rows) if M[i][c]), None)
        if piv is None: continue
        M[r], M[piv] = M[piv], M[r]
        inv = pow(M[r][c], p - 2, p)
        M[r] = [x * inv % p for x in M[r]]
        for i in range(rows):
            if i != r and M[i][c]:
                f = M[i][c]
                M[i] = [(a - f * b) % p for a, b in zip(M[i], M[r])]
        r += 1
    return r

if __name__ == '__main__':
    lp, ls, mode = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    P = words(lp); S = [s for s in words(ls, end1=True) if s]
    allw = sorted({p + s for p in P for s in S})
    cs = dict(zip(allw, counts(allw)))
    def val(r):
        k, n = r
        if mode == 'all': return n          # steps to halt or closed
        if mode == 'ind': return 1 if k == 'H' else 0   # halts?
        if mode == 'closed': return n if k == 'C' else 0
    H = [[val(cs[p + s]) for s in S] for p in P]
    print(len(P), 'x', len(S), 'rank', rank_mod(H), 'caps', sum(1 for r in cs.values() if r[0] == 'CAP'))
