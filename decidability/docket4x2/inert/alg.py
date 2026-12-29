"""M4's recursion in block form.  A result is ('B', k, R) / ('C', k, R) (output 1^k 0 0 1 R, k even
for B, odd for C), ('D', R) (output 0 1 R), or 'E' / 'G'.  Tails R are words, near first.
  A(e) = E, A(0w) = psi A(w), A(1w) = H(w)
  H(e) = (D, e), H(0w) = (D, w), H(1w) = Theta(A(w))
  psi(B,k,R) = (C,k+1,R), psi(C,k,R) = (B,k+1,R), psi(D,R) = (B,0,R)
  Theta(B,k,R) = (D, 1^k 001 R), Theta(D,R) = psi^3 H(R), Theta(C,k,R) = psi Theta^((k+1)/2) psi^2 H(R)
"""
import sys, itertools
import a4
def strip(w): return w.rstrip('0')
def psi(r, n=1):
    for _ in range(n):
        if isinstance(r, str): return r
        if r[0] == 'B': r = ('C', r[1] + 1, r[2])
        elif r[0] == 'C': r = ('B', r[1] + 1, r[2])
        else: r = ('B', 0, r[1])
    return r
MEMO = {}; ACT = set()
def A(w):
    w = strip(w)
    if w == '': return 'E'
    if w[0] == '0': return psi(A(w[1:]))
    return H(w[1:])
def H(w):
    w = strip(w)
    if w in MEMO: return MEMO[w]
    if w in ACT: return 'G'
    if len(w) > 200: return 'G'
    ACT.add(w)
    try:
        if w == '' : r = ('D', '')
        elif w[0] == '0': r = ('D', strip(w[1:]))
        else: r = Theta(A(w[1:]))
    finally: ACT.discard(w)
    MEMO[w] = r
    return r
TACT = set()
def Theta(r, n=1):
    for _ in range(n):
        if isinstance(r, str): return r
        if r[0] == 'B': r = ('D', strip('1' * r[1] + '001' + r[2]))
        elif r[0] == 'D': r = psi(H(r[1]), 3)
        else:
            if r in TACT: return 'G'
            TACT.add(r)
            try: r2 = psi(Theta(psi(H(r[2]), 2), (r[1] + 1) // 2))
            finally: TACT.discard(r)
            r = r2
    return r
def word(r):
    if isinstance(r, str): return r
    if r[0] == 'D': return ('D', strip('01' + r[1]))
    return (r[0], strip('1' * r[1] + '001' + r[2]))
if __name__ == '__main__':
    N = int(sys.argv[1]); bad = 0
    def main():
        global bad
        for n in range(0, N + 1):
            for p in itertools.product('01', repeat=n):
                w = ''.join(p)
                x = a4.A(w); y = word(A(w))
                if x != y:
                    bad += 1
                    if bad < 10: print(w, x, y)
        print('bad', bad)
    a4.run(main)
