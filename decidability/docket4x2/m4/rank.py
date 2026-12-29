"""M4: A and B as maps on ranks of no-000 words, compared far end first (near end least significant)."""
import sys, itertools, functools
sys.setrecursionlimit(1000000)
PSI = {'B': ('C', '1'), 'C': ('B', '1'), 'D': ('B', '0')}
def strip(w): return w.rstrip('0')
def psi(res):
    if isinstance(res, str): return res
    r, u = res; s, c = PSI[r]; return (s, strip(c + u))
STACK = set()
@functools.lru_cache(maxsize=None)
def A(w):
    if w in STACK: return 'G'
    STACK.add(w)
    try: return A1(w)
    finally: STACK.discard(w)
def A1(w):
    if w == '': return 'E'
    if w[0] == '0': return psi(A(strip(w[1:])))
    if len(w) == 1 or w[1] == '0': return ('D', strip('01' + w[2:]))
    res = A(strip(w[2:]))
    if isinstance(res, str): return res
    r, u = res
    if r == 'B': return ('D', strip('01' + u))
    if r == 'C': return psi(A(strip('1' + u)))
    return psi(psi(A(u)))
def B(w):
    if w == '' or w[0] == '0': return ('C', strip('1' + w[1:]))
    return psi(A(strip(w[1:])))
