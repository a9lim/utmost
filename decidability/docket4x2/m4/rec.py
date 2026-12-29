"""M4 0LA1LB_1RC0LA_1RB0RD_0RB--- left visits as the recursion on A (4x2-scounters.md 6).
Words near cell first, trailing 0s stripped. A(w) -> (state, word) | 'E' (escape) | 'G' (glider/deep)."""
import sys, functools
sys.setrecursionlimit(1000000)
PSI = {'B': ('C', '1'), 'C': ('B', '1'), 'D': ('B', '0')}
def strip(w): return w.rstrip('0')
def psi(res):
    if isinstance(res, str): return res
    r, u = res; s, c = PSI[r]; return (s, strip(c + u))
CAP = [3000]
def A(w, d=0):
    w = strip(w)
    if d > CAP[0]: return 'G'
    if w == '': return 'E'
    if w[0] == '0': return psi(A(w[1:], d + 1))
    if len(w) == 1 or w[1] == '0': return ('D', strip('01' + w[2:]))
    res = A(w[2:], d + 1)
    if isinstance(res, str): return res
    r, u = res
    if r == 'B': return ('D', strip('01' + u))
    if r == 'C': return psi(A('1' + u, d + 1))
    return psi(psi(A(u, d + 1)))
