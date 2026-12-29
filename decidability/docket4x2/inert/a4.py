"""M4 recursion A (from docket4x2/m4/rec.py), near cell first, trailing 0s stripped.
'G' = exact repeat of a call on the stack (the glider), or length past CAP."""
import sys, threading
sys.setrecursionlimit(1000000)
threading.stack_size(512 * 1024 * 1024)
PSI = {'B': ('C', '1'), 'C': ('B', '1'), 'D': ('B', '0')}
def strip(w): return w.rstrip('0')
def psi(res):
    if isinstance(res, str): return res
    r, u = res; s, c = PSI[r]; return (s, strip(c + u))
CAP = [80]
MEMO = {}
ACTIVE = set()
def A(w):
    w = strip(w)
    m = MEMO.get(w)
    if m is not None: return m
    if w in ACTIVE: return 'G'
    if w == '': return 'E'
    if len(w) > CAP[0]: return 'G'
    ACTIVE.add(w)
    try:
        if w[0] == '0': r = psi(A(w[1:]))
        elif len(w) == 1 or w[1] == '0': r = ('D', strip('01' + w[2:]))
        else:
            res = A(w[2:])
            if isinstance(res, str): r = res
            else:
                q, u = res
                if q == 'B': r = ('D', strip('01' + u))
                elif q == 'C': r = psi(A('1' + u))
                else: r = psi(psi(A(u)))
    finally: ACTIVE.discard(w)
    MEMO[w] = r
    return r
def run(f):
    t = threading.Thread(target=f); t.start(); t.join()
