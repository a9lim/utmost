"""M1 ---1LB_1RC0LB_0RB0LD_1LA0LD left visits as arithmetic (docket4x2/nested/m1.py), memoised.
Numbers: a left tail with the near cell least significant.  None = halt."""
import sys, threading
sys.setrecursionlimit(1000000)
threading.stack_size(512 * 1024 * 1024)
def phi(u): return 2 * u + 1 - (u & 1)
MB = {}; MD = {}; ACT = set()
class Inf(Exception): pass
def B(n):
    if n in MB: return MB[n]
    r = n + 1 if n % 2 == 0 else phi(B(n // 2))
    MB[n] = r; return r
def K(u):
    if u is None: return None
    if u & 1:
        d = D(u); return None if d is None else phi(d)
    return phi(B(u))
def A(n):
    if n % 2 == 0: return None
    return K(B(n // 2))
LIM = [1 << 400]
def D(n):
    if n in MD: return MD[n]
    if n in ACT or n > LIM[0]: raise Inf()
    ACT.add(n)
    try:
        if n % 2 == 1:
            d = D(n // 2); r = None if d is None else phi(d)
        else: r = K(A(n // 2))
    finally: ACT.discard(n)
    MD[n] = r; return r
def num(w):   # word near first -> number (near cell LSB)
    return int(w[::-1], 2) if w else 0
def run(f):
    t = threading.Thread(target=f); t.start(); t.join()
