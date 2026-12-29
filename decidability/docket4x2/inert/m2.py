"""M2 ---1LB_0RC1RD_1RB0LC_1LA0LD: F(x) = beta(00x), from docket4x2/tcounters/m2F.py, string words near first."""
import sys, threading
sys.setrecursionlimit(1000000)
threading.stack_size(512 * 1024 * 1024)
def strip(w): return w.rstrip('0')
MEMO = {}
def F(x):
    x = strip(x)
    m = MEMO.get(x)
    if m is not None: return m
    r = F1(x)
    MEMO[x] = r
    return r
def F1(x):
    if not x: return ('E', None)
    if x[0] == '1':
        if len(x) == 1: return ('A', '1001')
        if x[1] == '0': return ('A', strip('1001' + x[2:]))
        return ('A', strip('1000' + x[2:]))
    k = 0
    while 1 + k < len(x) and x[1 + k] == '1': k += 1
    if k >= 1:
        if 1 + k >= len(x): return ('E', None)
        T, v = F(x[2 + k:])
        if T == 'E': return ('E', None)
        return ('A', strip('10' + '0' * k + v))
    T, v = F(x[2:])
    if T == 'E': return ('E', None)
    if T == 'D': return ('A', strip('10' + v))
    u = v[2:]
    T2, v2 = F(u)
    if T2 == 'E': return ('E', None)
    return ('D', strip('00' + v2))
def run(f):
    t = threading.Thread(target=f); t.start(); t.join()
