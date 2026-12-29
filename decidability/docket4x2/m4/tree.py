"""Print M4's call tree of A on a word: one line per call, offset, argument (near first), result.
usage: tree.py WORD [maxdepth]"""
import sys
sys.setrecursionlimit(100000)
PSI = {'B': ('C', '1'), 'C': ('B', '1'), 'D': ('B', '0')}
def strip(w): return w.rstrip('0')
def psi(res):
    if isinstance(res, str): return res
    r, u = res; s, c = PSI[r]; return (s, strip(c + u))
OUT = []
def A(w, off, d, kind):
    w = strip(w)
    if d > 200: return 'G'
    i = len(OUT); OUT.append(None)
    res = A1(w, off, d)
    OUT[i] = (d, off, kind, w, res)
    return res
def A1(w, off, d):
    if w == '': return 'E'
    if w[0] == '0': return psi(A(w[1:], off + 1, d + 1, 'a'))
    if len(w) == 1 or w[1] == '0': return ('D', strip('01' + w[2:]))
    res = A(w[2:], off + 2, d + 1, 'b')
    if isinstance(res, str): return res
    r, u = res
    if r == 'B': return ('D', strip('01' + u))
    if r == 'C': return psi(A('1' + u, off + 1, d + 1, 'c'))
    return psi(psi(A(u, off + 2, d + 1, 'd')))
if __name__ == '__main__':
    w = sys.argv[1]
    A(w, 0, 0, '-')
    for d, off, kind, w, res in OUT:
        far = off + len(w)
        print('%s%s @%d %s%s -> %s' % ('  ' * d, kind, off, ' ' * 0, w, res if isinstance(res, str) else res[0] + ' ' + res[1]) + ('   FAR+1' if w == '1' else ''))
