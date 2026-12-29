import sys
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from cyc import cycle23
from lp2 import split
from absw import absw
def from_str(s, bar='11'):
    # s like '0000[0]0001' region string; prepend barrier
    l, r = s.split('[0]')
    L = list(map(int, reversed(bar + l)))
    R = list(map(int, r))
    return L, R
def show(L, R, n=200):
    for i in range(n):
        G, nb = split(L)
        if G is None: print('Q/no barrier'); return
        w, h = absw(L, R)
        m = cycle23(L, R)
        print('%3d N=%2d %s[0]%s   %s' % (i, len(w), ''.join(map(str, w[:h])), ''.join(map(str, w[h+1:])), ' '.join(m[-1]) if m[0] == 'A' else m[0]))
        if m[0] != 'A': return
        G2, nb2 = split(m[1])
        if G2 is None or nb2 != nb: print('barrier change'); return
        L, R = m[1], m[2]
if __name__ == '__main__':
    show(*from_str(sys.argv[1]))
