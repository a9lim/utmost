import sys; sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from psi import run
def wgaps(w):
    g = []; c = 0
    for x in w:
        if x == 1: g.append(c); c = 0
        else: c += 1
    return g
def mk(k, coef=1):
    return lambda w, h: len(w) + coef * sum(max(0, x - k) for x in wgaps(w))
if __name__ == '__main__':
    for k in (0, 1, 2, 3):
        print('N + sum (g-%d)+' % k); run(mk(k), N=8000, show=6)
