import sys, random
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from cyc import cycle23, strip
from qstat import inQ
def gaps(l):
    """gap sequence of a half tape nearest first: zeros before each 1; last = 'inf' if trailing"""
    g = []; c = 0
    for x in strip(l):
        if x == 1: g.append(c); c = 0
        else: c += 1
    return g  # trailing zeros to infinity implied
def show(L, R):
    return 'L' + str(gaps(L)) + ' R' + str(gaps(R))
def walk(L, R, n=80):
    for i in range(n):
        q = inQ(L)
        m = cycle23(L, R)
        print('%3d %s %s   %s' % (i, 'Q' if q else ' ', show(L, R), ' '.join(m[-1]) if m[0] == 'A' else m[0]))
        if m[0] != 'A': return
        L, R = m[1], m[2]
if __name__ == '__main__':
    random.seed(int(sys.argv[1])); n = int(sys.argv[2])
    L = [random.randint(0, 1) for _ in range(n)]
    R = [0] + [random.randint(0, 1) for _ in range(n)]
    walk(L, R, int(sys.argv[3]))
