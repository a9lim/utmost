import sys, random
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from cyc import cycle23, strip
def fmt(L, R):
    return ''.join(map(str, reversed(strip(L)))) + '[0]' + ''.join(map(str, strip(R)))
def walk(L, R, n=60):
    for i in range(n):
        m = cycle23(L, R)
        print('%3d %-6s %50s  %s' % (i, m[0], fmt(L, R), ' '.join(m[-1]) if m[0]=='A' else m[1]))
        if m[0] != 'A': return
        L, R = m[1], m[2]
if __name__ == '__main__':
    random.seed(int(sys.argv[1]))
    n = int(sys.argv[2])
    L = [random.randint(0, 1) for _ in range(n)]
    R = [0] + [random.randint(0, 1) for _ in range(n)]
    walk(L, R, int(sys.argv[3]) if len(sys.argv) > 3 else 60)
