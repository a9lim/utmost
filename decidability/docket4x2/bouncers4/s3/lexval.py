import sys
from lp2 import pairs, basic
P = pairs(int(sys.argv[1]), rand=int(sys.argv[2]), lo=10, hi=60)
print(len(P))
def phi_a(V):
    b = basic(V); return (b['len'] + b['last1'], b['first'])
def phi_b(V):
    b = basic(V); return 12 * b['len'] + b['first'] + 12 * b['last1']
for name, f in [('lex(len+last1, first)', phi_a), ('12len+first+12last1', phi_b)]:
    bad = [(V, W) for V, W in P if not f(W) < f(V)]
    print(name, len(bad))
    for V, W in bad[:8]:
        print('   ', ''.join(map(str, V)), '->', ''.join(map(str, W)), f(V), f(W))
