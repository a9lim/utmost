"""Windows made of two periodic patterns, w = rho^a sigma^b: is the next
window structured?  Prints the next windows' strings."""
import sys
from sim import parse
from window import realize, turn
prog = parse(sys.argv[1]); rho = sys.argv[2]; sig = sys.argv[3]
N = len(prog)
for n in map(int, sys.argv[4].split(',')):
    for frac in (0.25, 0.5, 0.75):
        phi = 0
        p = sum(1 for k in range(n) if prog[(phi + k) % N] == 0)
        a = int(p * frac)
        w = [int(rho[i % len(rho)]) for i in range(a)] + [int(sig[i % len(sig)]) for i in range(p - a)]
        q = realize(prog, phi, n, w)
        print('n', n, 'split', a, 'of', p)
        for i in range(3):
            phi, q, n2, w = turn(prog, phi, q, n)
            n = n2
            print('   ', ''.join(map(str, w))[:120])
        n = int(sys.argv[4].split(',')[0])
