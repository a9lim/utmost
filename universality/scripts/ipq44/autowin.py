"""Structured but aperiodic windows (Thue-Morse, period doubling, Fibonacci
word, Sierpinski rows): does the next window keep any structure?
Measure: number of distinct factors of length 10 (random ~ min(2^10, len-9))."""
import sys
from sim import parse
from window import realize, turn

def factors(w, k=10):
    s = ''.join(map(str, w))
    return len({s[i:i + k] for i in range(len(s) - k + 1)})

def tm(i): return bin(i).count('1') & 1
def pd(i):
    i += 1; v = 0
    while i % 2 == 0: i //= 2; v += 1
    return v & 1
def fib(i):
    import math
    ph = (1 + 5 ** 0.5) / 2
    return int((i + 2) / ph) - int((i + 1) / ph)
def sier(i, r=0b101101101101): return 1 if (i & r) == i else 0

prog = parse(sys.argv[1]); n = int(sys.argv[2])
N = len(prog); phi = 0
p = sum(1 for k in range(n) if prog[(phi + k) % N] == 0)
import random
rng = random.Random(1)
for name, f in [('thue-morse', tm), ('period-doubling', pd), ('fibonacci', fib),
                ('sierpinski', sier), ('random', lambda i: rng.randint(0, 1))]:
    w = [f(i) for i in range(p)]
    q = realize(prog, phi, n, w); ph = phi; m = n
    out = ['%d' % factors(w)]
    for i in range(3):
        ph2, q, m2, w2 = turn(prog, ph, q, m)
        if i > 0:
            out.append('%d' % factors(w2))
        ph, m = ph2, m2
    print('%-16s factors(10) of windows 0..2: %s   (len %d)' % (name, ' '.join(out), p))
