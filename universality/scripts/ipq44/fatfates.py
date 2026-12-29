"""Every fat length-16 program from random queues of length 300: does every
run resolve (halt or cycle), and how long do they get?"""
import random, sys
from sim import parse, fate
progs = [l.strip() for l in open(sys.argv[1]) if l.strip() and not l.strip().isdigit()]
rng = random.Random(4)
tot = {'halt': 0, 'cycle': 0, 'big': 0, 'unknown': 0}; worst = 0
for s in progs:
    prog = parse(s)
    for _ in range(int(sys.argv[2])):
        q = rng.getrandbits(300) | (1 << 299)
        lens = []
        r, t, _ = fate(prog, q, 300, maxper=5000, cap=3000, lens=lens)
        tot[r] += 1; worst = max(worst, max(lens) - 300)
print(len(progs), 'programs', tot, 'largest excursion above 300:', worst)
