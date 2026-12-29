"""Avalanche over many programs: for random windows of length n, flip one
read and measure the fraction of the next window that changes.  A
programmable window map would need programs well below 1/2."""
import sys, random, statistics
from sim import parse
from window import realize, turn, window

def aval(prog, n, trials, rng):
    N = len(prog); fr = []
    for _ in range(trials):
        phi = rng.randrange(N)
        p = sum(1 for k in range(n) if prog[(phi + k) % N] == 0)
        if p == 0: continue
        w = [rng.randint(0, 1) for _ in range(p)]
        w2 = list(w); w2[rng.randrange(p)] ^= 1
        outs = []
        for ww in (w, w2):
            q = realize(prog, phi, n, ww)
            ph1, q1, n1, _ = turn(prog, phi, q, n)
            outs.append(window(prog, ph1, q1, n1) if n1 else [])
        L = min(len(outs[0]), len(outs[1]))
        if L: fr.append(sum(outs[0][k] != outs[1][k] for k in range(L)) / L)
    return statistics.mean(fr) if fr else None

rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 3)
rows = []
progs = []
for K in (4, 5, 6):
    N = 2 ** K
    for _ in range(6):
        P = rng.randint(N // 3 + 1, (N - 1) // 2)
        cmds = [0] * P + [1] * (N - P); rng.shuffle(cmds)
        progs.append(('random', cmds))
# structured: blocks
for s in ['PPPPPPDDDDDDDDDD', 'PPPPPPPDDDDDDDDD', 'P' * 12 + 'D' * 20, 'P' * 13 + 'D' * 19,
          'PDPDPDPDPDPDPDDD' * 1, ('PD' * 12) + 'P' + 'D' * 7, ('PDD' * 9) + 'PDDDD', 'PPDDD' * 6 + 'PD']:
    progs.append(('struct', parse(s)))
for kind, prog in progs:
    a = aval(prog, 240, 12, rng)
    s = ''.join('P' if c == 0 else 'D' for c in prog)
    print('%-6s P %2d D %2d  avalanche %.3f  %s' % (kind, prog.count(0), prog.count(1), a, s))
