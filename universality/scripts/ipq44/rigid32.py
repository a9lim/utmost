"""Sampled length-32 programs: periodic patterns that persist (probe of
rigid_survey.probe over J periods).  kind grow / drain as in rigid_survey."""
import sys, random
from itertools import product, combinations
from rigid_survey import probe
N = 32; P = int(sys.argv[1]); kind = sys.argv[2]; nprog = int(sys.argv[3])
D = N - P
rng = random.Random(P * 7 + (kind == 'grow'))
hits = 0; tested = 0
progs = []
for _ in range(nprog):
    cmds = [0] * P + [1] * D; rng.shuffle(cmds); progs.append(cmds)
# the all-ones ray program as a control
progs.append([0 if c == 'P' else 1 for c in ('PD' * 12) + 'P' + 'D' * 7] if P == 13 else progs[0])
for prog in progs:
    pats = []
    for k in range(P + 1):
        g = 2 * P - k - D
        if (kind == 'grow' and g > 0) or (kind == 'drain' and g < 0):
            for ones in combinations(range(P), k):
                rho = [0] * P
                for i in ones: rho[i] = 1
                pats.append(rho)
    for rho in pats:
        tested += 1
        g, good = probe(prog, rho, R=60, J=120)
        if good:
            hits += 1
            print(''.join('P' if c == 0 else 'D' for c in prog), ''.join(map(str, rho)), 'g', g, good[:4], flush=True)
print('P', P, kind, 'programs', len(progs), 'patterns', tested, 'persisting', hits)
