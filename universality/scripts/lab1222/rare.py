"""For each of the 22 halt-free tables (../lab122/out/s2_nohalt.txt), the
smallest queue length (at the start of the command) at which each entry is
read, over random runs that avoid popping the empty queue."""
import random, sys
from pq import *
NAMES = 'UVWXLMADBIEF'
tabs = [l.strip() for l in open('../lab122/out/s2_nohalt.txt') if l.strip()]
rng = random.Random(1)
for ti, spec in enumerate(tabs):
    tab = parse(spec, NAMES)
    minlen = {}
    bad = 0
    for trial in range(300):
        cmds = random_cmds(rng, rng.randint(2, 5))
        q = random_queue(rng, rng.randint(0, 14))
        def hook(key, cmd, qq):
            L = len(qq)
            if key not in minlen or L < minlen[key][0]:
                minlen[key] = (L, cmd)
        out = run(tab, cmds, rng.randint(2, 4), q, 150, hook)
        if out[0] not in ('running', 'nohalt', 'undef'):
            if not (out[0] == 'wrong' and False):
                bad += 1
    rows = ' '.join(f'{k[0]}{k[1]}:{v[0]}' for k, v in sorted(minlen.items()) if v[0] > 0)
    print(ti, spec[-20:], 'entries', len(minlen), 'bad', bad, '| min len>0:', rows)
