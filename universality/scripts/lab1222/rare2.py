"""Entries of the 22 halt-free tables read only on short queues: for each
entry, the largest queue length (at the start of the command) at which it is
read, over random runs."""
import random
from pq import *
NAMES = 'UVWXLMADBIEF'
tabs = [l.strip() for l in open('../lab122/out/s2_nohalt.txt') if l.strip()]
rng = random.Random(2)
for ti, spec in enumerate(tabs[:22]):
    tab = parse(spec, NAMES)
    maxlen = {}
    for trial in range(60):
        cmds = random_cmds(rng, rng.randint(2, 4))
        q = random_queue(rng, rng.randint(3, 10))
        def hook(key, cmd, qq):
            maxlen[key] = max(maxlen.get(key, -1), len(qq))
        run(tab, cmds, 2, q, 40, hook)
    small = {k: v for k, v in maxlen.items() if v < 6}
    print(ti, len(maxlen), 'entries; read only on queues shorter than 6:', small)
