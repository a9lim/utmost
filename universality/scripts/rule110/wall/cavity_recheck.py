"""Rerun the still-active cases of cavity_rand.py for longer.
Usage: python cavity_recheck.py LOGFILE T"""
import sys, ast
from lib import compose
from r110 import step
from classify import gliders
log, T = sys.argv[1], int(sys.argv[2])
WIN = 500
for line in open(log):
    if not line[0].isdigit():
        continue
    k, per, rest = line.split(' ', 2)
    items = ast.literal_eval(rest.strip())
    row = compose(items, lead=int(1.4 * T) + 100)
    n = len(row); x = int(row, 2); m = (1 << (n + 4)) - 1
    hist = []
    for t in range(T):
        x = step(x, m)
        if t >= T - 3000:
            hist.append(x & ((1 << WIN) - 1))
    per = next((p for p in range(1, 1500) if all(hist[-1 - i] == hist[-1 - i - p] for i in range(p))), None)
    if per != 7:
        g = gliders(x, 0, min(WIN + 400, n - int(0.7 * T) - 100))
        print(k, per, [(d, nm[0]) for d, nm, w in g], flush=True)
print('done')
