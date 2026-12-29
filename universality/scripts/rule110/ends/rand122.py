"""Random long rows for d122 (and any design module given as argv[1])."""
import sys, random, importlib
from collections import Counter
from r110sim import check
mod = importlib.import_module(sys.argv[1])
random.seed(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
c = Counter()
for t in range(int(sys.argv[3]) if len(sys.argv) > 3 else 300):
    n = random.randint(3, 80)
    x = [random.random() < 0.5 for _ in range(n - 1)] + [True]
    r = check(mod.SPEC, mod.NSYM if hasattr(mod, 'NSYM') else 2, mod.enc, mod.dec, mod.TURNS, x, 200)
    c[r[0]] += 1
    if r[0] == 'bad': print(r)
print(dict(c))
