# R17 on nested families. A program is a list of families; a family is a list of
# cells c >= 0, laid out as 1^(c+1) b per cell and one more b (the terminator's
# far cell). A word symbol is a number u >= 0, written 1^u c. Address u crosses
# u b's; the address between a terminator's two cells is not usable, and
# every cell after the first of an output must be at least 1. Checks one cycle from every stale set against the abstract step below.
import random, sys
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from sim217 import step, norm, IL, I, B, BL, B2, C, EL

def layout(fams, st):
    P = []
    for k, f in enumerate(fams):
        for c in f: P += [I] * (c + 1) + [B]
        P += [B2 if k in st else B]
    return P + [EL, EL]
def enc(w): return [x for u in w for x in [I] * u + [C]]
def start(fams, w, z, st): return (0, [IL] * z + [BL] + layout(fams, st), enc(w))

def abstract(fams, u, st):
    """(output, family toggled) or 'halt' or None when the cycle is not legal."""
    base = 0
    for k, f in enumerate(fams):
        r = len(f)
        if u < base + r:                      # cell i of family k
            if any(j in st for j in range(k)): return None
            i = u - base
            if 0 in f[i + 1:]: return None    # a tail cell must copy at least one unit
            return [f[i] + 1] + f[i + 1:], k
        if u == base + r:                     # between the terminator's two cells
            if k == len(fams) - 1:
                return "halt" if not any(j in st for j in range(k)) else None
            return None                       # the first symbol put out would have no unit
        base += r + 1
    return "halt" if not any(j in st for j in range(len(fams) - 1)) else None

def run_cycle(fams, w, z, st):
    a = abstract(fams, w[0], st)
    c = start(fams, w, z, st)
    if a is None: return "illegal"
    if a == "halt":
        for _ in range(3_000_000):
            c = step(c)
            if c is None: return "halt ok"
        return "HALT MISSED"
    out, k = a
    tgt = norm(start(fams, w[2:] + out, z + w[0] + w[1] + 2, st ^ {k}))
    for _ in range(3_000_000):
        c = step(c)
        if c is None: return "EARLY HALT"
        if norm(c) == tgt: return "cycle ok"
    return "LOST"

if __name__ == "__main__":
    random.seed(3); res = {}
    for trial in range(1500):
        fams = [[random.randint(0, 3) for _ in range(random.randint(1, 3))] for _ in range(random.randint(1, 3))]
        top = sum(len(f) + 1 for f in fams)
        w = [random.randint(0, top) for _ in range(random.randint(2, 4))]
        st = frozenset(k for k in range(len(fams)) if random.random() < 0.35)
        r = run_cycle(fams, w, random.randint(0, 2), st)
        res[r] = res.get(r, 0) + 1
    print(res)
