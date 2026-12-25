# R17: Rogozhin's (2,18) with B3 deleted and q1/B2 -> DR L q2.
# One-cycle check from every stale set: a cycle on symbol y is exact when all
# terminators of productions i < y are fresh, and it toggles the terminator of y.
import random, itertools
SPEC18 = "hLAhLA4RA1RA3LA7RA9RA5LA5RA8LAbLB8LB2LBeRAfLAgRB---0RA_2LB0RB0RB4RB1LBaRA7RB6LB9RB6LB5RA9RBeRBeRBdLBhRBhLAcLB"
dig = "0123456789abcdefgh"
old = "IL I IR JR JL B BR BL DR DL B2 B3 C CR CL ER EL C2".split()
new = [s for s in old if s != "B3"]
IL, I, IR, JR, JL, B, BR, BL, DR, DL, B2, C, CR, CL, ER, EL, C2 = range(17)
T = {}
for q, row in enumerate(SPEC18.split("_")):
    for s in range(18):
        if old[s] == "B3": continue
        e = row[3*s:3*s+3]
        T[(q, new.index(old[s]))] = None if e == "---" else (new.index(old[dig.index(e[0])]) if old[dig.index(e[0])] != "B3" else None, e[1], ord(e[2]) - 65)
T[(0, B2)] = (DR, "L", 1)
assert all(v is None or v[0] is not None for v in T.values())
def spec():
    d = "0123456789abcdefg"
    return "_".join("".join("---" if T[(q, s)] is None else d[T[(q, s)][0]] + T[(q, s)][1] + "AB"[T[(q, s)][2]] for s in range(17)) for q in range(2))

def N(prods, i): return 1 + sum(len(p) + 1 for p in prods[:i])
def body(ns):
    out = [I] * ns[0]
    for n in ns[1:]: out += [B, I] + [I] * n
    return out
def pbase(prods, st):
    L = [B]
    for i, p in enumerate(prods):
        L += body([N(prods, x) for x in p]) + [B, B2 if i in st else B]
    return L + [EL, EL]
def encW(prods, w):
    out = []
    for y in w: out += [I] * N(prods, y) + [C]
    return out
def norm(c):
    q, L, R = c; L = list(L); R = list(R)
    while L and L[-1] == 0: L.pop()
    while R and R[-1] == 0: R.pop()
    return (q, tuple(L), tuple(R))
def step(c):
    q, L, R = c; L = list(L); R = list(R)
    act = T[(q, R[0] if R else 0)]
    if act is None: return None
    wr, d, q2 = act
    if R: R[0] = wr
    else: R = [wr]
    if d == "R": L.insert(0, R.pop(0))
    else: R.insert(0, L.pop(0) if L else 0)
    return (q2, L, R)
def reach(c, tgt, fuel=2_000_000, what=""):
    tgt = norm(tgt)
    for _ in range(fuel):
        c = step(c)
        if c is None: return ("halt", what)
        if norm(c) == tgt: return c
    return ("lost", what)

def start(prods, w, z, st): return (0, [IL] * z + [BL] + pbase(prods, st), encW(prods, w))
def cycle(prods, w, z, st):
    """Run one cycle from the start configuration; return 'ok', 'halt' or a failure."""
    k = len(prods) + 1; y = w[0]
    c = start(prods, w, z, st)
    if y == k - 1:
        for _ in range(2_000_000):
            c = step(c)
            if c is None: return "halt"
        return ("nohalt",)
    w2 = w[2:] + prods[y]
    z2 = z + N(prods, w[0]) + N(prods, w[1]) + 2
    r = reach(c, start(prods, w2, z2, st ^ {y}), what="cycle")
    return "ok" if not isinstance(r[0], str) else r

if __name__ == "__main__":
    print(spec())
    random.seed(7); res = {}
    for trial in range(400):
        n = random.randint(1, 4)
        prods = [[random.randint(0, n) for _ in range(random.randint(1, 3))] for _ in range(n)]
        w = [random.randint(0, n) for _ in range(random.randint(2, 5))]
        z = random.randint(0, 3)
        st = frozenset(i for i in range(n) if random.random() < 0.5)
        y = w[0]
        if y == n: legal = all(i not in st for i in range(n - 1))      # halting: only the top terminator may be stale
        else: legal = all(i not in st for i in range(y))
        r = cycle(prods, w, z, st)
        key = ("legal" if legal else "illegal", "halting symbol" if y == n else "ordinary", r if isinstance(r, str) else r[0])
        res[key] = res.get(key, 0) + 1
    print(res)
