# Rogozhin UTM(2,18).
import random
SPEC = "hLAhLA4RA1RA3LA7RA9RA5LA5RA8LAbLB8LB2LBeRAfLAgRB---0RA_2LB0RB0RB4RB1LBaRA7RB6LB9RB6LB5RA9RBeRBeRBdLBhRBhLAcLB"
dig = "0123456789abcdefgh"
T = {}
for q, row in enumerate(SPEC.split("_")):
    for s in range(18):
        e = row[3*s:3*s+3]
        T[(q, s)] = None if e == "---" else (dig.index(e[0]), e[1], ord(e[2]) - 65)
IL, I, IR, JR, JL, B, BR, BL, DR, DL, B2, B3, C, CR, CL, ER, EL, C2 = range(18)

def N(prods, i):
    n = 1
    for j in range(i):
        n += len(prods[j]) + 1
    return n

def body(ns):
    out = [I] * ns[0]
    for n in ns[1:]:
        out += [B, I] + [I] * n
    return out

def pbase(prods):
    L = [B]
    for p in prods:
        L += body([N(prods, x) for x in p]) + [B, B]
    return L + [EL, EL]

def encW(prods, w):
    out = []
    for y in w:
        out += [I] * N(prods, y) + [C]
    return out

def norm(cfg):
    q, L, R = cfg
    L = list(L); R = list(R)
    while L and L[-1] == 0: L.pop()
    while R and R[-1] == 0: R.pop()
    return (q, tuple(L), tuple(R))

def step(cfg):
    q, L, R = cfg
    L = list(L); R = list(R)
    a = R[0] if R else 0
    act = T[(q, a)]
    if act is None: return None
    wr, d, q2 = act
    if R: R[0] = wr
    else: R = [wr]
    if d == "R":
        L.insert(0, R.pop(0))
    else:
        R.insert(0, L.pop(0) if L else 0)
    return (q2, L, R)

def reach(c0, c1, fuel=3_000_000, what=""):
    c = c0
    tgt = norm(c1)
    for i in range(fuel):
        c = step(c)
        assert c is not None, f"halted before reaching target ({what})"
        if norm(c) == tgt:
            return c
    raise AssertionError(f"target not reached ({what})")

def tpl(q, L, R): return (q, L[1:], [L[0]] + R)
toL = {I: IL, B: BL}
W2L = {IL: IR, BL: BR}
plp = {I: I, IR: I, C: C, CR: C, BR: BR}
s1 = {I: JR, IR: JR, BR: DR, C: ER, CR: ER}

def cycle(prods, w, z, c):
    k = len(prods) + 1
    y = w[0]
    P = pbase(prods)
    G = (0, [IL] * z + [BL] + P, encW(prods, w))
    assert norm(c) == norm(G)
    Nr = N(prods, y)
    cnt = 0; idx = 0
    while cnt < Nr:
        if P[idx] == B: cnt += 1
        idx += 1
    F = [IL] * Nr + [IL] * z + [BL] + [toL[a] for a in P[:idx]]
    Rest = P[idx:]
    Rp = encW(prods, w[1:])
    c = reach(c, (0, F + Rest, [C] + Rp), what="stage1")
    Mid = [W2L[a] for a in reversed(F)] + [IR] + Rp
    c = reach(c, tpl(1, Rest, Mid), what="K0")
    if y == k - 1:
        assert Rest == [EL, EL]
        c1 = step(c); c2 = step(c1)
        assert c2 is None, "expected halt"
        return None
    ns = [N(prods, x) for x in prods[y]]
    for n in ns[:-1]:
        assert Rest[:n + 2] == [I] * n + [B, I]
        Rest = Rest[n + 2:]
        Mid = [IR, BR] + [I] * n + [plp[a] for a in Mid] + [I] * n + [C]
        c = reach(c, tpl(1, Rest, Mid), what="blockA")
    n = ns[-1]
    assert Rest[:n + 2] == [I] * n + [B, B]
    Rest2 = Rest[n + 2:]
    Z = [JR] * n + [s1[a] for a in Mid] + [JR] * n
    c = reach(c, tpl(1, [B] + Rest2, [B3] + Z + [C2]), what="lastclose")
    w2 = w[2:] + prods[y]
    z2 = z + N(prods, w[0]) + N(prods, w[1]) + 2
    # cycle end before the prelude: q1 on the last filler, c2 then S'
    c = reach(c, tpl(0, [I] * (z2 - 1) + [B] + P, [C2] + encW(prods, w2)), what="cycle end")
    c = reach(c, (0, [IL] * z2 + [BL] + P, encW(prods, w2)), what="prelude")
    return w2, z2, c

def run(prods, w, max_cycles):
    z = 0
    c0 = (0, pbase(prods), [B] + encW(prods, w))
    c = step(c0)
    for i in range(max_cycles):
        if len(w) < 2: return "short"
        r = cycle(prods, w, z, c)
        if r is None: return "halt"
        w, z, c = r
    return "running"

print(run([[1,0,2],[0]], [1,0,0], 10))
random.seed(11)
res = {}
for trial in range(150):
    n = random.randint(1, 3)
    prods = [[random.randint(0, n) for _ in range(random.randint(1, 3))] for _ in range(n)]
    w = [random.randint(0, n) for _ in range(random.randint(2, 5))]
    r = run(prods, w, 6)
    res[r] = res.get(r, 0) + 1
print(res)
