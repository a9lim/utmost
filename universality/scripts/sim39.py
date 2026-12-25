# Kudlek-Rogozhin UTM(3,9). symbols: 0=1<(blank) 1=1 2=1> 3=b 4=b< 5=b> 6=c 7=c< 8=c>
import random, sys
SPEC = "8LA8LA7RA4RA3LA4RA2LB1LC0RA_2LB0RB0RB5LC5LB4RB7RB8LB7RB_6LC1RC---8RA5LC3RC1RA1LC5LB"
T = {}
for q, row in enumerate(SPEC.split("_")):
    for s in range(9):
        e = row[3*s:3*s+3]
        T[(q, s)] = None if e == "---" else (int(e[0]), e[1], ord(e[2]) - 65)
IL, I, IR, B, BL, BR, C, CL, CR = range(9)

def N(prods, i):
    n = 1
    for j in range(i):
        n += 2 * len(prods[j]) + 2
    return n

def revP(prods, p):
    out = []
    for x in p:
        out += [I] * N(prods, x) + [B, B]
    return out + [B, I, B]

def left_tape(prods, z):
    L = [I] * z + [B]
    for p in prods:
        L += revP(prods, p)
    return L + [B, IR]

def encS(prods, w):
    out = []
    for y in w:
        out += [C] + [I] * N(prods, y)
    return out + [CR]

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

def reach(c0, c1, fuel=2_000_000, what=""):
    """run from c0 at least one step until config equals c1"""
    c = c0
    tgt = norm(c1)
    for i in range(fuel):
        c = step(c)
        assert c is not None, f"halted before reaching target ({what})"
        if norm(c) == tgt:
            return c
    raise AssertionError(f"target not reached ({what})")

toL = {I: IL, B: BL}
toR = {I: IR, B: BR}
plp = {I: I, IR: I, C: C, CR: C, BR: BR}   # pl'
plR = {I: I, B: BR}

def cycle(prods, w, z):
    k = len(prods) + 1
    y = w[0]
    r = y
    c_start = (2, left_tape(prods, z), encS(prods, w))
    full = left_tape(prods, z)
    # M = prefix of (1 :: full) holding exactly N(r) b's, with N_r ones (A_r) in front
    Nr = N(prods, r)
    cnt = 0; idx = 0
    while cnt < Nr:
        if full[idx] == B: cnt += 1
        idx += 1
    M = [I] * Nr + [I] + full[:idx]
    Rest = full[idx:]
    Rp = encS(prods, w[1:])[1:]   # after the c following A_r:  1^{N_s} c ... c>
    c_s1 = (1, [toL[a] for a in M] + Rest, [IR] + Rp)   # q2 in tpl view: head = first of left
    # express as (q, L, R-with-head): tpl L R  ==  head = L[0]
    def tpl(q, L, R): return (q, L[1:], [L[0]] + R)
    c = reach(c_start, tpl(1, [toL[a] for a in M] + Rest, [IR] + Rp), what="stage1")
    Mid = [toR[a] for a in reversed(M)] + [IR] + Rp
    c = reach(c, tpl(1, Rest, Mid), what="K0")
    if y == k - 1:
        assert Rest == [B, IR]
        c1 = step(c); c2 = step(c1)
        assert c2 is None, "expected halt"
        return None
    p = prods[y]
    cons = []
    for x in p:
        n = N(prods, x)
        assert Rest[:n + 2] == [I] * n + [B, B]
        Rest = Rest[n + 2:]
        Mid = [BR, BR] + [I] * n + [plp[a] for a in Mid] + [I] * n + [CR]
        c = reach(c, tpl(1, Rest, Mid), what="block")
    assert Rest[:3] == [B, I, B]
    # end: q3 sweeps right to the first plain c
    w2 = w[2:] + p
    z2 = z + N(prods, w[0]) + N(prods, w[1]) + 2
    c = reach(c, (2, left_tape(prods, z2), encS(prods, w2)), what="restore")
    return w2, z2

def run(prods, w, max_cycles):
    z = 0
    for i in range(max_cycles):
        if len(w) < 2: return "short"
        r = cycle(prods, w, z)
        if r is None: return "halt"
        w, z = r
    return "running"

print(run([[1,0,2],[0]], [1,0,0], 10))
random.seed(7)
res = {}
for trial in range(150):
    n = random.randint(1, 3)
    prods = [[random.randint(0, n) for _ in range(random.randint(1, 3))] for _ in range(n)]
    w = [random.randint(0, n) for _ in range(random.randint(2, 5))]
    r = run(prods, w, 6)
    res[r] = res.get(r, 0) + 1
print(res)
