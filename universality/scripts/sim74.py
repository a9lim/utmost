# Rogozhin UTM(7,4): symbols 0=blank,1,2=b,3=c ; states 0..6 = q1..q7
import random
SPEC = "0LA0LA3RB2LA_1RB0LA3RB1RE_1LD1RC3RC2RC_1LG1LD3LD2LD_3LD1RE3RE2RE_0RE0RF2RF0RA_0RC---2LF---"
T = {}
for q, row in enumerate(SPEC.split("_")):
    for s in range(4):
        e = row[3*s:3*s+3]
        T[(q, s)] = None if e == "---" else (int(e[0]), e[1], ord(e[2]) - 65)

Z, I, B, C = 0, 1, 2, 3

def N(prods, i):
    n = 1
    for j in range(i):
        n += len(prods[j]) + 1
    return n

def left_tape(prods):  # nearest-first; prods = list of nonhalting productions (lists of symbol idx)
    L = [Z, B]
    for p in prods:
        for x in p:
            L += [Z] * N(prods, x) + [Z, B]
        L += [B]
    L += [Z, I]
    return L

def encS(prods, w):
    out = []
    for i, y in enumerate(w):
        if i: out.append(C)
        out += [I] * N(prods, y)
    return out

def run(prods, w, max_cycles=200, fuel=10**7):
    k = len(prods) + 1  # halting symbol = k-1
    P = left_tape(prods)
    left = list(P)            # nearest first
    right = encS(prods, w)    # includes head
    q = 0
    w = list(w)
    z = 0
    steps = 0
    cycles = 0
    while True:
        # at cycle start: check invariant
        assert q == 0
        assert left == [Z]*z + P, (left, z)
        assert right == encS(prods, w), (right, w)
        if len(w) < 2:
            return ("tag-short", cycles, steps)
        tag_halt = (w[0] == k - 1)
        # run until next (q6 reads c -> q1) or halt
        while True:
            a = right[0] if right else Z
            act = T[(q, a)]
            steps += 1
            if steps > fuel: return ("fuel", cycles, steps)
            if act is None:
                assert tag_halt, "machine halted but tag system did not"
                return ("halt", cycles, steps)
            wr, d, q2 = act
            boundary = (q == 5 and a == C)
            if right: right[0] = wr
            else: right = [wr]
            if d == "R":
                left.insert(0, right.pop(0))
            else:
                assert left, "fell off the left end"
                right.insert(0, left.pop(0))
            q = q2
            if boundary: break
        assert not tag_halt, "tag halted but machine opened a new cycle"
        y, y2 = w[0], w[1]
        z += N(prods, y) + N(prods, y2) + 2
        w = w[2:] + prods[y]
        cycles += 1
        if cycles >= max_cycles:
            return ("running", cycles, steps)

# Rogozhin's example: a1->a2a1a3, a2->a1, a3 STOP ; word a2 a1 a1
print(run([[1,0,2],[0]], [1,0,0]))
random.seed(1)
res = {}
for trial in range(3000):
    n = random.randint(1, 4)
    prods = [[random.randint(0, n) for _ in range(random.randint(1, 4))] for _ in range(n)]
    w = [random.randint(0, n) for _ in range(random.randint(2, 6))]
    r = run(prods, w, max_cycles=60)
    res[r[0]] = res.get(r[0], 0) + 1
print(res)
