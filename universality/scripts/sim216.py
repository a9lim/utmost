# Probes for universality/2x16.md. Tables are R17 with named edits; each probe
# runs the machine from a start configuration and compares whole tapes.
#   python3 sim216.py P     design P (single-cell outputs, 16 symbols, 29 instructions)
#   python3 sim216.py H3    design H3 (16 symbols): one cycle, rest of word left as IR
#   python3 sim216.py HY    design HY (17 symbols): one cycle exact; far cell left as DL
import random, sys

R17 = {
 1: dict(IL="C2 L 1", I="C2 L 1", IR="JL R 1", JR="I R 1", JL="JR L 1", B="BL R 1", BR="DL R 1",
         BL="B L 1", DR="B R 1", DL="DR L 1", B2="DR L 2", C="IR L 2", CR="CL R 1", CL="ER L 1",
         ER="EL R 2", EL=None, C2="IL R 1"),
 2: dict(IL="IR L 2", I="IL R 2", IR="IL R 2", JR="JL R 2", JL="I L 2", B="B2 R 1", BR="BL R 2",
         BL="BR L 2", DR="DL R 2", DL="BR L 2", B2="B R 1", C="CL R 2", CR="CL R 2", CL="CR L 2",
         ER="C2 R 2", EL="C2 L 1", C2="C L 2"),
}

def table(edits, drop=()):
    T = {(q, s): (None if a is None else tuple(a.split())) for q in R17 for s, a in R17[q].items() if s not in drop}
    for k, a in edits.items(): T[k] = None if a is None else tuple(a.split())
    return T

P = table({(2, "B"): "DR R 1", (2, "DR"): None, (2, "DL"): None}, drop=("B2",))
H3 = table({(2, "B"): "DL R 1", (1, "DL"): "DR L 2", (2, "JL"): "JR L 2", (2, "DL"): "DR L 2",
            (2, "JR"): "IL R 2", (2, "DR"): "BL R 2"}, drop=("B2",))
HY = table({(2, "B"): "DL R 1", (1, "DL"): "DR L 2", (2, "DL"): "DR L 2", (2, "DR"): "BL R 2",
            (1, "IR"): "Y R 1", (1, "Y"): "JR L 1", (2, "Y"): "JR L 2", (1, "JL"): None}, drop=("B2",))

def count(T): return len({s for _, s in T}), sum(v is not None for v in T.values())

def run(T, L, R, q=1, fuel=5_000_000, target=None):
    """L is written from the head outwards. Returns ('halt', L, R, q, state-symbol) or ('hit'|'fuel', ...)."""
    L, R = list(L), list(R)
    for _ in range(fuel):
        if target and q == target[0] and strip(L) == target[1] and strip(R) == target[2]: return "hit", L, R
        s = R[0] if R else "IL"
        a = T.get((q, s))
        if a is None: return "halt", L, R, q, s
        w, d, q = a[0], a[1], int(a[2])
        if R: R[0] = w
        else: R = [w]
        if d == "R": L.insert(0, R.pop(0))
        else: R.insert(0, L.pop(0) if L else "IL")
    return "fuel", L, R

def strip(x):
    x = list(x)
    while x and x[-1] == "IL": x.pop()
    return x

def enc(w): return [x for u in w for x in ["I"] * u + ["C"]]

def start(layout, w, z): return ["IL"] * z + ["BL"] + layout, enc(w)

def probe_P(n=300):
    """Cells c_0, c_1, ...: each `1^(c+1) b`, then the wall. Address u copies cell u alone."""
    random.seed(1); ok = 0
    for _ in range(n):
        cells = [random.randint(0, 3) for _ in range(random.randint(1, 5))]
        lay = [x for c in cells for x in ["I"] * (c + 1) + ["B"]] + ["EL", "EL"]
        w = [random.randint(0, len(cells) - 1) for _ in range(random.randint(2, 4))]
        z = random.randint(0, 2)
        L, R = start(lay, w, z)
        L2, R2 = start(lay, w[2:] + [cells[w[0]] + 1], z + w[0] + w[1] + 2)
        r = run(P, L, R, target=(1, strip(L2), strip(R2)))
        assert r[0] == "hit", (cells, w, r[0]); ok += 1
    print("P", count(P), "cycles exact:", ok)

def fam_layout(fams, far="B"):
    out = []
    for f in fams:
        for c in f: out += ["I"] * (c + 1) + ["B"]
        out += [far]
    return out + ["EL", "EL"]

def probe_H(T, name, n=300, rest_as="I"):
    """Families with a fresh far cell; address u, cell i of family k, puts out c_i+1, c_i+1.. to the
    family's end. One cycle from fresh; the far cell of family k is predicted `DL` afterwards, and the
    rest of the word (not the appended part's last c) is predicted in the form `rest_as`."""
    random.seed(2); ok = 0; bad = {}
    for _ in range(n):
        fams = [[random.randint(1, 3) for _ in range(random.randint(1, 3))] for _ in range(random.randint(1, 3))]
        addrs = []; base = 0
        for k, f in enumerate(fams):
            addrs += [(base + i, k, i) for i in range(len(f))]; base += len(f) + 1
        u, k, i = random.choice(addrs)
        w = [u] + [random.randint(0, base) for _ in range(random.randint(1, 3))]
        z = random.randint(0, 2)
        out = [fams[k][i] + 1] + fams[k][i + 1:]
        L, R = start(fam_layout(fams), w, z)
        lay2 = []
        for j, f in enumerate(fams):
            for c in f: lay2 += ["I"] * (c + 1) + ["B"]
            lay2 += ["DL" if j == k else "B"]
        lay2 += ["EL", "EL"]
        L2 = ["IL"] * (z + w[0] + w[1] + 2) + ["BL"] + lay2
        R2 = [rest_as if x == "I" else x for x in enc(w[2:] + out)]
        r = run(T, L, R, target=(1, strip(L2), strip(R2)))
        if r[0] == "hit": ok += 1
        else: bad[r[0]] = bad.get(r[0], 0) + 1
    print(name, count(T), "cycles reaching the predicted tape:", ok, "other:", bad)

if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    if which in ("P", "all"): probe_P()
    if which in ("H3", "all"): probe_H(H3, "H3", rest_as="IR")
    if which in ("HY", "all"): probe_H(HY, "HY", rest_as="I")
