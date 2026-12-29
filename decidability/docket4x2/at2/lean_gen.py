"""Data of AT2's Lean proof (`lean/Decidability/M4N2/Counters/NestedAT2*.lean`), recomputed.

Words and patterns are nearest cell first (the reverse of tape order), as in Lean. The
abstraction is neon's `abs_F`/`abs_G` (`neon/prove_o2.py`), as `ab` in `NestedAT2Abs.lean`.

  python3 lean_gen.py o1          # the O1 chain: closure steps and calls at the smallest cut T
  python3 lean_gen.py o2          # the O2 split per class and the cost of its excursions
  python3 lean_gen.py o2 --emit lean/Decidability/M4N2/Counters/NestedAT2O2Data.lean
"""
import sys

BF0 = [(0, 0, 0, 0), (0, 0, 1, 0, 0), (0, 0, 1, 1), (1,)]
BF1 = [(1, 0, 0, 0, 0, 0), (1, 0, 0, 0, 0, 1), (1, 0, 0, 1), (1, 1)]
BF2 = [(1, 0, 0, 1, 0, 0), (1, 0, 0, 1, 1), (1, 1)]
BG0 = [(0, 0, 0), (0, 0, 1), (1, 0, 0), (1, 1)]
BG1 = [(0, 0, 0), (0, 0, 1)]
BG2 = [(0, 0, 0, 0), (0, 0, 1)]


def pre(p, w):
    return len(p) <= len(w) and w[: len(p)] == p


def prune(S):
    out = []
    for x in sorted(set(S), key=len):
        if not any(pre(p, x) for p in out):
            out.append(x)
    return frozenset(out)


def bad(x):
    i = 0
    while i < len(x) and x[i] == 1:
        i += 1
    x = x[i:]
    return x[:2] == (0, 1) or x[:4] == (0, 0, 0, 1)


def postF(S):
    return prune(x for x in S if not bad(x))


def trunc(k, S):
    return prune(x[:k] for x in S)


M = {}


def aF(p):
    k = ("F", p)
    if k in M:
        return M[k]
    if p[:1] == (0,):
        r = postF((0, 0) + s for s in aG(p[1:]))
    elif p[:2] == (1, 1):
        r = postF((1, 0, 0) + s for s in aG(p[2:]))
    elif p[:3] == (1, 0, 1):
        r = frozenset()
    elif p[:3] == (1, 0, 0):
        y = p[3:]
        r = postF((1,) + s2 for s1 in trunc(len(p) - 1, aF(y)) for s2 in aF(s1))
    else:
        r = frozenset({(): BF0, (1,): BF1, (1, 0): BF2}[p])
    M[k] = r
    return r


def aG(p):
    k = ("G", p)
    if k in M:
        return M[k]
    if p[:1] == (0,):
        r = prune((1,) + s for s in aG(p[1:]))
    elif p[:2] == (1, 1):
        r = frozenset([(0, 0, 0) + p[2:]])
    elif p[:3] == (1, 0, 1):
        r = frozenset()
    elif p[:3] == (1, 0, 0):
        r = prune((0, 0) + s for s in trunc(len(p) - 1, aF(p[3:])))
    else:
        r = frozenset({(): BG0, (1,): BG1, (1, 0): BG2}[p])
    M[k] = r
    return r


def nf(t):
    return tuple(reversed(t))


# ---------------------------------------------------------------- O1

CORE0 = nf((1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 1))
S5 = (0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1)
O1 = [  # name, tape-order suffix; g71 comes from the identity F^2(X 0^7 1) = G^3(X) 000 1 00 111
    ("s1", (0,) * 6 + (1, 0, 0, 1, 1, 1)), ("s2", (0,) * 6 + (1, 0, 0, 1)),
    ("s3", (1, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 1)), ("s4", (1, 0, 0, 0, 1, 0, 0, 1, 1, 1)),
    ("g71", (0,) * 7 + (1,)), ("z14", (0, 0, 1, 1, 1, 1)), ("p1", (1,) * 5),
    ("p2", (0, 0, 1, 1) + S5), ("p3", (1, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1)),
    ("p4", (1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1)), ("s5", S5),
    ("cb", (0,) * 6 + (1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1)), ("l1", (0, 0, 1, 1, 0, 0, 1, 1)),
    ("l2", (0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1)), ("l3", (0, 0, 0, 0, 1, 0, 0, 1, 1, 1)),
    ("l4", (0, 0, 1, 1)), ("l5", (0, 0, 1, 1, 1)), ("l6", (1,)),
]


def closeT(S, K, T, lim=80):
    """`closeT` of NestedAT2Abs: steps, distinct abstraction calls; None if it does not close."""
    M.clear()
    cur = set(S)
    for steps in range(lim + 1):
        cur = {x for x in cur if not any(pre(p, x) for p in K)}
        if not cur:
            return steps, len(M)
        nxt = set()
        for x in cur:
            nxt |= aF(x)
        cur = set(prune(y[:T] for y in nxt))
        if () in cur or (1,) in cur:
            return None
    return None


def o1():
    K = [CORE0]
    tot = 0
    for name, t in O1:
        if name == "g71":
            print(f"{name:4s} identity")
        else:
            for T in range(23, 41):
                r = closeT({nf(t)}, K, T)
                if r:
                    break
            print(f"{name:4s} T={T} steps={r[0]} calls={r[1]}")
            tot += r[1]
        K.append(nf(t))
    print("total calls", tot)


# ---------------------------------------------------------------- O2

# class -> (target is F(X) 0^k?, k); classes 0, 1: t = 1, 2; 2 + j: (t - 3) mod 6 = j
KIND = {0: (False, 4), 1: (False, 0), 2: (False, 3), 3: (True, 4),
        4: (False, 7), 5: (True, 7), 6: (False, 10), 7: (True, 0)}


def cls(a):
    return 0 if a == 1 else 1 if a == 2 else 2 + (a - 3) % 6


def step(p, c, h):
    """Successor states of `(c, h, p)`, as `layStep` of NestedAT2Exc; None if it fails."""
    isF, k = KIND[c]
    if p[:2] == (1, 1):
        xs = [(0,) + p[2:]]
    elif p[:3] == (1, 0, 1):
        return []
    elif p[:3] == (1, 0, 0):
        xs = list(aF(p[3:]))
    else:
        return None
    ys = [f for x in xs for f in aF(x)] if isF else xs
    pos = h + k + (2 if isF else 0)
    out = []
    for y in prune(ys):
        q = (0,) * k + y
        a = 0
        while a < len(q) and q[a] == 0:
            a += 1
        if a == len(q):
            if pos < len(q) + 1:
                continue
            return None
        if a == 0 or pos < a + 1:
            continue
        out.append((q[a:], cls(a), pos - a - 1))
    return out


def exc(start, lim=40):
    """`exc` of NestedAT2Exc on states (c, 0, start patterns): layers, states; None if it fails."""
    layer = {}
    for p, c in start:
        layer.setdefault((c, 0), set()).add(p)
    states = 0
    for layers in range(lim + 1):
        if not layer:
            return layers, states
        nxt = {}
        for (c, h), S in layer.items():
            for p in prune(S):
                states += 1
                r = step(p, c, h)
                if r is None:
                    return None
                for q, c2, h2 in r:
                    nxt.setdefault((c2, h2), set()).add(q)
        layer = nxt
    return None


def split(c):
    frontier, leaves, inner = [(1,)], [], []
    while frontier:
        nxt = []
        for p in frontier:
            if exc([(p, c)]) is not None:
                leaves.append(p)
            else:
                inner.append(p)
                nxt += [p + (0,), p + (1,)]
        frontier = nxt
    return leaves, inner


NAMES = ["t1", "t2", "k0", "k1", "k2", "k3", "k4", "k5"]


def o2(emit=None):
    data = {}
    for c in range(8):
        leaves, inner = split(c)
        M.clear()
        r = exc([(p, c) for p in leaves])
        print(f"class {c} ({NAMES[c]}): {len(leaves)} patterns, {len(inner)} short words, "
              f"layers/states {r}, calls {len(M)}")
        data[c] = (leaves, inner)
    if emit:
        lit = lambda p: "[" + ", ".join("true" if b else "false" for b in p) + "]"
        lst = lambda ps: "[\n    " + ",\n    ".join(lit(p) for p in ps) + "]"
        out = ['''import Decidability.M4N2.Counters.NestedAT2Exc

/-!
# AT2: how the patterns of `U` are split, per class

For each class `c` of `t` (`cls`), every `U` that ends in `1` is covered by a pattern of
`leavesC c` or is one of the words `innerC c` (`cov`, checked in `NestedAT2O2Ca`). The patterns were
found by splitting `1` at its far end until each one's excursion closes
(`decidability/docket4x2/at2/lean_gen.py o2 --emit`); the words of `innerC c` are where the split
stopped short, and on each of them the class's word is a halt. Patterns nearest cell first.
-/

namespace Decidability.M4N2.Counters.NestedAT2
''']
        for c in range(8):
            L, I = data[c]
            out.append(f"/-- Class {c} (`{NAMES[c]}`): {len(L)} patterns. -/\n"
                       f"def leaves{c} : List (List Bool) := {lst(L)}\n")
            out.append(f"/-- Class {c} (`{NAMES[c]}`): {len(I)} short words. -/\n"
                       f"def inner{c} : List (List Bool) := {lst(I)}\n")
        out.append('''def leavesC : Nat → List (List Bool)
  | 0 => leaves0 | 1 => leaves1 | 2 => leaves2 | 3 => leaves3
  | 4 => leaves4 | 5 => leaves5 | 6 => leaves6 | _ => leaves7

def innerC : Nat → List (List Bool)
  | 0 => inner0 | 1 => inner1 | 2 => inner2 | 3 => inner3
  | 4 => inner4 | 5 => inner5 | 6 => inner6 | _ => inner7

end Decidability.M4N2.Counters.NestedAT2
''')
        open(emit, "w").write("\n".join(out))


if __name__ == "__main__":
    if sys.argv[1] == "o1":
        o1()
    else:
        o2(sys.argv[3] if len(sys.argv) > 3 and sys.argv[2] == "--emit" else None)
