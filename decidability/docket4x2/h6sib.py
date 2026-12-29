"""H6's sibling ---1LB_1LB0LC_1LA0RD_1RC1RD at its visits to the right end (4x2-h6.md, section 6).

A D-visit is D on the blank right of the support with `1 0 L` to its left (nearest first).
`state` is L as runs: a list of (run, sep) nearest first, the last sep None (blank beyond).

  python3 h6sib.py check        # run-level step against the cell simulator
  python3 h6sib.py tau          # tau on small spent prefixes (a long run X behind them)
  python3 h6sib.py calls [seed] # caller/child prefix pairs; acyclicity on stripped forms
"""
import random, sys, functools

# ---- cells -------------------------------------------------------------------------------
T = {(0, 0): None, (0, 1): (1, -1, 1), (1, 0): (1, -1, 1), (1, 1): (0, -1, 2),
     (2, 0): (1, -1, 0), (2, 1): (0, 1, 3), (3, 0): (1, 1, 2), (3, 1): (1, 1, 3)}

def visit(left, cap=10**6):
    """D-visit with `left` (nearest first) -> ('dv', newleft) | ('halt',) | ('inf',)."""
    tape = {-1 - i: 1 for i, x in enumerate(left) if x}
    head, q = 0, 3
    for t in range(cap):
        x = tape.get(head, 0)
        if t and q == 3 and x == 0 and (not tape or head > max(tape)):
            lo = min(tape) if tape else head
            return ('dv', [tape.get(p, 0) for p in range(head - 1, lo - 1, -1)])
        if q == 1 and x == 0 and (not tape or head < min(tape)):
            return ('inf',)          # B on the blank left of the support: the closed set
        tr = T[q, x]
        if tr is None:
            return ('halt',)
        w, d, q = tr
        if w: tape[head] = 1
        else: tape.pop(head, None)
        head += d
    return ('cap',)

def to_cells(st):
    L = []
    for r, s in st:
        L += [1] * r + ([0] * s if s is not None else [])
    return L

def from_cells(L):
    n = len(L)
    while n and L[n - 1] == 0: n -= 1
    st, i = [], 0
    while i < n:
        r = 0
        while i < n and L[i] == 1: r += 1; i += 1
        s = 0
        while i < n and L[i] == 0: s += 1; i += 1
        st.append((r, s if i < n else None))
    return st

# ---- runs --------------------------------------------------------------------------------
def parse(st):
    """The left pass: spent units (m = 0 for T2 = run 2; m = s for P(s) = runs 1, s blanks, 1),
    then the turn ('T3', i) on a run >= 3 or ('TP', i) on runs 1, s blanks, r >= 2 (i = turned
    run). Returns (ms, kind, i, mt) or ('halt',) / ('inf',)."""
    ms, i, n = [], 0, len(st)
    while True:
        if i >= n: return ('halt',)
        r, s = st[i]
        if r == 0: return ('halt',)
        if r >= 3: return (ms, 'T3', i, 0)
        if r == 2:
            ms.append(0)
            if s is None or s >= 2: return ('halt',)
            i += 1; continue
        if s is None or i + 1 >= n: return ('inf',)
        r2, s2 = st[i + 1]
        if r2 >= 2: return (ms, 'TP', i + 1, s)
        ms.append(s)
        if s2 is None or s2 >= 2: return ('halt',)
        i += 2

def step(st):
    p = parse(st)
    if len(p) == 1: return p
    ms, kind, i, mt = p
    r, sX = st[i]
    Rp = r - 3 if kind == 'T3' else r - 2
    new = [(m + 2, 1) for m in ms] + [(mt + 2, 1)]
    if Rp > 0: new += [(1, 1), (Rp, sX)] + st[i + 1:]
    elif sX is None: new += [(1, None)]
    else: new += [(1, 1 + sX)] + st[i + 1:]
    return ('dv', new)

def check(trials=3000, seed=0):
    random.seed(seed); bad = 0
    for _ in range(trials):
        cur = [random.choice([0, 1, 1]) for _ in range(random.randint(0, 16))]
        for _ in range(30):
            a, b = step(from_cells(cur)), visit([1, 0] + cur)
            if a[0] != b[0] or (a[0] == 'dv' and (b[1][:2] != [1, 0] or from_cells(b[1][2:]) != a[1])):
                bad += 1; print('mismatch', cur, a, b); break
            if a[0] != 'dv': break
            cur = to_cells(a[1])
    print('mismatches', bad)

# ---- prefixes ----------------------------------------------------------------------------
def build(ms, d, X):
    st = []
    for m in ms: st += [(2, 1)] if m == 0 else [(1, m), (1, 1)]
    if d is not None: st.append((1, d))
    return st + [(X, None)]

def prefix(st):
    """Spent units and dangling blank count of a structure in front of a turned run."""
    ms, i, n = [], 0, len(st)
    while i < n:
        r, s = st[i]
        if (r, s) == (2, 1): ms.append(0); i += 1; continue
        if r == 1:
            if i == n - 1: return (tuple(ms), s)
            if st[i + 1] == (1, 1): ms.append(s); i += 2; continue
        return None
    return (tuple(ms), None)

def tau(ms, d, X=10**6, cap=10**6):
    """Run until the long run X is turned again; its new prefix, or halt/inf."""
    st = build(ms, d, X)
    for k in range(cap):
        p = parse(st)
        if k and len(p) > 1 and p[2] == len(st) - 1: return ('ok', prefix(st[:-1]), k)
        a = step(st)
        if a[0] != 'dv': return (a[0], None, k)
        st = a[1]
    return ('cap', None, cap)

def calls(st, cap=4000):
    """Turns with their c-cell position from the far end and prefix; caller = the latest earlier
    turn at a smaller position."""
    out, stack = [], []
    for _ in range(cap):
        p = parse(st)
        if len(p) == 1: break
        ms, kind, i, mt = p
        far = sum(r + (s or 0) for r, s in st[i + 1:])
        pos = far + st[i][0] - (3 if kind == 'T3' else 2)
        pre = prefix(st[:i])
        while stack and stack[-1][0] >= pos: stack.pop()
        if stack: out.append((stack[-1][1], pre))
        stack.append((pos, pre))
        st = step(st)[1]
    return out

def strip(p):
    ms, d = p; i = 0
    while i < len(ms) and ms[i] == 0: i += 1
    return (ms[i:], d)

if __name__ == '__main__':
    cmd = sys.argv[1] if len(sys.argv) > 1 else 'check'
    if cmd == 'check': check()
    elif cmd == 'tau':
        import itertools
        for n in range(3):
            for ms in itertools.product(range(3), repeat=n):
                for d in (None, 1, 2): print(ms, d, '->', tau(list(ms), d)[:2])
    elif cmd == 'calls':
        random.seed(int(sys.argv[2]) if len(sys.argv) > 2 else 0)
        edges = set()
        for _ in range(300):
            L = [random.choice([0, 1, 1]) for _ in range(random.randint(3, 18))]
            edges |= {(strip(a), strip(b)) for a, b in calls(from_cells(L))}
        adj = {}
        for a, b in edges: adj.setdefault(a, set()).add(b)
        sys.setrecursionlimit(10000)
        @functools.lru_cache(None)
        def h(u):  # raises RecursionError on a cycle
            return 1 + max((h(v) for v in adj.get(u, ())), default=0)
        nodes = {x for e in edges for x in e}
        print(len(edges), 'edges', len(nodes), 'stripped prefixes, height', max(map(h, nodes)))
