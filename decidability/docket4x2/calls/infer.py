#!/usr/bin/env python3
"""Infer a scan grammar (`Utmost.Calls.Prog`) for a machine and search a weighted-automaton
ranking for it. Notes in decidability/targets/4x2-calls.md.

A scan of procedure (s0, lam) on a right word w starts in s0 on w's first cell with lam (nearest
cell first) to its left, and returns when the head first moves left past lam. Its phase is the
state then, and the cells right of the boundary are rho[phase] followed by the answer.

  infer.py SPEC S0 LAM [--mirror] [--k K] [--lean NS] [--quiet]

SPEC is standard format, S0 a state letter, LAM a string of symbols ('' for none).
"""
import sys, random, argparse, itertools
from fractions import Fraction
from collections import defaultdict

# ---------------------------------------------------------------- machines

def parse(spec):
    rows = spec.split('_')
    m = len(rows)
    n = len(rows[0]) // 3
    T = {}
    for q, row in enumerate(rows):
        for s in range(n):
            a = row[3 * s:3 * s + 3]
            if '-' in a or 'Z' in a:
                T[(q, s)] = None
            else:
                T[(q, s)] = (int(a[0]), a[1], ord(a[2]) - 65)
    return m, n, T

def mirror(T):
    return {k: (None if v is None else (v[0], 'L' if v[1] == 'R' else 'R', v[2]))
            for k, v in T.items()}

# ---------------------------------------------------------------- concrete scans

def scan_concrete(T, s0, lam, w, budget=200000):
    """Run the scan of w. Returns ('ret', q, R) with R the cells from the boundary on (padded),
    ('halt',), ('long',)."""
    tape = defaultdict(int)
    for j, c in enumerate(lam):
        tape[-1 - j] = c
    for j, c in enumerate(w):
        tape[j] = c
    bound = -len(lam) - 1
    pos, q = 0, s0
    for _ in range(budget):
        a = tape[pos]
        act = T[(q, a)]
        if act is None:
            return ('halt',)
        wr, d, q2 = act
        tape[pos] = wr
        pos += 1 if d == 'R' else -1
        q = q2
        if pos == bound:
            hi = max([k for k, v in tape.items() if v] + [bound])
            R = [tape[k] for k in range(bound + 1, hi + 1)]
            return ('ret', q, R)
    return ('long',)

def lcp(lists):
    if not lists:
        return []
    out = []
    for cols in zip(*lists):
        if all(c == cols[0] for c in cols):
            out.append(cols[0])
        else:
            break
    return out

def phases_rho(T, n, s0, lam, samples=3000, maxlen=14, seed=1, budget=200000):
    rnd = random.Random(seed)
    words = [list(t) for L in range(0, 9) for t in itertools.product(range(n), repeat=L)]
    words += [[rnd.randrange(n) for _ in range(rnd.randrange(9, maxlen + 1))]
              for _ in range(samples)]
    rets = defaultdict(list)
    kinds = defaultdict(int)
    for w in words:
        r = scan_concrete(T, s0, lam, w, budget)
        kinds[r[0]] += 1
        if r[0] == 'ret':
            rets[r[1]].append(r[2])
    rho = {}
    for q, Rs in rets.items():
        L = max(len(R) for R in Rs) + 4
        rho[q] = lcp([R + [0] * (L - len(R)) for R in Rs])
    return rho, dict(kinds), {q: len(v) for q, v in rets.items()}

# ---------------------------------------------------------------- symbolic inference

class Unknown(Exception):
    pass

def infer(T, s0, lam, rho, phases, maxsteps=400, maxnodes=20000, maxdepth=12):
    """The Prog tree. Nodes: ('read', {i: node}, node), ('ret', q, pre, k), ('stop', k),
    ('call', pre, ctx, k, {q: node}), ('none',), ('unknown', why)."""
    count = [0]
    n = max(s for _, s in T) + 1

    def run_with_nodes(q, L, R, free, depth, readpre):
        count[0] += 1
        if count[0] > maxnodes:
            raise Unknown('nodes')
        L, R = list(L), list(R)
        for k in range(maxsteps + 1):
            if q == s0 and len(L) > len(lam) and L[:len(lam)] == lam and \
                    probe(q, L, R, free, len(L) - len(lam)) != 'done':
                ctx = L[len(lam):]
                if readpre is not None and R == readpre:
                    return ('loop', k)
                if depth >= maxdepth:
                    return ('unknown', 'depth')
                nxt = {p: junk(node(p, ctx[1:], [ctx[0]] + rho[p], True, depth + 1, None))
                       for p in phases}
                return ('call', R, ctx, k, free, nxt)
            if not R:
                if free:
                    return None
                a, rest = 0, []
            else:
                a, rest = R[0], R[1:]
            act = T[(q, a)]
            if act is None:
                return ('stop', k + 1)
            wr, d, q2 = act
            if d == 'R':
                L, R, q = [wr] + L, rest, q2
            else:
                if not L:
                    if q2 not in rho:
                        return ('badret', q2)
                    cells = [wr] + rest
                    if cells[:len(rho[q2])] != rho[q2]:
                        return ('badret', q2)
                    return ('ret', q2, cells[len(rho[q2]):], k, free)
                L, R, q = L[1:], [L[0], wr] + rest, q2
        if not free and not R:
            return ('escape', q, L[:4])
        return ('unknown', 'steps')

    def probe(q, L, R, free, boundary):
        # Does the scan started here need the free word before it returns past `boundary`
        # context cells, halts, or runs long?
        L, R = list(L), list(R)
        for _ in range(maxsteps):
            if len(L) < boundary:
                return 'done'
            if not R:
                if free:
                    return 'needs'
                a, rest = 0, []
            else:
                a, rest = R[0], R[1:]
            act = T[(q, a)]
            if act is None:
                return 'done'
            wr, d, q2 = act
            if d == 'R':
                L, R, q = [wr] + L, rest, q2
            else:
                if not L:
                    return 'done'
                L, R, q = L[1:], [L[0], wr] + rest, q2
        return 'long'

    def junk(t):
        # A continuation that does not close becomes unreachable; the ranking must show it is.
        return ('none',) if closed(t) is False else t

    def node(q, L, R, free, depth, readpre):
        r = run_with_nodes(q, L, R, free, depth, readpre)
        if r is None:
            rp = None if readpre is None else readpre + [None]
            return ('read', {i: node(q, L, R + [i], True, depth,
                                     None if readpre is None else readpre + [i])
                             for i in range(n)},
                    node(q, L, R, False, depth, readpre))
        return r

    return node(s0, lam, [], True, 0, [])

def closed(t):
    tag = t[0]
    if tag in ('unknown', 'badret'):
        return False
    if tag == 'read':
        return all(closed(c) for c in t[1].values()) and closed(t[2])
    if tag == 'call':
        return all(closed(c) for c in t[5].values())
    return True

def leaves(t, acc=None):
    acc = defaultdict(int) if acc is None else acc
    tag = t[0]
    acc[tag] += 1
    if tag == 'read':
        for c in t[1].values():
            leaves(c, acc)
        leaves(t[2], acc)
    elif tag == 'call':
        for c in t[5].values():
            leaves(c, acc)
    return acc

def show(t, ind=0):
    pad = '  ' * ind
    tag = t[0]
    if tag == 'read':
        out = [pad + 'read']
        for i, c in t[1].items():
            out.append(pad + f' {i}:')
            out += show(c, ind + 1)
        out.append(pad + ' end:')
        out += show(t[2], ind + 1)
        return out
    if tag == 'call':
        out = [pad + f'call pre={t[1]} ctx={t[2]} k={t[3]}']
        for q, c in t[5].items():
            out.append(pad + f' {chr(65 + q)}:')
            out += show(c, ind + 1)
        return out
    if tag == 'ret':
        return [pad + f'ret {chr(65 + t[1])} pre={t[2]} k={t[3]}']
    return [pad + str(t)]

# ---------------------------------------------------------------- automata and the LP

def window(n, k):
    """States: words of length <= k (the first k cells, near end first)."""
    states = [tuple(t) for L in range(k + 1) for t in itertools.product(range(n), repeat=L)]
    idx = {s: j for j, s in enumerate(states)}
    delta = [[idx[((i,) + s)[:k]] for s in states] for i in range(n)]
    return len(states), idx[()], delta

def colorOf(delta, pre, c):
    for i in reversed(pre):
        c = delta[i][c]
    return c

def walk(tree, a, z0, delta, n, allowed, strict=True):
    """Constraints and produced triples for the current allowed set. Linear forms are dicts
    var -> coeff with var ('w', i, c) or ('d', q, ci, cy). A constraint (lhs, rhs, strict)
    means lhs <= rhs, or lhs + 1 <= rhs."""
    cons = []
    produced = set()
    bad = []

    def costOf(pre, c):
        f = defaultdict(int)
        for i in reversed(pre):
            f[('w', i, c)] += 1
            c = delta[i][c]
        return f

    def add(f, g, s=1):
        h = defaultdict(int, f)
        for k, v in g.items():
            h[k] += s * v
        return h

    def go(t, ci, c, D):
        tag = t[0]
        if tag == 'read':
            if c == z0:
                go(t[2], ci, c, D)
            for i, ch in t[1].items():
                for c2 in range(a):
                    if delta[i][c2] == c:
                        go(ch, ci, c2, add(D, {('w', i, c2): 1}))
        elif tag == 'ret':
            q, pre = t[1], t[2]
            co = colorOf(delta, pre, c)
            produced.add((q, ci, co))
            cons.append((add(costOf(pre, c), {('d', q, ci, co): 1}), D, False))
        elif tag in ('stop', 'escape', 'loop'):
            pass
        elif tag == 'call':
            pre, nxt = t[1], t[5]
            cv = colorOf(delta, pre, c)
            cp = costOf(pre, c)
            cons.append((cp, D, strict))
            for (q, cin, cy) in allowed:
                if cin != cv:
                    continue
                if q not in nxt:
                    bad.append(('phase', q))
                    continue
                go(nxt[q], ci, cy, add(add(D, cp, -1), {('d', q, cin, cy): 1}))
        else:
            bad.append(tag)

    for ci in range(a):
        go(tree, ci, ci, {})
    return cons, produced, bad

def reachable(tree, a, z0, delta, n):
    allowed = set()
    while True:
        _, produced, bad = walk(tree, a, z0, delta, n, allowed)
        if bad:
            return allowed, bad
        if produced <= allowed:
            return allowed, []
        allowed |= produced

def solve(cons, a, n, allowed, lower=None, free=()):
    import numpy as np
    from scipy.optimize import linprog
    vars_ = sorted({v for f, g, _ in cons for v in list(f) + list(g)} |
                   {('w', i, c) for i in range(n) for c in range(a)} |
                   {('d',) + t for t in allowed})
    ix = {v: j for j, v in enumerate(vars_)}
    rows, b = [], []
    seen = set()
    for f, g, s in cons:
        h = defaultdict(int, f)
        for k, v in g.items():
            h[k] -= v
        key = (tuple(sorted((k, v) for k, v in h.items() if v)), s)
        if key in seen:
            continue
        seen.add(key)
        row = [0] * len(vars_)
        for k, v in h.items():
            row[ix[k]] += v
        rows.append(row)
        b.append(-1 if s else 0)
    if not rows:
        return {}
    A = np.array(rows, dtype=float)
    lower = lower or {}
    res = linprog(np.ones(len(vars_)), A_ub=A, b_ub=np.array(b, dtype=float),
                  bounds=[(None, None) if v in free else (lower.get(v, 0), None) for v in vars_],
                  method='highs')
    if res.status != 0:
        return None
    # exact: rationalize, scale, verify
    for den in (1, 2, 3, 4, 6, 12, 24, 60, 120, 720, 5040):
        xs = [Fraction(v).limit_denominator(den) for v in res.x]
        lcm = 1
        for x in xs:
            lcm = lcm * x.denominator // __import__('math').gcd(lcm, x.denominator)
        xi = [int(x * lcm) for x in xs]
        okk = all(sum(r[j] * xi[j] for j in range(len(xi)) if r[j]) <= (-1 if bb < 0 else 0)
                  for r, bb in zip(rows, b)) and all(xi[ix[v]] >= lo for v, lo in lower.items()
                                                     if v in ix)
        if okk:
            return {v: xi[ix[v]] for v in vars_}
    return None

def rank(tree, n, kmax=4, quiet=False):
    for k in range(kmax + 1):
        a, z0, delta = window(n, k)
        allowed, bad = reachable(tree, a, z0, delta, n)
        if bad:
            if not quiet:
                print(f'  window {k} ({a} states): unreachable branch reached: {bad[:3]}')
            continue
        cons, _, _ = walk(tree, a, z0, delta, n, allowed)
        sol = solve(cons, a, n, allowed)
        if not quiet:
            print(f'  window {k} ({a} states): {len(allowed)} triples, {len(cons)} constraints:'
                  f' {"ranked" if sol is not None else "no ranking"}')
        if sol is not None:
            return k, a, z0, delta, allowed, sol
    return None

# ---------------------------------------------------------------- main

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('spec')
    ap.add_argument('s0')
    ap.add_argument('lam')
    ap.add_argument('--mirror', action='store_true')
    ap.add_argument('--k', type=int, default=4)
    ap.add_argument('--quiet', action='store_true')
    args = ap.parse_args()
    m, n, T = parse(args.spec)
    if args.mirror:
        T = mirror(T)
    s0 = ord(args.s0) - 65
    lam = [int(c) for c in args.lam]
    rho, kinds, counts = phases_rho(T, n, s0, lam)
    print('samples:', kinds, 'returns by phase:', {chr(65 + q): c for q, c in counts.items()})
    print('rho:', {chr(65 + q): ''.join(map(str, r)) for q, r in sorted(rho.items())})
    try:
        tree = infer(T, s0, lam, rho, sorted(rho))
    except Unknown as e:
        print('inference:', e)
        return
    lv = dict(leaves(tree))
    print('tree:', lv)
    if not args.quiet:
        print('\n'.join(show(tree)))
    if not closed(tree):
        print('not closed')
        return
    r = rank(tree, n, args.k)
    print('result:', 'ranked' if r else 'none')

if __name__ == '__main__':
    main()
