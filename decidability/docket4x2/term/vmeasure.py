#!/usr/bin/env python3
"""vmeasure.py: is there a linear measure on frontier visits, and in what features?

    vmeasure.py MACHINE CLOSED PATTERN... [-n RUNS] [-L LEN...] [-S STEPS] [--levels K]

Runs from random exempt configurations (as narrow/depth.py builds them: the pattern's fixed
context next to the head, a random free side of LEN cells) until they halt, enter the closed set
(CLOSED, a pattern file, `-` for none), or STEPS steps; runs that do neither are dropped. Every
pair of consecutive exempt visits in a kept run (the start counts as a visit) is a constraint: a
measure must fall from the first to the second.

A visit is described by features of the whole tape, after an optional strip of the longest
prefix `u^k` read from the visited frontier (u from a small candidate list, so a clean inert part
next to the frontier can weigh nothing, as T26's `strip3` and #34's `[2, 6^k]` do):

  len   cells from the frontier to the far end of the support (after the strip)
  c1    ones;  b**  bigram counts;  t***  trigram counts (of the stripped tape, tape order)
  pre   one-hot of the first P cells from the frontier (after the strip), P = 1..3
  st    one-hot of the state and of which frontier

Count weights are >= 0, one-hot weights free (they are bounded), so a solution is a measure
bounded below. Each family is tried as an LP (scipy HiGHS): first one level that falls on every
pair; failing that, lexicographic stages (maximise the pairs that fall strictly while none rises,
drop them, repeat) up to K levels. Printed: the smallest family/strip that works, its levels, and
the weights of the first level (the largest, rounded). A probe on samples, not a proof.
"""
import os
import random
import sys
from itertools import product

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'narrow'))
import fmap  # noqa: E402


def tape_words(tape, pos):
    lo = min([p for p, v in tape.items() if v] + [pos])
    hi = max([p for p, v in tape.items() if v] + [pos])
    return ''.join(str(tape.get(p, 0)) for p in range(lo, hi + 1)), pos - lo


def run(tm, pats, closed, q, tape, pos, steps):
    """The visits of one run: (pattern index, state, whole tape, head offset)."""
    lo = min(list(tape) + [pos])
    hi = max(list(tape) + [pos])
    ol = sum(v for p, v in tape.items() if p < pos)
    orr = sum(v for p, v in tape.items() if p > pos)
    vis = []
    for i, p in enumerate(pats):
        if p.match(q, tape, pos, lo, hi, ol, orr):
            vis.append((i, q) + tape_words(tape, pos))
            break
    for t in range(steps):
        if t and closed and any(c.match(q, tape, pos, lo, hi, ol, orr) for c in closed):
            return 'closed', vis
        x = tape.get(pos, 0)
        tr = tm[q, x]
        if tr is None:
            return 'halt', vis
        w, d, q = tr
        tape[pos] = w
        if d > 0:
            ol += w
            pos += 1
            orr -= tape.get(pos, 0)
            hi = max(hi, pos)
        else:
            orr += w
            pos -= 1
            ol -= tape.get(pos, 0)
            lo = min(lo, pos)
        for i, p in enumerate(pats):
            if p.match(q, tape, pos, lo, hi, ol, orr):
                vis.append((i, q) + tape_words(tape, pos))
                break
    return 'run', vis


def strip_candidates(words, top=12):
    """(prefix, period) pairs that cut the most off the visit words, on average: a fixed prefix of
    at most 3 cells, then the longest run of a period of at most 7 cells."""
    score = {}
    sample = words[:400]
    for pl in range(0, 8):
        for k in range(1, 8):
            for u in product('01', repeat=k):
                u = ''.join(u)
                if '1' not in u:
                    continue
                # a period is counted once, as its least rotation-free spelling
                tot = 0
                pres = {}
                for w in sample:
                    pre = w[:pl]
                    r = w[pl:]
                    j = 0
                    while r.startswith(u, j):
                        j += k
                    if j >= 2 * k:
                        pres[pre] = pres.get(pre, 0) + j
                for pre, t in pres.items():
                    score[(pre, u)] = t / len(sample)
    best = sorted(score.items(), key=lambda kv: -kv[1])[:top]
    return [('', '')] + [k for k, _ in best]


def oriented(word, off, free):
    """The tape read from the visited frontier, nearest first."""
    return word[::-1] if free == 'L' else word


def visit_word(v, pats):
    i, q, word, off = v
    return oriented(word, off, pats[i].free).rstrip('0')


def features(v, pats, strip, P=4):
    i, q, word, off = v
    w = visit_word(v, pats)
    pre, u = strip
    if u and w.startswith(pre):
        j = len(pre)
        while w.startswith(u, j):
            j += len(u)
        w = w[j:] if j > len(pre) else w
    f = {'len': len(w), 'c1': w.count('1')}
    s = w + '0'
    for k in (2, 3):
        for j in range(len(s) - k + 1):
            g = s[j:j + k]
            f[('b' if k == 2 else 't') + g] = f.get(('b' if k == 2 else 't') + g, 0) + 1
    for k in range(1, P + 1):
        f['pre' + (w + '0' * k)[:k]] = 1
    f['st%d%d' % (i, q)] = 1
    return f


def solve(pairs, names, onehot, levels):
    """Lexicographic LP stages over difference rows. Returns (levels used, pairs left, first w)."""
    nf = len(names)
    D = np.array(pairs, dtype=float)  # rows: f(v) - f(v')
    live = np.arange(len(D))
    used, first = 0, None
    bounds_w = [(None, None) if onehot[j] else (0, None) for j in range(nf)]
    # One level on everything first.
    res = linprog(np.array([0 if onehot[j] else 1e-4 for j in range(nf)]),
                  A_ub=csr_matrix(-D), b_ub=-np.ones(len(D)), bounds=bounds_w, method='highs')
    if res.status == 0:
        return 1, 0, res.x
    while len(live) and used < levels:
        Dl = D[live]
        m = len(live)
        # variables: w (nf), s (m); maximise sum s; Dl w - s >= 0, s <= 1
        A = np.hstack([-Dl, np.eye(m)])
        c = np.concatenate([np.zeros(nf), -np.ones(m)])
        # keep w bounded so the LP is bounded
        res = linprog(c, A_ub=csr_matrix(A), b_ub=np.zeros(m),
                      bounds=[((-1e4 if onehot[j] else 0), 1e4) for j in range(nf)] + [(0, 1)] * m,
                      method='highs')
        if res.status != 0 or -res.fun < 0.5:
            break
        s = res.x[nf:]
        if first is None:
            first = res.x[:nf]
        used += 1
        live = live[s < 0.5]
    return used, len(live), first


def main():
    a = sys.argv[1:]
    m = a.pop(0)
    cf = a.pop(0)
    closed = [fmap.Pat(l.strip()) for l in open(cf) if l.strip() and not l.startswith('#')] if cf != '-' else []
    pats, Ls, n, S, K = [], [], 400, 20000, 3
    while a:
        x = a.pop(0)
        if x == '-n':
            n = int(a.pop(0))
        elif x == '-L':
            while a and a[0].isdigit():
                Ls.append(int(a.pop(0)))
        elif x == '-S':
            S = int(a.pop(0))
        elif x == '--levels':
            K = int(a.pop(0))
        else:
            pats.append(fmap.Pat(x))
    Ls = Ls or [8, 16, 32]
    tm = fmap.parse(m)
    R = random.Random(1)
    seqs = []
    kept = dropped = 0
    for L in Ls:
        for _ in range(n):
            p = R.choice(pats)
            if p.free == '-':
                continue
            ctx = p.left[2:] if p.free == 'L' else p.right[:-2]
            ctx = ''.join(c if c in '01' else R.choice('01') for c in ctx)
            w = ''.join(R.choice('01') for _ in range(L))
            w = w + ctx if p.free == 'L' else ctx + w
            q = R.choice(sorted(p.states))
            if p.free == 'L':
                tape = {i - len(w): int(c) for i, c in enumerate(w)}
            else:
                tape = {1 + i: int(c) for i, c in enumerate(w)}
            tape[0] = int(p.head[0]) if p.head != '.' else R.randrange(2)
            res, vis = run(tm, pats, closed, q, tape, 0, S)
            if res == 'run':
                dropped += 1
                continue
            kept += 1
            if len(vis) >= 2:
                seqs.append(vis)
    npairs = sum(len(v) - 1 for v in seqs)
    maxv = max((len(v) for v in seqs), default=0)
    print('%s: %d runs kept, %d dropped (no end in %d steps), %d visit pairs, longest chain %d'
          % (m, kept, dropped, S, npairs, maxv))
    if not npairs:
        print('  no pairs: every kept run visits at most once')
        return
    best = None
    words = [visit_word(v, pats) for vs in seqs for v in vs]
    for strip in strip_candidates(words):
        rows, keys = [], {}
        fs = [[features(v, pats, strip) for v in vs] for vs in seqs]
        for f in (x for vs in fs for x in vs):
            for k in f:
                keys.setdefault(k, len(keys))
        names = list(keys)
        onehot = [k.startswith('pre') or k.startswith('st') for k in names]
        seen = set()
        for vs in fs:
            for f0, f1 in zip(vs, vs[1:]):
                r = [0.0] * len(names)
                for k, v in f0.items():
                    r[keys[k]] += v
                for k, v in f1.items():
                    r[keys[k]] -= v
                t = tuple(r)
                if t not in seen:
                    seen.add(t)
                    rows.append(r)
        lv, left, w = solve(rows, names, onehot, K)
        score = (left, lv, len(strip[0]) + len(strip[1]))
        if best is None or score < best[0]:
            best = (score, strip, lv, left, w, names, len(rows))
        if left == 0 and lv == 1:
            break
    (score, strip, lv, left, w, names, nrows) = best
    print('  best: strip %s, %d level(s), %d of %d distinct pairs left'
          % (('%s(%s)*' % strip) if strip[1] else '-', lv, left, nrows))
    if w is not None:
        terms = sorted(((abs(x), nm, x) for nm, x in zip(names, w) if abs(x) > 1e-6), reverse=True)[:12]
        print('  first level:', ', '.join('%s %.3g' % (nm, x) for _, nm, x in terms))


if __name__ == '__main__':
    main()
