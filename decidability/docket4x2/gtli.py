#!/usr/bin/env python3
"""The walk with visits ended by induction on the extent of the word (prototype, not Lean).

Notes: ../targets/4x2-remaining.md. walkabs.py and walkref.py end visits by induction on
|w| for words w u with u in a finite set of tails, which fails when visits keep leaving
longer tails (a counter at the far end). Here the induction is on the extent of the whole
word (one past its last nonblank cell), with no tails:

  V' A visit on a word of extent n >= 1 is a cell process on its first cell, whose
     sub-visits are on the rest, of extent at most n - 1. The first ends by induction. A
     later one is on a word of extent at most n - 1 too, unless an earlier sub-visit
     *grew* the word (left a nonblank cell at or past the old extent). So: with a flag on
     every outcome saying whether the visit may have grown the word, a cell process makes
     no sub-visit after a flagged one, and has no cycle. The base, extent 0, is the blank
     word: its visits are simulated (halt, escape, translated cycler, or back leaving a
     known word).
  W  and A as in walkabs.py.

Abstract words: a prefix p of at most K cells and an end: '$' (blanks after p, so the
word is exactly p) or '+' (a nonblank somewhere after p). Outcomes: None (halt), 'E'
(escape), (r, word, flag). Flags: for an exact word, whether the extent rose (or the word
outgrew K); otherwise whether a sub-visit was flagged. The table is the least fixpoint,
so it holds every way a real visit comes back (partial correctness), flags included.

python3 gtli.py [-K7] [--mirror] SPEC...
python3 gtli.py --sweep FILE [K..] > out.tsv
"""
import sys, itertools

CAP = 4   # growth bounds 0 .. CAP - 1; CAP stands for any growth
from walkabs import table, mirror, left_forever

def make(K):
    def strip(p):
        p = list(p)
        while p and p[-1] == 0: p.pop()
        return tuple(p)
    def norm(p, e):
        if e == '$':
            p = strip(p)
            if len(p) > K: return (p[:K], '+')
            return (p, '$')
        return (tuple(p[:K]), '+')
    def heads(word):
        p, e = word
        if p: return [(p[0], norm(p[1:], e))]
        if e == '$': return [(0, ((), '$'))]
        return [(0, ((), '+')), (1, ((), '$')), (1, ((), '+'))]
    def ext(word):
        return len(word[0]) if word[1] == '$' else None
    words = [(p, '+') for n in range(K + 1) for p in itertools.product((0, 1), repeat=n)]
    words += [(p, '$') for n in range(K + 1) for p in itertools.product((0, 1), repeat=n) if not p or p[-1] == 1]
    return strip, norm, heads, ext, words

def blank_visits(T, lent, norm, strip, W=8, steps=5000):
    """the visit from each q on the blank word: H, E (escape or translated cycler), or
    (r, word, flag)"""
    base = {}
    for q0 in lent:
        tape = [0] * 8; pos = 0; q = q0; r = None; maxpos = -1; events = {}; minsince = {}
        for i in range(steps):
            if pos >= len(tape): tape += [0] * 16
            if pos > maxpos:
                maxpos = pos
                if left_forever(T, q): r = 'E'; break
                if pos >= W:
                    key = (q, tuple(tape[pos - W:pos]))
                    if any(minsince[P1] >= P1 - W for P1 in events.get(key, [])): r = 'E'; break
                    events.setdefault(key, []).append(pos); minsince[pos] = pos
            a = T[(q, tape[pos])]
            if a is None: r = 'H'; break
            tape[pos] = a[0]; pos += 1 if a[1] == 'L' else -1; q = a[2]
            for P1 in minsince:
                if pos < minsince[P1]: minsince[P1] = pos
            if pos < 0: r = (q, norm(tuple(tape), '$'), min(CAP, len(strip(tape)))); break
        if r is None: return None
        base[q0] = {None if r == 'H' else r}
    return base

def analyze(spec, K, out=print):
    T, m = table(spec)
    lent = sorted({a[2] for a in T.values() if a and a[1] == 'L'})
    rent = sorted({a[2] for a in T.values() if a and a[1] == 'R'})
    strip, norm, heads, ext, words = make(K)
    base = blank_visits(T, lent, norm, strip)
    if base is None: return "V' fails: a visit on the blank word does not end"
    S = {}
    for q in lent:
        for wd in words: S[(q, wd)] = set(base[q]) if wd == ((), '$') else set()
    def proc(q, x, rest, exact_in=None):
        """outcomes of the cell process from (q, x) over rest; exact_in = the extent of
        x :: rest when that word is exact"""
        res = set(); todo = [(q, x, rest, 0)]; done = set()
        while todo:
            st = todo.pop()
            if st in done: continue
            done.add(st); q1, x1, r1, g = st
            a = T[(q1, x1)]
            if a is None: res.add(None); continue
            w, d, q2 = a
            if d == 'R':
                nw = norm((w,) + r1[0], r1[1])
                if exact_in is not None and nw[1] == '$':
                    g2 = min(CAP, max(0, len(nw[0]) - exact_in))
                else:
                    # the rest grew by at most the sum of the sub-visits' growths; the
                    # first cell adds one only if it started at the end of the word
                    g2 = min(CAP, g + (1 if rest == ((), '$') and x == 0 else 0))
                res.add((q2, nw, g2)); continue
            for o in S[(q2, r1)]:
                if o is None or o == 'E': res.add(o); continue
                todo.append((o[0], w, o[1], min(CAP, g + o[2])))
        return res
    changed = True
    while changed:
        changed = False
        for (q, wd) in S:
            if wd == ((), '$'): continue
            new = set()
            for x, rest in heads(wd):
                new |= proc(q, x, rest, ext(wd))
            if not new <= S[(q, wd)]: S[(q, wd)] |= new; changed = True
    # the cell graph: nodes (q, x, rest, flag)
    def succ(u):
        q, x, rest, g = u
        a = T[(q, x)]
        if a is None or a[1] == 'R': return []
        w, _, q2 = a
        return [(o[0], w, o[1], min(CAP, g + o[2])) for o in S[(q2, rest)] if o is not None and o != 'E']
    full = [wd for wd in words if wd[1] == '$' or len(wd[0]) == K]
    def refine(wd):
        p, e = wd
        if e == '$' or len(p) == K: return [wd]
        return [f for f in full if f[0][:len(p)] == p and (e == '+' or True)]
    def check(entry):
        """no cycle in a cell process (nodes carry the growth so far)"""
        state = {}
        for q in entry:
            for wd in words:
                for x in (0, 1):
                    u0 = (q, x, wd, 0)
                    if u0 in state: continue
                    stack = [(u0, iter(succ(u0)))]; state[u0] = 1
                    while stack:
                        u, it = stack[-1]
                        v = next(it, None)
                        if v is None: stack.pop(); state[u] = 2; continue
                        if state.get(v) == 1: return 'cycle'
                        if v not in state:
                            state[v] = 1; stack.append((v, iter(succ(v))))
        return None
    if check(lent): return "V' fails: visit cell graph has a cycle"
    # the call graph on visit keys (q, word at full precision): an edge for every
    # sub-visit, weighted (growth before it) - 1; every cycle must weigh less than 0
    edges = {}
    for q in lent:
        for wd in full:
            if wd == ((), '$'): continue
            key = (q, wd); out_ = set()
            seen_ = set(); todo = [(q, x, rest, 0) for x, rest in heads(wd)]
            while todo:
                u = todo.pop()
                if u in seen_: continue
                seen_.add(u)
                a = T[(u[0], u[1])]
                if a and a[1] == 'L':
                    for f in refine(u[2]):
                        if f != ((), '$'): out_.add(((a[2], f), u[3]))
                todo.extend(succ(u))
            edges[key] = out_
    nodes = list(edges)
    h = {k: 0 for k in nodes}
    for it in range(len(nodes) + 1):
        ch = False
        for k in nodes:
            for k2, g in edges[k]:
                w = (100 if g >= CAP else g - 1)
                if k2 in h and h[k2] + w > h[k]:
                    h[k] = h[k2] + w; ch = True
        if not ch: break
        if max(h.values()) > 100 * len(nodes): ch = True; break
    if ch: return "V' fails: a call cycle without net descent"
    # cycles of weight 0 lie on tight edges
    tight = {k: [k2 for k2, g in edges[k] if k2 in h and g < CAP and h[k2] + g - 1 == h[k]] for k in nodes}
    col = {}
    def tdfs(u):
        col[u] = 1
        for v in tight[u]:
            if col.get(v) == 1 or (v not in col and not tdfs(v)): return False
        col[u] = 2
        return True
    if not all(tdfs(u) for u in nodes if u not in col): return "V' fails: a call cycle without net descent"
    if check(range(m)): return 'W fails: walk cell graph has a cycle'
    starts = [(q, wd) for q in rent for wd in (((), '$'), ((), '+'))]
    succw = {}; todo = list(starts); seen = set(starts)
    while todo:
        u = todo.pop()
        succw[u] = {(o if o is None or o == 'E' else (o[0], o[1])) for o in proc(u[0], 0, u[1])}
        for v in succw[u]:
            if v is None or v == 'E' or v in seen: continue
            seen.add(v); todo.append(v)
    G = set(succw); changed = True
    while changed:
        changed = False
        for u in list(G):
            if any(v is None or v == 'E' or v not in G for v in succw[u]):
                G.discard(u); changed = True
    color = {}
    sys.setrecursionlimit(100000)
    def dfs(u):
        color[u] = 1
        for v in succw[u]:
            if v is None or v == 'E' or v in G: continue
            if color.get(v) == 1 or (v not in color and not dfs(v)): return False
        color[u] = 2
        return True
    if not all(dfs(s) for s in starts if s not in G): return 'A fails at K=%d: a cycle outside the glider' % K
    out('  walk graph %d nodes, glider %d nodes' % (len(succw), len(G)))
    return 'pass'

def best(spec, Ks=(7, 11)):
    r = None
    for K in Ks:
        r = analyze(spec, K, out=lambda s: None)
        if not r.startswith('A fails'): return r, K
    return r, K

if __name__ == '__main__':
    args = sys.argv[1:]
    if args and args[0] == '--sweep':
        import time
        Ks = tuple(int(k) for k in args[2:]) or (7, 11)
        for line in open(args[1]):
            spec = line.split()[0]
            if spec == 'machine' or '_' not in spec: continue
            t = time.time()
            rl, kl = best(spec, Ks); rr, kr = best(mirror(spec), Ks)
            print('%s\t%s\t%s\t%.2f' % (spec, rl if rl != 'pass' else 'pass K=%d' % kl,
                                        rr if rr != 'pass' else 'pass K=%d' % kr, time.time() - t), flush=True)
        sys.exit()
    K = 7; mir = False
    while args and (args[0].startswith('-K') or args[0] == '--mirror'):
        a = args.pop(0)
        if a.startswith('-K'): K = int(a[2:])
        else: mir = True
    for spec in args:
        print(spec, '(mirrored)' if mir else '', end=': ')
        print(analyze(mirror(spec) if mir else spec, K, out=lambda s: print('\n' + s, end='')))
