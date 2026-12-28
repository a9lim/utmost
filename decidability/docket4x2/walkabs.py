#!/usr/bin/env python3
"""A walk with visits to one side, checked by a prefix abstraction (prototype, not Lean).

Notes: ../targets/4x2-zigzag6.md and 4x2-zigzag7.md. Visits go to the left; pass --mirror
for a machine whose visits go to the right. The argument this checks:

  V  A visit to the left on the all-blank word halts or escapes (runs left for ever), and
     the cell process of a visit is acyclic (finitely many sub-visits per cell). Then, by
     induction on the length of the word below the head, every visit halts, escapes, or
     comes back without having read past the word.
  W  The cell process of a cell reached from the left is acyclic, so the run is a walk to
     the right: it halts, a visit escapes, or the head reaches the blank right part.
  A  Over blanks the walk is a map on left words. Its abstraction keeps the first K cells
     (rest unknown); visit outcomes are the least fixpoint of the cell process over the
     finite domain, plus 'escape' for a visit on a blank tail. A set G of abstract words
     closed under the map, with no halt or escape below it, is the glider (greatest
     fixpoint). Every path from the unknown word that avoids G is finite (no cycle).

Then the machine is decided by simulating until it halts, escapes (left-entered state on
a blank with nothing but blanks on its left), or arrives on a blank right of everything
with its left word in G.
"""
import sys, itertools, functools

def table(spec):
    T = {}
    rows = spec.split('_')
    for q, row in enumerate(rows):
        for s in range(2):
            c = row[3*s:3*s+3]
            T[(q, s)] = None if c[0] == '-' else (int(c[0]), c[1], ord(c[2]) - 65)
    return T, len(rows)

def mirror(spec):
    return spec.translate(str.maketrans('LR', 'RL'))

def left_forever(T, q):
    """from q on a blank with only blanks deeper: every step moves left onto a blank, for ever"""
    seen = set()
    while q not in seen:
        seen.add(q)
        a = T[(q, 0)]
        if a is None or a[1] != 'L': return False
        q = a[2]
    return True

def blank_visit(T, q, steps=200):
    """visit to the left from state q on an all-blank half-tape: 'H', 'E' (left for ever), or 'R'/'?'.
    'E' only once the head stands on a fresh blank, everything deeper blank, in a state whose
    moves on blanks go left for ever."""
    tape = {}; pos = 0
    for _ in range(steps):
        if pos >= max(tape, default=-1) + 1 and left_forever(T, q): return 'E'
        a = T[(q, tape.get(pos, 0))]
        if a is None: return 'H'
        tape[pos] = a[0]; pos += 1 if a[1] == 'L' else -1; q = a[2]
        if pos < 0: return 'R'
    return '?'

def acyclic(T, entry, back):
    color = {}
    def dfs(u):
        color[u] = 1
        a = T[u]
        if a is not None and a[1] == 'L':
            for r in back:
                v = (r, a[0])
                if color.get(v) == 1 or (v not in color and not dfs(v)): return False
        color[u] = 2
        return True
    return all(dfs((q, x)) for q in entry for x in (0, 1) if (q, x) not in color)

def analyze(spec, K, out=print):
    T, m = table(spec)
    S_ = 'ABCDEFGH'
    lent = sorted({a[2] for a in T.values() if a and a[1] == 'L'})
    rent = sorted({a[2] for a in T.values() if a and a[1] == 'R'})
    base = {}
    for q in lent:
        b = blank_visit(T, q)
        if b not in 'HE': return 'V fails: visit from %s on blanks %s' % (S_[q], {'R': 'comes back', '?': 'unclear'}[b])
        base[q] = None if b == 'H' else 'E'
    if not acyclic(T, lent, rent): return 'V fails: visit cell process has a cycle'
    if not acyclic(T, rent, rent): return 'W fails: walk cell process has a cycle'
    tr = lambda p: p[:K]
    WORDS = [p for n in range(K + 1) for p in itertools.product((0, 1), repeat=n)]
    S = {(q, p): set() for q in lent for p in WORDS}
    for q in lent: S[(q, ())].add(base[q])
    heads = lambda p: [(p[0], p[1:])] if p else [(0, ()), (1, ())]
    def proc(q, x, rest):
        """cell process at a cell holding x, entered in q, with abstract word rest below"""
        res = set(); todo = [(q, x, rest)]; done = set()
        while todo:
            st = todo.pop()
            if st in done: continue
            done.add(st); q1, x1, r1 = st
            a = T[(q1, x1)]
            if a is None: res.add(None); continue
            w, d, q2 = a
            if d == 'R': res.add((q2, tr((w,) + r1))); continue
            for o in S[(q2, tr(r1))]:
                if o is None or o == 'E': res.add(o); continue
                todo.append((o[0], w, o[1]))
        return res
    rounds = 0; changed = True
    while changed:
        changed = False; rounds += 1
        for (q, p) in S:
            new = set()
            for x, rest in heads(p): new |= proc(q, x, rest)
            if not new <= S[(q, p)]: S[(q, p)] |= new; changed = True
    # the walk over blanks: arrive on a blank in q (moving right) with left word p
    starts = [(q, ()) for q in rent]
    succ = {}; todo = list(starts); seen = set(starts)
    while todo:
        u = todo.pop()
        succ[u] = proc(u[0], 0, u[1])
        for v in succ[u]:
            if v is None or v == 'E' or v in seen: continue
            seen.add(v); todo.append(v)
    # glider: greatest set closed under succ with no halt/escape
    G = set(succ)
    changed = True
    while changed:
        changed = False
        for u in list(G):
            if any(v is None or v == 'E' or v not in G for v in succ[u]):
                G.discard(u); changed = True
    color = {}
    def dfs(u):
        color[u] = 1
        for v in succ[u]:
            if v is None or v == 'E' or v in G: continue
            if color.get(v) == 1 or (v not in color and not dfs(v)): return False
        color[u] = 2
        return True
    if not all(dfs(s) for s in starts if s not in G): return 'A fails at K=%d: a cycle outside the glider' % K
    @functools.lru_cache(None)
    def depth(u):
        if u in G: return 0
        return 1 + max([depth(v) for v in succ[u] if v is not None and v != 'E'] + [0])
    show = lambda u: S_[u[0]] + ':' + (''.join(map(str, u[1])) or '.')
    out('  fixpoint in %d rounds, %d outcomes; walk graph %d nodes, glider %d nodes, at most %d steps to it'
        % (rounds, sum(len(v) for v in S.values()), len(succ), len(G), max(depth(s) for s in starts)))
    out('  glider: ' + ' '.join(sorted(show(u) for u in G)))
    return 'pass'

if __name__ == '__main__':
    args = sys.argv[1:]
    K = 7; mir = False
    while args and (args[0].startswith('-K') or args[0].startswith('-c') or args[0] == '--mirror'):
        a = args.pop(0)
        if a.startswith('-K'): K = int(a[2:])
        elif a == '--mirror': mir = True
    for spec in args:
        print(spec, '(mirrored)' if mir else '', end=': ')
        print(analyze(mirror(spec) if mir else spec, K, out=lambda s: print('\n' + s, end='')))
