"""A potential's census on real runs: for every step with both ends outside the closed set, does
the potential (a tuple, compared lexicographically) fall, stay, or rise; turns and frontier steps
(the steps a sweep rank must make strict) must fall. Usage from a script:
    census.run(spec, setfile, phi, n, seed, steps)  ->  Counter of (kind, verdict) and examples."""
import os, random, sys
from collections import Counter, defaultdict
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import audit


def run(spec, setf, phi, n=500, seed=1, steps=20000, span=(4, 30), starts=None, show=3):
    T = audit.parse(spec)
    pats = audit.load(setf)
    rng = random.Random(seed)
    res = Counter()
    ex = defaultdict(list)
    for k in range(n):
        if starts:
            q, cells, p = starts(rng)
        else:
            sp = rng.randint(*span)
            cells = [rng.randint(0, 1) for _ in range(sp)]
            q, p = rng.randrange(4), rng.randrange(sp)
        pad = 400
        tape = [0] * pad + cells + [0] * pad
        pos = pad + p
        lo, hi = min(i for i in range(len(tape)) if tape[i] or i == pos), max(i for i in range(len(tape)) if tape[i] or i == pos)
        inset = audit.member(pats, q, tape, pos)
        cur = None if inset else phi(q, tape, pos)
        lastd = None
        for i in range(steps):
            if inset:
                break
            a = T[q, tape[pos]]
            if a is None:
                break
            w, d, q2 = a
            front = tape[pos] == 0 and ((d == 1 and pos >= hi) or (d == -1 and pos <= lo))
            src = (q, tape[pos], audit.show(q, tape, pos))
            tape[pos] = w
            pos += d
            q = q2
            lo, hi = min(lo, pos), max(hi, pos)
            if pos < 3 or pos > len(tape) - 3:
                tape = [0] * pad + tape + [0] * pad
                pos += pad; lo += pad; hi += pad
            inset = audit.member(pats, q, tape, pos)
            if inset:
                break
            nxt = phi(q, tape, pos)
            a2 = T[q, tape[pos]]
            turn = a2 is not None and a2[1] != d
            need = turn or front
            verdict = 'fall' if nxt < cur else ('stay' if nxt == cur else 'RISE')
            kind = ('ABCD'[src[0]] + str(src[1]) + ('R' if d == 1 else 'L') + ('*' if need else ''))
            res[(kind, verdict)] += 1
            bad = verdict == 'RISE' or (need and verdict == 'stay')
            if bad and len(ex[(kind, verdict)]) < show:
                ex[(kind, verdict)].append('%s -> %s  %s -> %s' % (src[2], audit.show(q, tape, pos), cur, nxt))
            cur = nxt
    return res, ex


def report(res, ex):
    kinds = sorted({k for k, v in res})
    for k in kinds:
        row = {v: res[(k, v)] for v in ('fall', 'stay', 'RISE') if res[(k, v)]}
        flag = ''
        if row.get('RISE') or ('*' in k and row.get('stay')):
            flag = '  <--'
        print('  %-6s %s%s' % (k, row, flag))
    for key, l in ex.items():
        for e in l:
            print('   ', key, e)
