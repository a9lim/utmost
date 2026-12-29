#!/usr/bin/env python3
"""evtc: closed sets with free far ends, from a machine's translated cyclers.

    evtc.py MACHINE [--runs N] [--span L] [--steps S]      print the patterns

A translated cycler found at two records `t1 < t2` beyond the input in the same
state (right records, say), with `m` the lowest cell visited between them and
the cells `[m, p1]` at `t1` equal to `[m + d, p2]` at `t2`, reads nothing left
of `m` from `t1` on. So for each `t` in `[t1, t2)` the configuration at `t` with
everything left of `m` replaced by an arbitrary word is a pattern

    Q:.*c(m)...c(h-1)[c(h)]c(h+1)...c(hi)

(`hi` the highest cell visited by `t`, blank beyond), and the union over the
period is closed under the machine: each step keeps the free part, and the step
out of `t2 - 1` lands in the pattern of `t1` shifted by `d`, the cells
`[m, m + d)` absorbed into `.*`. Left records give the mirror. A cycler (a
configuration seen again) gives its orbit with both far ends free.

The script runs the machine from random configurations (and the blank tape in
each state), collects these patterns, drops any that another contains (same
state, head and near side, free side a longer word), and prints the rest, one
a line, for `utmost rank MACHINE --closed P ...` (`src/pattern.rs` syntax).
4x2-everywhere.md, section 3.
"""
import random
import sys


def parse(m):
    tm = {}
    for q, p in enumerate(m.split('_')):
        for x in range(2):
            t = p[3 * x:3 * x + 3]
            tm[q, x] = None if (t[0] == '-' or t[2] == 'Z') else (int(t[0]), 1 if t[1] == 'R' else -1, ord(t[2]) - 65)
    return tm


def run(tm, q, tape, head, steps):
    """Simulate; return ('halt', t) or ('tc', side, t1, t2, m) or ('cyc', t1, t2) or ('unres',)."""
    tape = dict(tape)
    lo0 = min(list(tape) + [head]); hi0 = max(list(tape) + [head])
    maxp, minp = hi0, lo0
    hist = [head]
    recR = {}  # state -> list of (t, p, snapshot dict of cells)
    recL = {}
    seen = {}
    for t in range(steps):
        x = tape.get(head, 0)
        tr = tm[q, x]
        if tr is None:
            return ('halt', t + 1)
        w, d, q = tr
        tape[head] = w
        head += d
        T = t + 1
        hist.append(head)
        if head > maxp:
            maxp = head
            lst = recR.setdefault(q, [])
            mm = head
            k = len(lst) - 1
            tt = T
            while k >= 0 and len(lst) - k <= 16:
                t1, p1, snap = lst[k]
                while tt >= t1:
                    mm = min(mm, hist[tt]); tt -= 1
                dd = head - p1
                if all(snap.get(c, 0) == tape.get(c + dd, 0) for c in range(mm, p1 + 1)):
                    return ('tc', 'R', t1, T, mm)
                k -= 1
            lst.append((T, head, {c: v for c, v in tape.items() if c <= head}))
        if head < minp:
            minp = head
            lst = recL.setdefault(q, [])
            mm = head
            k = len(lst) - 1
            tt = T
            while k >= 0 and len(lst) - k <= 16:
                t1, p1, snap = lst[k]
                while tt >= t1:
                    mm = max(mm, hist[tt]); tt -= 1
                dd = p1 - head
                if all(snap.get(c, 0) == tape.get(c - dd, 0) for c in range(p1, mm + 1)):
                    return ('tc', 'L', t1, T, mm)
                k -= 1
            lst.append((T, head, {c: v for c, v in tape.items() if c >= head}))
        if T < 4096 and maxp - minp < 64:
            key = (q, head, tuple(tape.get(c, 0) for c in range(minp, maxp + 1)), minp, maxp)
            if key in seen:
                return ('cyc', seen[key], T)
            seen[key] = T
    return ('unres',)


def patterns(tm, q0, tape0, head0, res):
    """Replay to t2 and write the period's patterns."""
    kind = res[0]
    if kind == 'tc':
        _, side, t1, t2, m = res
    else:
        _, t1, t2 = res
    tape = dict(tape0); head = head0; q = q0
    lo = min(list(tape) + [head]); hi = max(list(tape) + [head])
    out = []
    for t in range(t2):
        if t >= t1:
            if kind == 'tc' and side == 'R':
                cells = [tape.get(c, 0) for c in range(m, hi + 1)]
                i = head - m
                out.append('%s:.*%s[%d]%s' % ('ABCD'[q], ''.join(map(str, cells[:i])), cells[i],
                                              ''.join(map(str, cells[i + 1:]))))
            elif kind == 'tc':
                cells = [tape.get(c, 0) for c in range(lo, m + 1)]
                i = head - lo
                out.append('%s:%s[%d]%s.*' % ('ABCD'[q], ''.join(map(str, cells[:i])), cells[i],
                                              ''.join(map(str, cells[i + 1:]))))
            else:
                out.append((q, head, dict(tape)))
        x = tape.get(head, 0)
        w, d, q = tm[q, x]
        tape[head] = w; head += d
        lo = min(lo, head); hi = max(hi, head)
    if kind == 'cyc':
        # the orbit, over the cells it visits, both far ends free
        a = min(h for _, h, _ in out); b = max(h for _, h, _ in out)
        res2 = []
        for q, h, tp in out:
            cells = [tp.get(c, 0) for c in range(a, b + 1)]
            i = h - a
            res2.append('%s:.*%s[%d]%s.*' % ('ABCD'[q], ''.join(map(str, cells[:i])), cells[i],
                                             ''.join(map(str, cells[i + 1:]))))
        out = res2
    return out


def norm(p):
    q, rest = p.split(':', 1)
    left, rest = rest.split('[', 1)
    head, right = rest.split(']', 1)
    lf, rf = left.startswith('.*'), right.endswith('.*')
    return q, head, lf, left[2:] if lf else left, rf, right[:-2] if rf else right


def contains(a, b):
    """Whether pattern a contains pattern b (both of the shapes written here)."""
    qa, ha, lfa, ua, rfa, va = norm(a)
    qb, hb, lfb, ub, rfb, vb = norm(b)
    if qa != qb or ha != hb:
        return False
    if lfa:
        okL = (ub if lfb else ub.rjust(len(ua), '0')).endswith(ua)
    else:
        okL = not lfb and ua.lstrip('0') == ub.lstrip('0')
    if rfa:
        okR = (vb if rfb else vb.ljust(len(va), '0')).startswith(va)
    else:
        okR = not rfb and va.rstrip('0') == vb.rstrip('0')
    return okL and okR


def collect(spec, runs=400, span=10, steps=20000, seed=1):
    tm = parse(spec)
    rnd = random.Random(seed)
    pats = set()
    starts = [(q, {}, 0) for q in range(4)]
    for _ in range(runs):
        L = rnd.randint(1, span)
        tape = {i: rnd.randint(0, 1) for i in range(L)}
        starts.append((rnd.randrange(4), tape, rnd.randrange(L)))
    for q, tape, head in starts:
        res = run(tm, q, tape, head, steps)
        if res[0] in ('tc', 'cyc'):
            for p in patterns(tm, q, tape, head, res):
                pats.add(p)
    pats = sorted(pats, key=len)
    keep = []
    for p in pats:
        if not any(contains(k, p) for k in keep):
            keep.append(p)
    return keep


if __name__ == '__main__':
    a = sys.argv[1:]
    if not a:
        sys.exit(__doc__)
    spec = a[0]
    opts = dict(runs=400, span=10, steps=20000)
    i = 1
    while i < len(a):
        opts[a[i][2:]] = int(a[i + 1]); i += 2
    for p in collect(spec, **opts):
        print(p)
