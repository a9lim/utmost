#!/usr/bin/env python3
"""ctl.py SPEC SEED STEPS [T0]: a closed set as a union of patterns, by
generalizing the configurations of a run from SEED (state:tape with [head]).

Each half of a configuration (blanks trimmed) is written pre u^k suf with u a
primitive block of period 1..4 repeated most, pre and suf short; the
configurations are grouped by state, head symbol and the two shapes, and each
side's exponents k become u^m (u^g)* with m their least and g the gcd of
their differences. The union is then tested for closure on small instances
(closecheck's test), and leaks are fed back as configurations to generalize,
a few rounds. Prints the patterns, one per line."""
import sys, re, itertools, math
from collections import defaultdict


def parse(spec):
    T = {}
    for q, row in enumerate(spec.split('_')):
        for s in range(len(row) // 3):
            c = row[3 * s:3 * s + 3]
            T[(q, s)] = None if c[0] == '-' else (int(c[0]), -1 if c[1] == 'L' else 1, ord(c[2]) - 65)
    return T


def primitive(u):
    n = len(u)
    return all(u != u[k:] + u[:k] for k in range(1, n) if n % k == 0)


def shape(s, maxfix=3):
    """(pre, u, k, suf) with u^k the longest run of a primitive block of
    period <= 4 (k >= 2), else (s, '', 0, ''). Linear in len(s) per period:
    a run of period p is a stretch where s[i] == s[i + p]."""
    best = None
    n = len(s)
    for p in (1, 2, 3, 4):
        i = 0
        while i + p < n:
            if s[i] != s[i + p]:
                i += 1
                continue
            j = i
            while j + p < n and s[j] == s[j + p]:
                j += 1
            # s[i : j + p] has period p; length j + p - i
            length = j + p - i
            k = length // p
            if k >= 2:
                u = s[i:i + p]
                if primitive(u):
                    cand = (k * p, -p, -i, i, u, k)
                    if best is None or cand > best:
                        best = cand
            i = j + 1
    if best is None:
        return (s, '', 0, '')
    _, _, _, i, u, k = best
    return (s[:i], u, k, s[i + k * len(u):])


def run(T, cfg, steps, t0):
    st, rest = cfg.split(':')
    q = ord(st) - 65
    cells, head = [], 0
    for ch in rest:
        if ch == '[':
            head = len(cells)
        elif ch != ']':
            cells.append(int(ch))
    tape = {j - head: c for j, c in enumerate(cells)}
    pos = 0
    out = []
    for t in range(steps):
        if t >= t0:
            nz = [k for k, v in tape.items() if v] + [pos]
            lo, hi = min(nz), max(nz)
            L = ''.join(str(tape.get(i, 0)) for i in range(lo, pos)).lstrip('0')
            R = ''.join(str(tape.get(i, 0)) for i in range(pos + 1, hi + 1)).rstrip('0')
            out.append((q, tape.get(pos, 0), L, R))
        a = T[(q, tape.get(pos, 0))]
        if a is None:
            return out, True
        w, d, q2 = a
        tape[pos] = w
        pos += d
        q = q2
    return out, False


def side_re(pre, u, ks, suf, M):
    if not u:
        return re.escape(pre) if pre else ''
    ks = sorted(set(ks))
    m = ks[0]
    if len(ks) == 1:
        return pre + u * m + suf
    return pre + u * m + '(' + u * M + ')*' + suf


def generalize(configs, M=1):
    """Group by state, head and shapes, and by the exponents modulo M, so that
    a joint residue of the two sides (a parity of the whole bouncer) is kept."""
    groups = defaultdict(lambda: ([], []))
    for q, h, L, R in configs:
        sl, sr = shape(L), shape(R)
        key = (q, h, sl[0], sl[1], sl[3], sr[0], sr[1], sr[3], sl[2] % M if sl[1] else 0, sr[2] % M if sr[1] else 0)
        groups[key][0].append(sl[2])
        groups[key][1].append(sr[2])
    pats = set()
    for (q, h, lp, lu, ls, rp, ru, rs, _, _), (kl, kr) in groups.items():
        pats.add('%c:%s[%d]%s' % (65 + q, side_re(lp, lu, kl, ls, M), h, side_re(rp, ru, kr, rs, M)))
    return sorted(pats)


class Pats(list):
    """Compiled patterns, with an index by state and head symbol."""
    pass


def compile_pats(P):
    out = Pats()
    out.by = defaultdict(list)
    for p in P:
        st, rest = p.split(':')
        L, rest = rest.split('[')
        H, R = rest.split(']')
        e = (st, re.compile('0*(?:' + L + ')'), int(H), re.compile('(?:' + R + ')0*'))
        out.append(e)
        out.by[(ord(st) - 65, int(H))].append(e)
    return out


def member(C, q, L, h, R):
    for st, lr, hh, rr in C.by.get((q, h), ()):
        if lr.fullmatch(L) and rr.fullmatch(R):
            return True
    return False


def leaks(T, P, maxl=8):
    C = compile_pats(P)
    words = [''.join(w) for n in range(maxl + 1) for w in itertools.product('01', repeat=n)]
    bad, halts = [], []
    for st, lr, h, rr in C:
        q = ord(st) - 65
        Ls = [w for w in words if lr.fullmatch(w) and not w.startswith('0')]
        Rs = [w for w in words if rr.fullmatch(w) and not w.endswith('0')]
        for L in Ls:
            for R in Rs:
                a = T[(q, h)]
                if a is None:
                    halts.append((q, h, L, R))
                    continue
                w, d, q2 = a
                if d > 0:
                    L2, h2, R2 = L + str(w), (int(R[0]) if R else 0), R[1:]
                else:
                    R2, h2, L2 = str(w) + R, (int(L[-1]) if L else 0), L[:-1]
                L2, R2 = L2.lstrip('0'), R2.rstrip('0')
                if not member(C, q2, L2, h2, R2):
                    bad.append((q2, h2, L2, R2))
    return bad, halts


def build(spec, seed, steps, t0, mods=(1, 2, 3, 4, 6, 12), verbose=False):
    T = parse(spec)
    configs, halted = run(T, seed, steps, t0)
    if halted:
        return None, 'seed halts'
    last = None
    for M in mods:
        P = generalize(configs, M)
        bad, halts = leaks(T, P)
        if verbose:
            print('M', M, len(P), 'patterns', len(bad), 'leaks', len(halts), 'halts', file=sys.stderr)
        if not bad and not halts:
            return P, 'closed on small instances, M = %d' % M
        last = P
    return last, 'not closed at any M'


if __name__ == '__main__':
    spec, seed, steps = sys.argv[1], sys.argv[2], int(sys.argv[3])
    t0 = int(sys.argv[4]) if len(sys.argv) > 4 else steps // 2
    P, why = build(spec, seed, steps, t0, verbose=True)
    print('#', why, len(P) if P else 0)
    for p in P or []:
        print(p)


def seeds(spec, span=4, steps=4000):
    """Start configurations of at most `span` cells that do not halt within
    `steps` steps."""
    T = parse(spec)
    out = []
    for n in range(1, span + 1):
        for w in itertools.product('01', repeat=n):
            for h in range(n):
                for q in range(4):
                    cfg = '%c:%s[%s]%s' % (65 + q, ''.join(w[:h]), w[h], ''.join(w[h + 1:]))
                    _, halted = run(T, cfg, steps, steps)
                    if not halted:
                        out.append(cfg)
    return out


def build_many(spec, cfgs, steps, t0, mods=(1, 2, 3, 4, 6, 12), verbose=False):
    T = parse(spec)
    configs = []
    for c in cfgs:
        cf, halted = run(T, c, steps, t0)
        if not halted:
            configs += cf
    configs = list(set(configs))
    last = None
    for M in mods:
        P = generalize(configs, M)
        bad, halts = leaks(T, P)
        if verbose:
            print('M', M, len(P), 'patterns', len(bad), 'leaks', len(halts), 'halts', file=sys.stderr)
        if not bad and not halts:
            return P, 'closed on small instances, M = %d' % M
        last = P
    return last, 'not closed at any M'


def final(T, cfg, steps):
    """The configuration after `steps` steps, or None if the run halts."""
    out, halted = run(T, cfg, steps + 1, steps)
    return None if halted else out[-1]


def build_greedy(spec, span=5, steps=3000, cap=12, mods=(1, 2, 3, 4, 6, 12), verbose=False):
    """Seeds added one at a time: each time the first small start that
    neither halts nor ends in the set after `steps` steps."""
    T = parse(spec)
    starts = []
    for n in range(1, span + 1):
        for w in itertools.product('01', repeat=n):
            for h in range(n):
                for q in range(4):
                    starts.append('%c:%s[%s]%s' % (65 + q, ''.join(w[:h]), w[h], ''.join(w[h + 1:])))
    ends = {}
    for c in starts:
        ends[c] = final(T, c, steps)
    open_ = [c for c in starts if ends[c] is not None]
    chosen, configs, P = [], [], []
    while True:
        C = compile_pats(P) if P else []
        left = [c for c in open_ if not (C and member(C, ends[c][0], ends[c][2], ends[c][1], ends[c][3]))]
        if verbose:
            print('seeds', len(chosen), 'patterns', len(P), 'unsettled', len(left), file=sys.stderr)
        if not left:
            return P, 'settles every start up to span %d' % span, chosen
        if len(chosen) >= cap:
            return P, 'unsettled %d' % len(left), chosen
        c = left[0]
        chosen.append(c)
        cf, _ = run(T, c, steps, 0)
        configs = list(set(configs + cf))
        for M in mods:
            P2 = generalize(configs, M)
            bad, halts = leaks(T, P2)
            if not bad and not halts:
                P = P2
                break
        else:
            return P2, 'not closed after seed %s' % c, chosen


def refine_pats(spec, cfgs, steps=20000, M=1, keep_halting=True):
    """Patterns generalizing the runs from `cfgs` (halting or not), with no
    closure asked: they are for refining the side automata."""
    T = parse(spec)
    configs = []
    for c in cfgs:
        cf, halted = run(T, c, steps, 0)
        configs += cf
    return generalize(list(set(configs)), M)


def escapes(spec, P, n=200, width=16, steps=20000, seed=1):
    """Random starts (width cells, head in the middle, any state) that within
    `steps` steps neither halt nor enter the union of P."""
    import random
    rnd = random.Random(seed)
    T = parse(spec)
    C = compile_pats(P)
    out = []
    for _ in range(n):
        w = ''.join(rnd.choice('01') for _ in range(width))
        h = width // 2
        cfg = '%c:%s[%s]%s' % (65 + rnd.randrange(4), w[:h], w[h], w[h + 1:])
        cf, halted = run(T, cfg, steps, 0)
        if halted:
            continue
        if any(member(C, q, L, hh, R) for q, hh, L, R in cf):
            continue
        out.append(cfg)
    return out


def entry_times(spec, P, n=300, width=14, steps=20000, seed=1):
    import random
    rnd = random.Random(seed)
    T = parse(spec)
    C = compile_pats(P)
    out = []
    for _ in range(n):
        w = ''.join(rnd.choice('01') for _ in range(width))
        h = rnd.randrange(width)
        cfg = '%c:%s[%s]%s' % (65 + rnd.randrange(4), w[:h], w[h], w[h + 1:])
        cf, halted = run(T, cfg, steps, 0)
        t = next((i for i, (q, hh, L, R) in enumerate(cf) if member(C, q, L, hh, R)), None)
        out.append((t if t is not None else (len(cf) if halted else -1), 'enter' if t is not None else ('halt' if halted else 'none'), cfg))
    return sorted(out, reverse=True)
