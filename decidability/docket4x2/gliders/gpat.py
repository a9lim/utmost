#!/usr/bin/env python3
"""gpat.py SPEC K P SEED...: closed-set patterns for left-moving gliders.

Each SEED (tr.py syntax, e.g. 'C:[0]000001110111011011') is run until its window
repeats (gtest.py's test) twice; over the second period [t1, t2) let m be the farthest
cell the head visits. From t1 on the head never passes m (each later period is the same
shifted left), so for every t in [t1, t2) the configuration with everything right of m
replaced by `.*` is a pattern, and the union over the period is closed: the step out of
t2 - 1 lands in t1's pattern shifted. Blanks lie left of the glider (a left visit's tail
is the whole left half-tape).

Runs of `1` of length r >= K are written 1^(K + (r - K) mod P)(1^P)* (K = 0: no
generalization; BLOCKS='10:5:1,1:8:2,0:8:2' in the environment gives several blocks
u:k:p, cut greedily by longest run), so one long seed stands for the family whose inner blocks vary; the
union with literal seeds for the short members is then checked by `utmost rank --closed`.
Prints the patterns, one a line."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tr import parse, parse_cfg


def gen(s, K, P, blocks=None):
    """Cut s greedily into maximal runs of the blocks; a run of r >= k copies of block u
    (blocks: list of (u, k, p)) becomes u^(k + (r - k) mod p)(u^p)*. With blocks None,
    the blocks are [('1', K, P)] (K = 0: no generalization)."""
    if blocks is None:
        blocks = [('1', K, P)] if K > 0 else []
    out = []
    i = 0
    while i < len(s):
        best = None
        for (u, k, pp) in blocks:
            r = 0
            while s.startswith(u, i + r * len(u)):
                r += 1
            if r >= k and (best is None or r * len(u) > best[3] * len(best[0])):
                best = (u, k, pp, r)
        if best:
            u, k, pp, r = best
            out.append(u * (k + (r - k) % pp) + '(' + u * pp + ')*')
            i += r * len(u)
        else:
            out.append(s[i]); i += 1
    return ''.join(out)


def period(spec, cfg, maxsteps=2000000):
    """Return (t1, t2, states/tapes/heads over [t1, t2), m) for the second period found."""
    tm = parse(spec)
    q, tape, head = parse_cfg(cfg)
    hi0 = max(tape); lo = min(tape)
    pos = [head]; hist = [(q, dict(tape), head)]
    recs = []; found = 0
    for t in range(maxsteps):
        tr = tm[q, tape.get(head, 0)]
        if tr is None:
            raise SystemExit('seed %s halts at %d' % (cfg, t))
        w, d, q = tr
        tape[head] = w; head += d
        pos.append(head); hist.append((q, dict(tape), head))
        if head > hi0:
            raise SystemExit('seed %s returns at %d' % (cfg, t + 1))
        if head < lo:
            lo = head; T = t + 1
            for (t0, h0, q0, tp0) in reversed(recs):
                if q0 != q:
                    continue
                R = max(pos[t0:T + 1])
                if all(tp0.get(h0 + i, 0) == tape.get(head + i, 0) for i in range(R - h0 + 1)):
                    found += 1
                    if found == 2:
                        return t0, T, hist[t0:T], R
                    break
            recs.append((T, head, q, dict(tape)))
            if len(recs) > 60:
                recs.pop(0)
    raise SystemExit('seed %s: no period' % cfg)


def patterns(spec, cfg, K, P, blocks=None):
    t1, t2, hs, m = period(spec, cfg)
    out = []
    for (q, tape, h) in hs:
        nz = [c for c, v in tape.items() if v and c < h]
        lo = min(nz) if nz else h
        L = ''.join(str(tape.get(c, 0)) for c in range(lo, h))
        R = ''.join(str(tape.get(c, 0)) for c in range(h + 1, m + 1))
        out.append('%s:%s[%d]%s.*' % (chr(65 + q), gen(L, K, P, blocks), tape.get(h, 0), gen(R, K, P, blocks)))
    return out


if __name__ == '__main__':
    spec, K, P = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    blocks = None
    import os as _os
    if _os.environ.get('BLOCKS'):
        # BLOCKS='10:5:1,1:8:2,0:8:2'
        blocks = [(u, int(k), int(pp)) for u, k, pp in (b.split(':') for b in _os.environ['BLOCKS'].split(','))]
    seen = set()
    for cfg in sys.argv[4:]:
        for p in patterns(spec, cfg, K, P, blocks):
            if p not in seen:
                seen.add(p); print(p)
