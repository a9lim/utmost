"""A carry bit through growing garbage in V37b (reversible.md section 6).

Full queue, letter level, true spill (no cyclic shortcut): the queue is
[X_b][G][R] on a cycle, X_0 and X_1 a writer pair, G garbage grown from a
seed, R a probe.  Every letter carries the tag of the segment it descends
from.  Each pass records the phase at which the first group of R's lineage
is read.  Both runs must survive, and their R-phases should differ by 0 or
step each pass.

    python3 v37b_wire.py QS E X0 X1 GSEED GPASSES R PASSES
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import v37b_coset as V  # noqa: E402


def letters(spec):
    return [0 if c == 's' else 1 for c in spec]


def run(qs, segs, start, passes, cap=400000):
    """segs: list of (tag, letters).  Returns list of per-pass dict tag -> phase
    of its first group, or ('halt', pass)."""
    P = len(qs)
    q = [(x, tag) for tag, w in segs for x in w]
    ptr = start
    log = []
    for g in range(passes):
        # count the groups now in the queue
        ngroups = sum(1 for x, _ in q if x == 1)
        out = []
        firsts = {}
        a = 0
        i = 0
        done = 0
        while done < ngroups:
            x, tag = q[i]
            i += 1
            if x == 0:
                a += 1
                continue
            e = qs[ptr % P]
            if tag not in firsts:
                firsts[tag] = ptr % P
            if a > e:
                return log, ('halt', g, tag)
            out += [(1, tag)] * (e - a) + [(0, tag)]
            a = 0
            ptr += 1
            done += 1
        q = [(0, t) for t in [None] * 0] + q[i:] + out
        if len(q) > cap:
            return log, ('cap', g)
        log.append(firsts)
    return log, ('ok', passes)


if __name__ == '__main__':
    qs = [int(c) for c in sys.argv[1].split(',')]
    E = [int(c) for c in sys.argv[2].split(',')]
    X0, X1, gseed = sys.argv[3], sys.argv[4], sys.argv[5]
    gp = int(sys.argv[6])
    R = sys.argv[7]
    passes = int(sys.argv[8])
    G = tuple(letters(gseed))
    for _ in range(gp):
        G = V.emission(G, qs, E[0])
    P = len(qs)
    for b, X in enumerate((X0, X1)):
        xs = letters(X)
        nx = sum(xs)
        start = (E[0] - nx) % P  # G's first group read at E[0]
        log, end = run(qs, [('X', xs), ('G', list(G)), ('R', letters(R))], start, passes)
        print('b', b, 'X', X, 'end', end)
        print('   R phase per pass', [f.get('R') for f in log])
        print('   G phase per pass', [f.get('G') for f in log])
