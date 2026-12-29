#!/usr/bin/env python3
"""gtest.py SPEC CONFIG [PERIODS]: is CONFIG (tr.py syntax; blanks left of the given cells and
right of them) a left-moving glider? At each record (the head first on a new leftmost cell) it
compares with the earlier records in the same state: if the cells from the front to the farthest
cell read since that record agree (shifted), that is a period. Prints the periods found
(cells, steps, reach behind the front), or how the run ended (halt / return past the right end)."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tr import parse, parse_cfg


def run(spec, cfg, periods=3, maxsteps=400000):
    tm = parse(spec)
    q, tape, head = parse_cfg(cfg)
    hi0 = max(tape)
    lo = min(tape)
    pos = [head]
    recs = []
    out = []
    for t in range(maxsteps):
        tr = tm[q, tape.get(head, 0)]
        if tr is None:
            return 'halt', t + 1, out
        w, d, q = tr
        tape[head] = w
        head += d
        pos.append(head)
        if head > hi0:
            return 'return', t + 1, out
        if head < lo:
            lo = head
            T = t + 1
            for (t0, h0, q0, tp0) in reversed(recs):
                if q0 != q:
                    continue
                R = max(pos[t0:T + 1])
                if all(tp0.get(h0 + i, 0) == tape.get(head + i, 0) for i in range(R - h0 + 1)):
                    out.append((h0 - head, T - t0, R - h0))
                    break
            if len(out) >= periods:
                return 'glider', T, out
            recs.append((T, head, q, dict(tape)))
            if len(recs) > 60:
                recs.pop(0)
    return 'fuel', maxsteps, out


if __name__ == '__main__':
    spec, cfg = sys.argv[1], sys.argv[2]
    P = int(sys.argv[3]) if len(sys.argv) > 3 else 3
    print(*run(spec, cfg, P))
