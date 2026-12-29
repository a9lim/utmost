#!/usr/bin/env python3
"""sweeps.py SPEC CONFIG STEPS [PER_LINE]: the head's turning points, compactly.

Prints the cell of every turn (the head reverses there) as `pos` or, at a
record (beyond every cell seen), `pos*`, PER_LINE (default 20) a line, with
the step of the line's first turn, then the outcome. A bouncer shows sweeps
that grow to both records; a crawler a narrow zigzag that drifts; a counter
returns to one end with records at doubling times.
"""
import sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from tr import parse, parse_cfg


def main():
    spec, cfg, cap = sys.argv[1], sys.argv[2], int(sys.argv[3])
    per = int(sys.argv[4]) if len(sys.argv) > 4 else 20
    T = parse(spec)
    q, tape, pos = parse_cfg(cfg)
    lo = min(list(tape) + [pos]); hi = max(list(tape) + [pos])
    d0 = None
    line = []; first = None
    out = 'cap'
    for t in range(cap):
        a = T[q, tape.get(pos, 0)]
        if a is None:
            out = 'halt at %d, head %d, span %d..%d' % (t + 1, pos, lo, hi)
            break
        w, d, q = a
        if d0 is not None and d != d0:
            rec = pos <= lo or pos >= hi
            line.append('%d%s' % (pos, '*' if rec else ''))
            if first is None:
                first = t
            if len(line) == per:
                print('%7d: %s' % (first, ' '.join(line)))
                line = []; first = None
        d0 = d
        tape[pos] = w
        pos += d
        lo = min(lo, pos); hi = max(hi, pos)
    if line:
        print('%7d: %s' % (first, ' '.join(line)))
    print(out)


if __name__ == '__main__':
    main()
