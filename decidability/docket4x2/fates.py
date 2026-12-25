#!/usr/bin/env python3
"""Where the non-halting starts of a machine end up.

    fates.py SPEC SPAN [STEPS]

Runs every start configuration of the span for STEPS steps (default 4000).
For each one that has not halted, records the direction the support grew in
over the second half of the run (left, right, both, none) and the tape near
the growing end at the last step, with runs written as powers. Prints the
shapes by count: the families a closed set has to contain.
"""
import re
import sys
from collections import Counter

sys.path.insert(0, __file__.rsplit('/', 1)[0])
import tm


def squeeze(word):
    word = re.sub(r'([01]{2,4}?)\1{3,}', lambda m: '(%s)^k' % m.group(1), word)
    return re.sub(r'([01])\1{3,}', lambda m: '%s^k' % m.group(1), word)


def main():
    spec, span = sys.argv[1], int(sys.argv[2])
    cap = int(sys.argv[3]) if len(sys.argv) > 3 else 4000
    T = tm.parse(spec)
    m = len(spec.split('_'))
    shapes = Counter()
    example = {}
    total = 0
    for cfg in tm.starts(m, span):
        total += 1
        q, tape, pos = cfg
        tape = dict(tape)
        lo = hi = pos
        mid = None
        halted = False
        for t in range(cap):
            a = T[(q, tape.get(pos, 0))]
            if a is None:
                halted = True
                break
            if a[0]:
                tape[pos] = a[0]
            else:
                tape.pop(pos, None)
            pos += a[1]
            q = a[2]
            lo, hi = min(lo, pos), max(hi, pos)
            if t == cap // 2:
                mid = (lo, hi)
        if halted:
            continue
        grow = ('L' if lo < mid[0] else '') + ('R' if hi > mid[1] else '') or 'none'
        nz = [k for k, v in tape.items() if v] or [pos]
        a, b = min(nz + [pos]), max(nz + [pos])
        word = ''.join('[%d]' % tape.get(i, 0) if i == pos else str(tape.get(i, 0)) for i in range(a, b + 1))
        key = (grow, chr(65 + q) + ':' + squeeze(word))
        shapes[key] += 1
        example.setdefault(key, tm.fmt(*cfg))
    print('%d starts of span %d, %d not halted after %d steps' % (total, span, sum(shapes.values()), cap))
    for (grow, shape), k in shapes.most_common(40):
        print('%6d  %-5s %s   e.g. from %s' % (k, grow, shape, example[(grow, shape)]))


if __name__ == '__main__':
    main()
