"""One run, printed each time the head leaves the cells visited so far.

    spans.py SPEC CONFIG MAXSTEPS [LIMIT]
    spans.py --block SPEC STATE N

The first form prints the step and the tape (runs of six or more equal
symbols as `s^k`) whenever the visited span grows, at most LIMIT times.

The second starts in STATE on the blank just right of a block of `n` ones,
for each `n` up to N, and reports whether the run halts or comes back to the
same shape with a longer block: the check of the rule quoted in
`../targets/4x2-structure.md` for `---0LB_1RB0RC_1LD1RC_1RC0LA`.
"""
import re
import sys

from tm import parse


def start(cfg):
    st, rest = cfg.split(':')
    tape, pos, head, i = {}, 0, None, 0
    while i < len(rest):
        if rest[i] == '[':
            head, tape[pos] = pos, int(rest[i + 1])
            i += 3
        else:
            tape[pos] = int(rest[i])
            i += 1
        pos += 1
    return ord(st) - 65, tape, head


def show(q, tape, h):
    cells = [k for k, v in tape.items() if v] + [h]
    out = []
    for k in range(min(cells), max(cells) + 1):
        c = str(tape.get(k, 0))
        out.append('[' + c + ']' if k == h else c)
    text = re.sub(r'(0{6,}|1{6,})',
                  lambda m: '%s^%d ' % (m.group(0)[0], len(m.group(0))), ''.join(out))
    return '%c: %s' % (65 + q, text)


def spans(spec, cfg, maxsteps, limit):
    T = parse(spec)
    q, tape, h = start(cfg)
    lo, hi, shown = min(tape), max(tape), 0
    for t in range(maxsteps):
        a = T[(q, tape.get(h, 0))]
        if a is None:
            print('HALT at step %d: %s' % (t, show(q, tape, h)))
            return
        tape[h], h, q = a[0], h + a[1], a[2]
        if (h < lo or h > hi) and shown < limit:
            shown += 1
            print('%9d %s' % (t + 1, show(q, tape, h)))
        lo, hi = min(lo, h), max(hi, h)
    print('no halt in %d steps; span %d' % (maxsteps, hi - lo + 1))


def block(spec, state, n, cap=10 ** 7):
    """From STATE on the blank right of 1^n: ('halt', steps) or ('block', n')."""
    T = parse(spec)
    tape, h, q = {i: 1 for i in range(n)}, n, state
    for t in range(cap):
        a = T[(q, tape.get(h, 0))]
        if a is None:
            return 'halt', t
        tape[h], h, q = a[0], h + a[1], a[2]
        if q == state and tape.get(h, 0) == 0:
            ones = [k for k, v in tape.items() if v]
            if ones and max(ones) == h - 1 and len(ones) == max(ones) - min(ones) + 1:
                return 'block', len(ones)
    return 'cap', cap


if __name__ == '__main__':
    if sys.argv[1] == '--block':
        for n in range(1, int(sys.argv[4]) + 1):
            print(n, *block(sys.argv[2], ord(sys.argv[3]) - 65, n))
    else:
        spans(sys.argv[1], sys.argv[2], int(sys.argv[3]),
              int(sys.argv[4]) if len(sys.argv) > 4 else 60)
