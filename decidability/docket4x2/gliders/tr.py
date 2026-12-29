#!/usr/bin/env python3
"""tr.py SPEC CONFIG STEPS [EVERY]: trace a machine from a pattern-style config.

CONFIG is like `A:1101[0]011` (state, cells, head in brackets). Prints the
configuration every EVERY steps (default 1), trimmed to the visited span.
"""
import sys


def parse(m):
    tm = {}
    for q, p in enumerate(m.split('_')):
        for x in range(2):
            t = p[3 * x:3 * x + 3]
            tm[q, x] = None if (t[0] == '-' or t[2] == 'Z') else (int(t[0]), 1 if t[1] == 'R' else -1, ord(t[2]) - 65)
    return tm


def parse_cfg(c):
    q, s = c.split(':')
    q = ord(q) - 65
    tape = {}
    i = 0
    head = None
    pos = 0
    while i < len(s):
        if s[i] == '[':
            head = pos
            tape[pos] = int(s[i + 1]); pos += 1; i += 3
        else:
            tape[pos] = int(s[i]); pos += 1; i += 1
    return q, tape, head


def show(q, tape, head, lo, hi):
    out = []
    for p in range(lo, hi + 1):
        c = str(tape.get(p, 0))
        out.append('[' + c + ']' if p == head else c)
    return chr(65 + q) + ':' + ''.join(out)


def main():
    tm = parse(sys.argv[1])
    q, tape, head = parse_cfg(sys.argv[2])
    steps = int(sys.argv[3])
    every = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    lo = min(tape); hi = max(tape)
    hist = []
    for t in range(steps + 1):
        lo = min(lo, head); hi = max(hi, head)
        hist.append((t, q, dict(tape), head))
        if t == steps:
            break
        tr = tm[q, tape.get(head, 0)]
        if tr is None:
            hist.append((t + 1, None, dict(tape), head))
            break
        w, d, q = tr
        tape[head] = w
        head += d
    for (t, q, tp, h) in hist:
        if t % every == 0 or q is None:
            if q is None:
                print(t, 'HALT')
            else:
                print('%6d %4d %s' % (t, h, show(q, tp, h, lo, hi)))


if __name__ == "__main__":
    main()
