#!/usr/bin/env python3
"""sim.py: simulate ---0LB_1RC1LC_1RD1LA_1LB0RD and print the tape at chosen events.

    sim.py 'C:1001001001000[0]' [--every right|D|all] [--max N]

Configurations are written as STATE:left[head]right (bbchallenge-style text, blanks beyond).
"""
import sys

M = '---0LB_1RC1LC_1RD1LA_1LB0RD'


def parse(m):
    tm = {}
    for q, p in enumerate(m.split('_')):
        for x in range(2):
            t = p[3 * x:3 * x + 3]
            tm[q, x] = None if t[0] == '-' else (int(t[0]), 1 if t[1] == 'R' else -1, ord(t[2]) - 65)
    return tm


def parse_cfg(s):
    q, rest = s.split(':')
    i = rest.index('[')
    j = rest.index(']')
    left = rest[:i]
    h = rest[i + 1:j]
    right = rest[j + 1:]
    cells = left + h + right
    tape = {k: int(c) for k, c in enumerate(cells) if c == '1'}
    return ord(q) - 65, tape, len(left)


def show(q, tape, head, lo=None, hi=None):
    ks = [k for k, v in tape.items() if v]
    lo = min(ks + [head]) if lo is None else lo
    hi = max(ks + [head]) if hi is None else hi
    s = ''
    for k in range(lo, hi + 1):
        c = str(tape.get(k, 0))
        s += f'[{c}]' if k == head else c
    return f'{chr(65 + q)}:{s}'


def run(tm, q, tape, head, maxsteps, cb=None):
    tape = dict(tape)
    hi = max([k for k, v in tape.items() if v] + [head])
    lo = min([k for k, v in tape.items() if v] + [head])
    for t in range(maxsteps):
        x = tape.get(head, 0)
        tr = tm[q, x]
        if cb:
            cb(t, q, tape, head, lo, hi)
        if tr is None:
            return 'halt', t + 1, q, tape, head
        w, d, q = tr
        tape[head] = w
        head += d
        hi = max(hi, head)
        lo = min(lo, head)
    return 'run', maxsteps, q, tape, head


if __name__ == '__main__':
    tm = parse(M)
    q, tape, head = parse_cfg(sys.argv[1])
    mode = 'right'
    mx = 100000
    args = sys.argv[2:]
    while args:
        a = args.pop(0)
        if a == '--every':
            mode = args.pop(0)
        elif a == '--max':
            mx = int(args.pop(0))
    st = {'hi': max([k for k, v in tape.items() if v] + [head])}

    def cb(t, q, tape, head, lo, hi):
        ks = [k for k, v in tape.items() if v]
        rf = all(k <= head for k in ks if tape[k]) and tape.get(head, 0) == 0
        if mode == 'all' or (mode == 'right' and rf) or (mode == 'D' and q == 3 and rf):
            print(t, show(q, tape, head, lo, hi))

    r = run(tm, q, tape, head, mx, cb)
    print(r[0], r[1], show(r[2], r[3], r[4]))
