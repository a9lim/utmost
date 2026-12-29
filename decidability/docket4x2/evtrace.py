#!/usr/bin/env python3
"""evtrace: print a (4, 2) machine's run from a configuration, one line a step
or one line each time the run is in a given state.

  evtrace.py MACHINE 'C:0110[1]01' [--steps N] [--only STATES] [--every K]

The configuration is `S:cells` with the head's cell in brackets, blank outside.
"""
import sys, argparse

def parse(m):
    tm = {}
    parts = m.split('_')
    for q, p in enumerate(parts):
        for x in range(2):
            t = p[3 * x:3 * x + 3]
            if t[0] == '-' or t[2] == 'Z':
                tm[q, x] = None
            else:
                tm[q, x] = (int(t[0]), 1 if t[1] == 'R' else -1, ord(t[2]) - 65)
    return tm

def conf(s):
    q, cells = s.split(':')
    tape = {}
    pos = 0; head = 0; i = 0
    while i < len(cells):
        c = cells[i]
        if c == '[':
            head = pos; i += 1; continue
        if c == ']':
            i += 1; continue
        tape[pos] = int(c); pos += 1; i += 1
    return ord(q) - 65, tape, head

def show(q, tape, head, lo, hi):
    out = []
    for p in range(lo, hi + 1):
        c = str(tape.get(p, 0))
        out.append('[' + c + ']' if p == head else c)
    return 'ABCD'[q] + ':' + ''.join(out)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('machine'); ap.add_argument('conf')
    ap.add_argument('--steps', type=int, default=200)
    ap.add_argument('--only', default='')
    ap.add_argument('--every', type=int, default=1)
    ap.add_argument('--records', action='store_true', help='print only at new left or right records')
    a = ap.parse_args()
    tm = parse(a.machine)
    q, tape, head = conf(a.conf)
    lo = min(list(tape) + [head]); hi = max(list(tape) + [head])
    rlo, rhi = lo, hi
    for t in range(a.steps):
        rec = head < rlo or head > rhi
        rlo = min(rlo, head); rhi = max(rhi, head)
        if a.records and not rec:
            pass
        elif (not a.only or 'ABCD'[q] in a.only) and t % a.every == 0:
            print(f'{t:6d} {head - lo:4d} ' + show(q, tape, head, lo, hi))
        tr = tm[q, tape.get(head, 0)]
        if tr is None:
            print(f'{t:6d} HALT ' + show(q, tape, head, lo, hi)); return
        w, d, q2 = tr
        tape[head] = w; head += d; q = q2
        lo = min(lo, head); hi = max(hi, head)
    print('...')

main()
