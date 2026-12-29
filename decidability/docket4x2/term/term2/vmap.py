#!/usr/bin/env python3
"""vmap.py MACHINE SIDE STATE CTX L [STEPS]: visit-to-visit map at one frontier.

SIDE R: head on a blank at the right end (blanks beyond), word to its left, nearest first.
SIDE L: mirrored. CTX: the cells next to the head the exemption requires (nearest first),
e.g. '1' for B:.*1[0]. Enumerates every word CTX+u, |u| <= L (u's far end nonblank or empty),
runs to the next visit at the same frontier (same pattern), a halt, or STEPS.
Prints: word -> next word (or HALT/OUT), steps, nearest first.
"""
import sys
from itertools import product

def parse(spec):
    tm = {}
    for q, part in enumerate(spec.split('_')):
        for s in range(2):
            t = part[3*s:3*s+3]
            if t in ('---', '1Z0', '0Z0') or t[2] == 'Z' or t == '---':
                tm[q, s] = None
            else:
                tm[q, s] = (int(t[0]), 1 if t[1] == 'R' else -1, ord(t[2]) - 65)
    return tm

def run_visit(tm, side, q0, ctx, word, steps):
    # tape: dict pos->sym; head at 0; word occupies -1,-2,... (side R)
    sgn = -1 if side == 'R' else 1
    tape = {}
    for i, c in enumerate(word):
        tape[sgn*(i+1)] = int(c)
    q, pos = q0, 0
    for t in range(1, steps+1):
        x = tape.get(pos, 0)
        tr = tm[q, x]
        if tr is None:
            return 'HALT', t
        w, d, q = tr
        tape[pos] = w
        pos += d
        # visit: state q0, head at the frontier (no nonblank beyond pos on the far side), ctx matches
        if q == q0 and tape.get(pos, 0) == 0:
            if not any(v and (p - pos) * sgn < 0 for p, v in tape.items()):
                ok = all(tape.get(pos + sgn*(i+1), 0) == int(c) for i, c in enumerate(ctx))
                if ok:
                    cells = [p for p, v in tape.items() if v and (p - pos) * sgn > 0]
                    if not cells:
                        return '', t
                    far = max((p - pos) * sgn for p in cells)
                    return ''.join(str(tape.get(pos + sgn*k, 0)) for k in range(1, far+1)), t
    return 'OUT', steps

def main():
    spec, side, st, ctx, L = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4], int(sys.argv[5])
    steps = int(sys.argv[6]) if len(sys.argv) > 6 else 10000
    tm = parse(spec)
    q0 = ord(st) - 65
    for n in range(0, L+1):
        for u in product('01', repeat=n):
            u = ''.join(u)
            if n and u[-1] == '0':
                continue
            w = ctx + u
            r, t = run_visit(tm, side, q0, ctx, w, steps)
            print(w, '->', r, t)

if __name__ == '__main__':
    main()
