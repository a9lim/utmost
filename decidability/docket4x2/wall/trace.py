#!/usr/bin/env python3
"""trace.py: print an excursion beyond the wall step by step (or by turns).

    trace.py MACHINE SIDE STATE WORD [-turns] [-N STEPS]

SIDE L reflects first. The wall is cell 0 ('|'); WORD sits at cells 1.., blank beyond.
With -turns only the configurations where the head changes direction are printed.
"""
import sys, os
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'steppot2'))
import ret, region

def show(tape, pos, q, hi):
    s = ''
    for i in range(1, hi + 1):
        c = str(tape.get(i, 0))
        s += ('[' + c + ']') if i == pos else (' ' + c + ' ')
    return 'ABCD'[q] + ' ' + ('[|]' if pos == 0 else ' | ') + s

def main():
    a = sys.argv[1:]; m = a.pop(0); side = a.pop(0); q = ord(a.pop(0)) - 65; w = a.pop(0)
    turns = '-turns' in a; N = 2000
    if '-N' in a: N = int(a[a.index('-N') + 1])
    if side == 'L': m = ret.reflect_machine(m)
    T = region.parse(m)
    tape = {i + 1: int(c) for i, c in enumerate(w) if w != '-'}
    pos = 1; hi = len(w) + 2; lastd = None
    print(m)
    print(show(tape, pos, q, hi))
    for t in range(N):
        tr = T[q, tape.get(pos, 0)]
        if tr is None:
            print('halt'); return
        wr, d, q = tr
        tape[pos] = wr; pos += d; hi = max(hi, pos + 1)
        if not turns or (lastd is not None and d != lastd) or pos == 0:
            print(show(tape, pos, q, hi), t + 1)
        lastd = d
        if pos == 0:
            return

main()
