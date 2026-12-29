#!/usr/bin/env python3
"""gsides.py LEFT RIGHT: side automata that see the run next to the head and what is before it
(4x2-guess.md), for `UTMOST_RANK_SIDES`.

Each side is `y,p,w`: the automaton reads a half-tape from its far end and knows the length of
the run of `y`s next to the head (exactly below p, then mod p) and the w cells before that run
(the boundary of the clean stretch, however far from the head), or that the far part is blank.
`-` for a side gives the one-state automaton. Prints one line `kl kr dl dr`.
"""
import sys


def side(spec, n=2):
    if spec == '-':
        return 1, [0] * n
    y, p, w = (int(v) for v in spec.split(','))
    start = ('B' * w, 0, False)  # (window before the run, run length state, seen)
    idx = {start: 0}
    order = [start]
    d = []
    i = 0
    while i < len(order):
        pre, r, seen = order[i]
        for x in range(n):
            if not seen and x == 0:
                nxt = (pre, r, False)
            elif x == y:
                r2 = r + 1
                rs = r2 if r2 < p else p + (r2 - p) % p
                nxt = (pre, rs, True)
            else:
                # the run (or what is known of it: at most w cells) shifts into the window
                run = str(y) * min(r if r < p else w, w)
                nxt = ((pre + run + str(x))[-w:] if w else '', 0, True)
            if nxt not in idx:
                idx[nxt] = len(order)
                order.append(nxt)
            d.append(idx[nxt])
        i += 1
    return len(order), d


def main():
    kl, dl = side(sys.argv[1])
    kr, dr = side(sys.argv[2])
    print('%d\t%d\t%s\t%s' % (kl, kr, ','.join(map(str, dl)), ','.join(map(str, dr))))


if __name__ == '__main__':
    main()
