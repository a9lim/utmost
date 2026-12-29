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
    if spec.startswith('blk'):
        _, u, p, w = spec.split(',')
        return block_side(u, int(p), int(w), n=n)
    if spec.startswith('alt'):
        return alt_side(*(int(v) for v in spec.split(',')[1:]), n=n)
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


def alt_side(p, w, n=2):
    """The alternating stretch next to the head: its length (exactly below p, then mod p, at
    least 1 once anything is seen), the symbol nearest the head, and the w cells before the
    stretch (the wall, `B` for blank)."""
    start = ('B' * w, 0, None)
    idx = {start: 0}
    order = [start]
    d = []
    i = 0
    while i < len(order):
        pre, r, last = order[i]
        for x in range(n):
            if last is None and x == 0:
                nxt = start
            elif last is None:
                nxt = (pre, 1, x)
            elif x != last:
                r2 = r + 1
                nxt = (pre, r2 if r2 < p else p + (r2 - p) % p, x)
            else:
                # the stretch ends: the wall is its last cells before x
                k = min(r if r < p else w, w)
                tail = ''.join(str(last ^ (j % 2)) for j in range(k))[::-1]
                nxt = ((pre + tail)[-w:] if w else '', 1, x)
            if nxt not in idx:
                idx[nxt] = len(order)
                order.append(nxt)
            d.append(idx[nxt])
        i += 1
    return len(order), d


def block_side(u, p, w, n=2):
    """The stretch next to the head that is a factor of u u u ...: the set of phases of u it is
    consistent with (the subset construction of the automaton that guesses the phase), its
    length (exactly below p, then mod p), and the w cells before it (`B` for blank). Read from
    the far end, a cell that no phase allows ends the stretch, and a new one starts at it."""
    L = len(u)
    allp = frozenset(range(L))
    start = ('B' * w, 0, None, '')  # (window, run length state, phases, last w cells of run)
    idx = {start: 0}
    order = [start]
    d = []
    i = 0
    def adv(ph, x):
        return frozenset((o + 1) % L for o in ph if int(u[o]) == x)
    while i < len(order):
        pre, r, ph, tail = order[i]
        for x in range(n):
            if ph is None and x == 0:
                nxt = start
            else:
                cur = allp if ph is None else ph
                nph = adv(cur, x)
                if nph and ph is not None:
                    r2 = r + 1
                    nxt = (pre, r2 if r2 < p else p + (r2 - p) % p, nph, (tail + str(x))[-w:] if w else '')
                else:
                    # a new stretch starts at x; what was the stretch joins the window
                    npre = (pre + tail)[-w:] if (w and ph is not None) else pre
                    nxt = (npre, 1, adv(allp, x), str(x)[-w:] if w else '')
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
