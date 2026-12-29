"""Where on the tape each entry of a near-miss table is read.

    python3 contexts.py [FH73|T37PQ|...] [N]

Runs N random instances of the parent on its layout (../nearmiss/layouts.py)
and, for every step, records the entry read and the region of the tape the
head is in, measured against the layout at the start of the command:

  (7, 3):  left (the turn cell), reg (register), garb (popped zeros),
           sep (the separator blank), front (the first queue cell),
           queue (the other queue cells), end (the blank after the queue),
           past (further right)
  (3, 7):  left, reg, garb, gate, queue, end, past

A blank entry read at both `sep`/`gate` and `end`, or both `left` and a
region on the right, is one the empty queue cannot have to itself. The
run is the plain Python stepper here (small instances), not tmcore.
"""
import os
import random
import sys
from collections import defaultdict

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'nearmiss'))
import layouts as LY  # noqa: E402
import tm  # noqa: E402
from parents import P37, P73  # noqa: E402

SYM = {'(7, 3)': '_01', '(3, 7)': '_01stST'}


def regions73(t, left, R):
    s = t.find(0, left + 1)
    e = t.find(0, s + 1)
    def reg(i):
        if i == left:
            return 'left'
        if i < left:
            return 'past-left'
        if i <= left + R:
            return 'reg'
        if i < s:
            return 'garb'
        if i == s:
            return 'sep'
        if i == s + 1 and i < e:
            return 'front'
        if i < e:
            return 'queue'
        if i == e:
            return 'end'
        return 'past'
    return reg, e == s + 1


def regions37(t, left, R):
    g = left + 1 + R
    while t[g] in (3, 4):
        g += 1
    e = t.find(0, g)
    empty = t[g] == 0
    def reg(i):
        if i == left:
            return 'left'
        if i < left:
            return 'past-left'
        if i <= left + R:
            return 'reg'
        if i < g:
            return 'garb'
        if i == g and not empty:
            return 'gate'
        if i < e:
            return 'queue'
        if i == e:
            return 'end'
        return 'past'
    return reg, empty


def survey(name, n=300, seed=1, limit=40):
    """seen[key][region] over the commands that start on a nonempty queue in
    the layout and come back to the turn with the layout intact (the queue
    may be empty after them); anomaly[key][region] over the rest (a command
    that does not come back within its budget, or that starts on the empty
    queue, or after which the tape is no longer the layout), and the
    instance stops there."""
    if name in P73:
        L, spec, regions = LY.L73, P73[name], regions73
    else:
        L, spec, regions = LY.L37, P37[name], regions37
    tab, nst, nsym = tm.parse(spec)
    seen = defaultdict(lambda: defaultdict(int))
    anomaly = defaultdict(lambda: defaultdict(int))
    for c, w in LY.instances(L, seed, n):
        t, h, q, left, R = L.tape(c, w)
        t += bytearray(64 + 8 * limit)
        if L.start_turn:        # walk to the first turn
            while not (h == left and (L.turnmask >> q) & 1):
                e = tab[q * nsym + t[h]]
                t[h] = e[0]; h += e[1]; q = e[2]
        for _ in range(limit):
            qd, why = L.decode(t, left, R, len(t) - 2)
            reg, _ = regions(t, left, R)
            buf, ok, steps = [], False, 0
            budget = 8 * len(t) + 200
            while steps < budget:
                key = q * nsym + t[h]
                buf.append((key, reg(h)))
                e = tab[key]
                if e is None:
                    break
                t[h] = e[0]; h += e[1]; q = e[2]; steps += 1
                if h < 1 or h >= len(t) - 2:
                    break
                if h == left and (L.turnmask >> q) & 1:
                    ok = True
                    break
            good = ok and qd is not None and len(qd) > 0 and L.decode(t, left, R, len(t) - 2)[0] is not None
            for key, r in buf:
                (seen if good else anomaly)[key][r] += 1
            if not good:
                break
    return spec, nst, nsym, seen, anomaly


def main():
    name = sys.argv[1] if len(sys.argv) > 1 else 'FH73'
    n = int(sys.argv[2]) if len(sys.argv) > 2 else 300
    spec, nst, nsym, seen, anomaly = survey(name, n)
    syms = SYM['(7, 3)' if nsym == 3 else '(3, 7)']
    print(name, spec)
    for key in range(nst * nsym):
        q, a = divmod(key, nsym)
        e = spec.split('_')[q][3 * a: 3 * a + 3]
        regs = seen.get(key, {})
        tot = sum(regs.values())
        s = ', '.join(f'{r} {100 * c / tot:.0f}%' for r, c in sorted(regs.items(), key=lambda x: -x[1])) if tot else 'never'
        an = anomaly.get(key, {})
        s2 = ', '.join(f'{r} {c}' for r, c in sorted(an.items(), key=lambda x: -x[1]))
        print(f'  ({chr(65 + q)}, {syms[a]}) = {e}: {s}' + (f'   | empty queue: {s2}' if s2 else ''))


if __name__ == '__main__':
    main()
