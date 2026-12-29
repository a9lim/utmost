"""Shared checker for Rule 110 sweep tables against `R110.eventD`, exactly as
`lean/Universality/R110D63.lean` defines it (lists of bools, no stripping).

A design gives: a standard-format table, an encoder (padded row -> tape list,
head at index 0 in the start state), a decoder (tape dict -> padded row, or
None), and the "turn" entries (state, symbol) whose execution ends a round.
`check(design, x, R)` runs the table from row x for up to R rounds and
compares, round by round, the decoded tape with `next^k x` and the halting
round with the first k for which `eventD (next^k x)` holds.
"""


def rule(l, c, r):
    return (c and not l) or (c != r)


def nxt(x):
    """R110.next: cells 0..n-1 -> -1..n-1, zeros outside."""
    p = [False, False] + list(x) + [False]
    return [rule(p[j], p[j + 1], p[j + 2]) for j in range(len(x) + 1)]


def ends011(x):
    return len(x) >= 3 and x[-3:] == [False, True, True]


def front00(l):
    i = 0
    while i < len(l) and l[i]:
        i += 1
    if i == len(l):
        return False
    # l[i] is False
    if i + 1 < len(l) and l[i + 1]:
        return False
    return True


def eventD(x):
    return ends011(x) and front00(list(reversed(nxt(x))) + [False])


def run6(x):
    return len(x) >= 6 and all(x[-6:])


def parse(spec, nsym):
    T = {}
    for q, part in enumerate(spec.split('_')):
        for s in range(nsym):
            a = part[3 * s:3 * s + 3]
            if a == '---':
                T[(q, s)] = None
            elif a == '...':
                T[(q, s)] = 'undef'
            else:
                w = int(a[0], 36)
                T[(q, s)] = (w, 1 if a[1] == 'R' else -1, ord(a[2]) - 65)
    return T


def check(spec, nsym, enc, dec, turns, x, R, event=eventD, fuel_per_round=None, used=None):
    """Return ('halt', k) / ('done', R) / ('bad', k, why).  k = round index."""
    T = parse(spec, nsym)
    tape = {i: s for i, s in enumerate(enc(x))}
    h, q = 0, 0
    row = list(x)
    k = 0
    steps = 0
    fuel = fuel_per_round or (40 * (len(x) + R) + 200)
    target_halt = None
    y = list(x)
    for j in range(R + 1):
        if event(y):
            target_halt = j
            break
        y = nxt(y)
    while True:
        s = tape.get(h, 0)
        a = T[(q, s)]
        if used is not None:
            used.add((q, s))
        if a is None:
            if target_halt == k:
                return ('halt', k)
            return ('bad', k, 'halted, expected %s' % target_halt)
        if a == 'undef':
            return ('bad', k, 'undef %s' % ((q, s),))
        w, d, q2 = a
        was = (q, s)
        tape[h] = w
        h += d
        q = q2
        steps += 1
        if was in turns:
            # a round ended
            if target_halt == k:
                return ('bad', k, 'no halt in event round')
            row = nxt(row)
            k += 1
            got = dec(tape)
            if got != row:
                return ('bad', k, 'decode %s != %s' % (got, row))
            if k == R:
                return ('done', R)
            steps = 0
        if steps > fuel:
            return ('bad', k, 'fuel')
