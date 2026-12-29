"""T10 `0LA1LB_0RC1RB_1LA0RD_0RB---`: the counter parse of `../../targets/4x2-counters3.md` §0.

    t10.py [WL WR [SECONDS]]

Left: the forward parse of the units `1^a 0 d e` read from the far left, reset at the second 1
of a run, with a clean flag (every digit cell since the reset is 0); features `Pt = P - 1` (P the
power of 2 of the digit cells since the reset) and, on dirty states only, `L` (the complement
value of those digits). Right: whether a 1 has been read, and the backward values `VZ, VD, VE`.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cpipe  # noqa: E402

SPEC = '0LA1LB_0RC1RB_1LA0RD_0RB---'
CLOSED = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'triage', 'sets', SPEC + '.evctr2')

# left states
(BL, Z1S, Z1FC, Z0C, DGC, E0C, Z1FD, Z0D, DGD, E0D, E1D) = range(11)
LT = {BL: (BL, Z1FC), Z1S: (DGC, Z1S), Z1FC: (DGC, Z1S), Z0C: (DGC, Z1FC), DGC: (E0C, E1D), E0C: (Z0C, Z1FD),
      Z1FD: (DGD, Z1S), Z0D: (DGD, Z1FD), DGD: (E0D, E1D), E0D: (Z0D, Z1FD), E1D: (Z0D, Z1S)}
KL = 11
DL = [LT[a][x] for a in range(KL) for x in (0, 1)]
CLEAN = {BL, Z1S, Z1FC, Z0C, DGC, E0C}
DG = {DGC, DGD}


def lrules(F):
    def pt(a, x, a2, I):
        if a2 == Z1S:
            return {}
        if a in DG:
            return {I['Pt']: 2, 0: 1}
        return {I['Pt']: 1}

    def L(a, x, a2, I):
        if a2 in CLEAN:
            return {}
        if a in CLEAN:          # becoming dirty: L was Pt
            base = {I['Pt']: 1}
        else:
            base = {I['L']: 1}
        if a in DG and x == 0:  # a 0 digit adds P = Pt + 1
            base = dict(base)
            base[I['Pt']] = base.get(I['Pt'], 0) + 1
            base[0] = base.get(0, 0) + 1
        return base
    F.add('Pt', pt)
    F.add('L', L)


# right: 0 nothing seen, 1 seen
KR = 2
DR = [0, 1, 1, 1]


def rrules(F):
    # new values from old ones (reading x at the near end); `sn` = seen before reading
    # `b` is the state before reading x: 1 once a 1 has been read (the constant stands for `seen`)
    F.add('VZ', lambda b, x, b2, I: {I['VZ']: 1} if x else {I['VD']: 1})
    F.add('VD', lambda b, x, b2, I: {I['VE']: 2} if x else ({I['VE']: 2, 0: 1} if b == 1 else {I['VE']: 2}))
    F.add('VE', lambda b, x, b2, I: {} if x else {I['VZ']: 1})


if __name__ == '__main__':
    wl, wr, sec = (list(map(int, sys.argv[1:4])) + [2, 3, 300][len(sys.argv[1:4]):])[:3]
    cache = '/private/tmp/claude-501/s/108434598446/scratchpad/c3/t10.part.%d.%d' % (wl, wr)
    c, live, ok = cpipe.run2(SPEC, CLOSED, (KL, DL), (KR, DR), lrules, rrules, wl, wr, sec, cache=cache)
    print('RANK' if ok else 'left %d' % len(live))
    for t in live[:40]:
        print('  ', cpipe.show(c, t, c.wl, c.wr))
