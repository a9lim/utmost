"""T23/T22 cycles: from A on a slot, one left sweep + turn + right sweep + turn.
Tape as (L, R): L nearest first left of head, R nearest first right of head (head cell = 0 slot not stored).
"""
import random, sys
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from sim import parse, run

T23 = '1LB---_1LC0RC_0RD0LA_0RC1RB'
T22 = '1LB---_1LC0RC_0RD0LA_0RB1RB'

def get(l, i):
    return l[i] if i < len(l) else 0

def cycle23(L, R, maxc=10**6):
    """A on slot, L/R lists nearest first. returns ('halt',..)|('esc',..)|('A', L', R', info)"""
    L = list(L); R = list(R)
    # left sweep
    toks = []
    while True:
        if get(L, 0) == 1:
            L = L[1:]; R = [0] + R; toks.append('e')
        elif get(L, 1) == 1:
            if get(L, 2) == 1:
                return ('halt', toks)
            L = L[3:]; R = [0, 1, 1] + R; toks.append('b')
        else:
            # turn
            P = [0, 1, 0] + L[2:]
            toks.append('T')
            break
    # right sweep: C on R[0], P left
    while True:
        e1, e2, e3 = get(R, 0), get(R, 1), get(R, 2)
        if not any(R[:]):
            return ('esc', toks)
        if e1 == 1:
            # turn: A on P[0]
            if P[0] != 0:
                return ('halt?', toks)
            toks.append('t1')
            return ('A', P[1:], [0] + R[1:], toks)
        if e2 == 0:
            P = [0, 0] + P; R = R[2:]; toks.append('r0')
        elif e3 == 1:
            P = [0, 1, 0] + P; R = R[3:]; toks.append('r1')
        else:
            toks.append('t0')
            return ('A', P, [0, 1] + R[3:], toks)

def tape_of(L, R):
    return L, R

def sim_cycle(spec, L, R, fuel=100000):
    T = parse(spec)
    tape = {}
    for i, x in enumerate(L): tape[-1 - i] = x
    tape[0] = 0
    for i, x in enumerate(R): tape[1 + i] = x
    q, pos = 0, 0
    # step until next entry to A (C1->0LA), or halt
    steps = 0
    seenD = False
    while steps < fuel:
        s = tape.get(pos, 0)
        a = T[q, s]
        if a is None:
            return ('halt',)
        w, d, nq = a
        tape[pos] = w; pos += d; prev = q; q = nq; steps += 1
        if q == 3: seenD = True
        if q == 0 and seenD:
            # A entered; read off L, R
            ks = [k for k, v in tape.items() if v]
            lo = min(ks + [pos]); hi = max(ks + [pos])
            Lr = [tape.get(pos - 1 - i, 0) for i in range(pos - lo)]
            Rr = [tape.get(pos + 1 + i, 0) for i in range(hi - pos)]
            # strip trailing zeros
            while Lr and Lr[-1] == 0: Lr.pop()
            while Rr and Rr[-1] == 0: Rr.pop()
            return ('A', tape.get(pos, 0), Lr, Rr, steps)
    return ('fuel',)

def strip(l):
    l = list(l)
    while l and l[-1] == 0: l.pop()
    return l

if __name__ == '__main__':
    random.seed(1)
    bad = 0; cnt = {}
    for trial in range(20000):
        L = [random.randint(0, 1) for _ in range(random.randint(0, 12))]
        R = [0] + [random.randint(0, 1) for _ in range(random.randint(0, 12))]
        m = cycle23(L, R)
        s = sim_cycle(T23, L, R)
        cnt[m[0]] = cnt.get(m[0], 0) + 1
        if m[0] == 'A':
            ok = s[0] == 'A' and s[1] == 0 and strip(m[1]) == s[2] and strip(m[2]) == s[3]
        elif m[0] == 'halt':
            ok = s[0] == 'halt'
        elif m[0] == 'esc':
            ok = s[0] == 'fuel'
        else:
            ok = False
        if not ok:
            bad += 1
            if bad < 5: print('MISMATCH', L, R, m, s)
    print('bad', bad, cnt)
