"""R110D36 with the pad (one 1, a 0 cell, left of the row), checked with its
own simulator and its own Rule 110 against eventD, exactly as
`R110.D36.halts_iff` states it: rows x = any prefix ++ wall (Valid: ends in
1, >= 3 cells, leading zeros allowed), tape (0 :: x) as symbols 1/2, head on
the pad in A.  A round ends at A0 (A on a blank, turning right).  At every
round end the tape must read 0 :: next^k x; the machine must halt exactly in
the round that starts on the first row with eventD.
d36check.py N R  (all rows of N cells ending in 1, R rounds)"""
import sys
SPEC = '0RA3RA4RB1LA2LA0LB_2LA4RA4RC5LB4RC---_4LC4RA3RC3RA5RA3RB'
VAL = (0, 0, 1, 0, 1, 0)
def table(spec, n=6):
    t = {}
    for q, part in enumerate(spec.split('_')):
        for s in range(n):
            a = part[3 * s:3 * s + 3]
            t[(q, s)] = None if a == '---' else (int(a[0]), 1 if a[1] == 'R' else -1, 'ABC'.index(a[2]))
    return t
T = table(SPEC)
def rule(l, c, r): return int((c and not l) or (c != r))
def nxt(x):  # x: list of 0/1, cells 0..n-1 -> cells -1..n-1
    p = [0, 0] + x + [0]
    return [rule(p[i], p[i + 1], p[i + 2]) for i in range(len(x) + 1)]
def eventD(x):
    if len(x) < 3 or x[-3:] != [0, 1, 1]: return False
    l = nxt(x)[::-1] + [0]
    i = 0
    while i < len(l) and l[i] == 1: i += 1
    if i == len(l): return False
    return not (i + 1 < len(l) and l[i + 1] == 1)
def run(x, R):
    row = [0] + x
    tape = {i: (2 if c else 1) for i, c in enumerate(row)}
    h, q, k, cur = 0, 0, 0, x
    fuel = 0
    while True:
        s = tape.get(h, 0)
        a = T[(q, s)]
        if a is None: return 'halt', k
        w, d, q2 = a
        turn = (q == 0 and s == 0)
        tape[h] = w; h += d; q = q2; fuel += 1
        if fuel > 10 * (len(x) + k + 5) ** 2: return 'fuel', k
        if turn:
            cur = nxt(cur); k += 1
            lo = min(i for i, v in tape.items() if v); hi = max(i for i, v in tape.items() if v)
            dec = [VAL[tape.get(i, 0)] for i in range(lo, hi + 1)]
            want = [0] + cur
            if dec != want or lo != h or tape.get(h - 1, 0) != 0 or any(tape.get(i, 0) not in (1, 2) for i in range(lo, hi + 1)):
                # the left-end exit (B0 = 2LA past the pad, A0, A2 = 4RB, B5) halts
                # two steps after an A0; anything else is a mis-simulation
                for _ in range(2):
                    a = T[(q, tape.get(h, 0))]
                    if a is None: break
                    tape[h] = a[0]; h += a[1]; q = a[2]
                if T[(q, tape.get(h, 0))] is None: return 'halt', k - 1
                return 'bad', k
            if k == R: return 'done', k
if __name__ == '__main__':
    N, R = int(sys.argv[1]), int(sys.argv[2])
    from collections import Counter
    c = Counter()
    for v in range(1 << (N - 1)):
        x = [int(b) for b in format(2 * v + 1, '0%db' % N)]   # leading zeros kept
        e, y = None, x
        for k in range(R):
            if eventD(y): e = k; break
            y = nxt(y)
        out, k = run(x, R)
        if out == 'halt': c['halt ok' if e == k else 'halt WRONG round %s vs E %s' % (k, e)] += 1
        elif out == 'done': c['done ok' if e is None else 'done but E at %d' % e] += 1
        else: c[out] += 1
    print('N', N, 'R', R, dict(c))
