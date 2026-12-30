#!/usr/bin/env python3
"""m63.py: #63 `1LA1LB_0LC---_1LA0RD_0RC1RC`, excursions beyond a wall, TM vs recursion.

Wall at cell 0, word at cells 1.. (blanks beyond). Entry at cell 1 in C or D.
"""
import sys, itertools
sys.setrecursionlimit(100000)
# trans[(state, sym)] = (write, move, next) ; None = halt
T = {('A',0):(1,-1,'A'), ('A',1):(1,-1,'B'), ('B',0):(0,-1,'C'), ('B',1):None,
     ('C',0):(1,-1,'A'), ('C',1):(0,1,'D'), ('D',0):(0,1,'C'), ('D',1):(1,1,'C')}

def tm_exc(q, w, fuel=10**7):
    tape = {i+1: x for i, x in enumerate(w)}
    p = 1; t = 0
    while p >= 1:
        a = T[(q, tape.get(p, 0))]
        if a is None: return ('halt', None, t)
        tape[p] = a[0]; p += a[1]; q = a[2]; t += 1
        if t > fuel: return ('fuel', None, t)
    n = max([i for i, x in tape.items() if x] + [0])
    return (q, tuple(tape.get(i, 0) for i in range(1, n+1)), t)

def strip(w):
    w = list(w)
    while w and w[-1] == 0: w.pop()
    return tuple(w)

# recursion on words (tuples, blank beyond)
def C(w):
    x, v = (w[0], w[1:]) if w else (0, ())
    if x == 0: return ('A', strip((1,) + v))
    s, v2 = D(v)
    if s == 'B': return ('C', strip((0,) + v2))
    return ('A', strip((1,) + v2))

def D(w):
    x, v = (w[0], w[1:]) if w else (0, ())
    s, v2 = C(v)
    if x == 0: return ('A', strip((1,) + v2))
    if s == 'A': return ('B', strip((1,) + v2))
    # s == 'C', v2 = 0 w'
    assert v2 and v2[0] == 0
    _, w3 = C(v2[1:])
    return ('A', strip((1, 1) + w3))

F = {'C': C, 'D': D}

def inlang(w):
    s = ''.join(map(str, strip(w)))
    while s:
        if s.startswith('011'): s = s[3:]
        elif s.startswith('1'): s = s[1:]
        else: return False
    return True

def blocks(w):
    s = ''.join(map(str, strip(w))); out = ''
    while s:
        if s.startswith('011'): out += 'b'; s = s[3:]
        elif s.startswith('1'): out += 'a'; s = s[1:]
        else: return out + '|' + s
    return out or '-'

def unblocks(bl):
    return tuple(int(c) for c in ''.join('1' if x == 'a' else '011' for x in bl))

if __name__ == '__main__':
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    bad = 0; cnt = 0
    for L in range(n + 1):
        for w in itertools.product((0, 1), repeat=L):
            for q in 'CD':
                r = tm_exc(q, w)
                if r[0] in ('halt', 'fuel'):
                    print('TM', q, w, r[0]); continue
                rr = F[q](w)
                cnt += 1
                if (r[0], strip(r[1])) != rr:
                    bad += 1
                    if bad < 10: print('MISMATCH', q, w, r[:2], rr)
    print('checked', cnt, 'bad', bad)
