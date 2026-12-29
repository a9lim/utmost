#!/usr/bin/env python3
"""M4 = 0LA1LB_1RC0LA_1RB0RD_0RB--- left visits as a recursion (4x2-scounters.md section 6),
words near cell first. A(w) returns (state, output word) or 'G' (never returns: escape over
the far blank, or the glider), with a depth cap standing for 'G'."""
import sys
sys.setrecursionlimit(100000)

PSI = {'B': ('C', '1'), 'C': ('B', '1'), 'D': ('B', '0')}


def psi(res):
    if res in ('G', 'E'):
        return res
    r, u = res
    s, c = PSI[r]
    return (s, c + u)


def A(w, depth=0, cap=4000):
    if depth > cap:
        return 'G'
    if w == '':
        return 'E'  # escape
    if w[0] == '0':
        return psi(A(w[1:], depth + 1, cap))
    if w == '1':
        return ('D', '01')
    if w[1] == '0':
        return ('D', '01' + w[2:])
    res = A(w[2:], depth + 1, cap)
    if res in ('G', 'E'):
        return res
    r, u = res
    if r == 'B':
        return ('D', '01' + u)
    if r == 'C':
        return psi(A('1' + u, depth + 1, cap))
    return psi(psi(A(u, depth + 1, cap)))


def B(w, depth=0, cap=4000):
    if w == '' or w[0] == '0':
        return ('C', '1' + w[1:])
    return psi(A(w[1:], depth + 1, cap))


if __name__ == '__main__':
    import itertools
    N = int(sys.argv[1])
    for n in range(1, N + 1):
        for t in itertools.product('01', repeat=n):
            w = ''.join(t)
            if '000' in w or w[-1] != '1':
                continue
            print(w, A(w))
