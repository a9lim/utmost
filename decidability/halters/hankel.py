"""Hankel rank of the exact halting time T(u, q, s, r) as a function of (left word u, right word r).

If T restricted to (left class) x (right class) has bounded rank d as the word lengths grow, then T is
computed there by a two-sided weighted automaton of dimension d, i.e. the exact step count is itself a
matrix-interpretation rank.  Rank is computed modulo a large prime.
"""
import sys, itertools
from nerode import load, words
P = (1 << 61) - 1

def rank_mod(M):
    M = [row[:] for row in M]
    r = 0
    rows = len(M); cols = len(M[0]) if M else 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if M[i][c] % P:
                piv = i; break
        if piv is None: continue
        M[r], M[piv] = M[piv], M[r]
        inv = pow(M[r][c], P - 2, P)
        M[r] = [(x * inv) % P for x in M[r]]
        for i in range(rows):
            if i != r and M[i][c] % P:
                f = M[i][c]
                M[i] = [(x - f * y) % P for x, y in zip(M[i], M[r])]
        r += 1
        if r == rows: break
    return r

def analyse(name, lmax=8, lsel=None, rsel=None, label=''):
    H = load(name, lmax)
    print(f'{name} {label}: Hankel rank of exact halting time; rows |u|<=a, cols |r|<=b (only all-halting blocks shown)')
    for q in range(2):
        for s in range(3):
            line = []
            for (a, b) in [(1, 1), (2, 2), (3, 3), (4, 3), (3, 4), (5, 2), (2, 5), (4, 2), (2, 4)]:
                us = [u for u in words(3, a) if lsel is None or lsel(u)]
                rs = [r for r in words(3, b) if rsel is None or rsel(r)]
                if not us or not rs:
                    line.append('  -'); continue
                M = [[H[(q, u, s, r)] for r in rs] for u in us]
                if any(x < 0 for row in M for x in row):
                    line.append('  nonhalt'); continue
                line.append(f'({a},{b}):{rank_mod(M)}/{min(len(us), len(rs))}')
            print(f'   {"AB"[q]}{s}: ' + '  '.join(line))

if __name__ == '__main__':
    n2 = lambda u: u.count(2)
    # M4: left class c2 (always halts): >=2 twos or a 1 nearer than the first 2
    def m4_c2(u):
        if 2 not in u: return False
        i = u.index(2)
        return u.count(2) >= 2 or 1 in u[:i]
    def m4_c1(u):
        return 2 in u and not m4_c2(u)
    def r1(r):
        for x in r:
            if x == 1: return True
            if x == 0: return False
        return False
    analyse('M4', lsel=m4_c2, label='left class c2, all right words')
    analyse('M4', lsel=m4_c2, rsel=r1, label='left class c2, right class r1')
    analyse('M4', lsel=m4_c2, rsel=lambda r: not r1(r), label='left class c2, right class r0')
    analyse('M4', lsel=m4_c1, rsel=r1, label='left class c1, right class r1')
    # M2: state A with nonblank right side always halts
    analyse('M2', rsel=lambda r: len(r) > 0, label='right side nonblank')
    analyse('M2', rsel=lambda r: len(r) > 0 and r[0] == 1, label='right side starts with 1')
    # M1: >= 2 twos on the left
    analyse('M1', lsel=lambda u: u.count(2) >= 2, label='left has >=2 twos')
