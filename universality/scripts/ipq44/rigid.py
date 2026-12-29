"""Periodic read patterns: when does a queue follow one for ever?

For a program of length N with P pushes and a pattern rho in {0,1}^P (one
read per push, the same every period), the period map in back coordinates
is W -> A + z^e W / (1+z)^P, e = 3P - |rho|, with a unique fixed series
S = A (1+z)^P / ((1+z)^P + z^e).  The queue trunc(S, n) at a period start
follows rho exactly while, at each push i, coef(S_i / (1+z), len - 1) =
rho_i, S_i the series before push i and len the length then.  The length
changes by g = 2P - |rho| - D a period, so the conditions are periodic in
the period count: whether rho persists for ever from n is decided by one
period of the coefficient sequences.

Usage: rigid.py PROGRAM [all|grow|drain]
Prints, for each pattern of the chosen kind, the residues of n (mod the
period) from which it persists for ever (grow, balanced) or down to a
short queue (drain)."""
import sys
from itertools import product

def pmul(a, b):
    r = 0
    while b:
        if b & 1: r ^= a
        a <<= 1; b >>= 1
    return r

def pdeg(a):
    return a.bit_length() - 1

def pmod(a, m):
    dm = pdeg(m)
    while a and pdeg(a) >= dm:
        a ^= m << (pdeg(a) - dm)
    return a

def series(num, den, M):
    """First M coefficients of num/den (den(0) = 1) as a list."""
    assert den & 1
    out = []
    r = num
    for k in range(M):
        c = r & 1
        out.append(c)
        if c:
            r ^= den
        r >>= 1
    return out

def order_of_z(den, cap=1 << 24):
    """Smallest L with z^L = 1 mod den (den(0) = 1), and the pre-period
    is at most deg(num) - so we just return L."""
    x = 2 % den if pdeg(den) > 0 else 0
    if pdeg(den) <= 0:
        return 1
    x = pmod(2, den); L = 1
    while x != 1:
        x = pmod(x << 1, den); L += 1
        if L > cap:
            return None
    return L

ONEZ = 3  # 1 + z

def push_map(num, den, pi):
    """M_pi(N/D) = (z^(3-pi) N + (1+z)^(1-pi) D) / ((1+z) D)."""
    n2 = (num << (3 - pi)) ^ (pmul(den, ONEZ) if pi == 0 else den)
    d2 = pmul(den, ONEZ)
    return n2, d2

def pgcd(a, b):
    while b:
        a, b = b, pmod(a, b)
    return a

def reduce_frac(num, den):
    if num == 0:
        return 0, 1
    g = pgcd(num, den)
    return pdiv_exact(num, g), pdiv_exact(den, g)

def pdiv_exact(a, b):
    q = 0
    while a:
        s = pdeg(a) - pdeg(b)
        if s < 0:
            raise ValueError('not exact')
        q ^= 1 << s; a ^= b << s
    return q

def analyse(prog, rho):
    N = len(prog); P = prog.count(0); D = N - P
    # compose the period map W -> (a W + b) / c with a, b, c polynomials
    # track as affine map on series: W -> alpha(W) = (aW + b)/c
    a, b, c = 1, 0, 1
    for i, pi in enumerate(rho):
        # M_pi((aW+b)/c) = (z^(3-pi)(aW+b) + (1+z)^(1-pi) c) / ((1+z) c)
        a = a << (3 - pi)
        b = (b << (3 - pi)) ^ (pmul(c, ONEZ) if pi == 0 else c)
        c = pmul(c, ONEZ)
    # fixed point: S = (aS + b)/c  =>  S (c + a) = b
    num, den = b, c ^ a
    assert den & 1
    # series before each push, and U_i = S_i/(1+z)
    Us = []
    sn, sd = num, den
    pushes = [k for k in range(N) if prog[k] == 0]
    j = 0
    for k in range(N):
        if prog[k] == 0:
            Us.append((sn, pmul(sd, ONEZ)))
            sn, sd = push_map(sn, sd, rho[j]); j += 1
    # within-period length offsets before each push
    offs = []; off = 0; j = 0
    for k in range(N):
        if prog[k] == 0:
            offs.append(off); off += 2 - rho[j]; j += 1
        else:
            off -= 1
    g = off
    return num, den, Us, offs, g

def persists(prog, rho, nmax_res=None):
    num, den, Us, offs, g = analyse(prog, rho)
    # period of coefficients: order of z mod the denominators (with (1+z) powers)
    Ls = []
    for un, ud in Us:
        un, ud = reduce_frac(un, ud)
        L = order_of_z(ud, 1 << 21)
        if L is None:
            return g, None, []
        Ls.append((un, ud, L))
    from math import gcd
    L = 1
    for _, _, l in Ls:
        L = L * l // gcd(L, l)
    pre = max(pdeg(un) for un, _, _ in Ls) + 2
    span = pre + L * (1 + abs(g)) + 40 * abs(g) + 64
    coefs = [series(un, ud, span + 64) for un, ud, _ in Ls]
    good = []
    base = pre + 8
    steps0 = L // gcd(L, abs(g)) if g else 1
    if g < 0:
        base = pre + 8 + (steps0 + 1) * abs(g) + 16
        span = base + L + 64
        coefs = [series(un, ud, span + 64) for un, ud, _ in Ls]
    for r in range(L):
        n0 = base + r
        ok = True
        steps = L // gcd(L, abs(g)) if g else 1
        for jj in range(steps + 1):
            for i in range(len(rho)):
                ln = n0 + jj * g + offs[i]
                if ln <= 0 or ln - 1 >= len(coefs[i]):
                    break
                if coefs[i][ln - 1] != rho[i]:
                    ok = False; break
            if not ok:
                break
        if ok:
            good.append(n0)
    return g, L, good

if __name__ == '__main__':
    prog = [0 if ch == 'P' else 1 for ch in sys.argv[1]]
    kind = sys.argv[2] if len(sys.argv) > 2 else 'all'
    P = prog.count(0); D = len(prog) - P
    for rho in product((0, 1), repeat=P):
        g = 2 * P - sum(rho) - D
        if kind == 'grow' and g <= 0: continue
        if kind == 'drain' and g >= 0: continue
        if kind == 'bal' and g != 0: continue
        g, L, good = persists(prog, list(rho))
        if good:
            print(''.join(map(str, rho)), 'g', g, 'period', L, 'persisting residues', len(good), good[:6])
