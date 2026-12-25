"""Macro-step models of the machines that multiply a unary number by 3/2,
4/3 or 5/3, and a check of each model against the machine itself.

  python3 macro.py            every model, default ranges
  python3 macro.py 26 34      only these machines (numbers as in 4x2-open.md)

A model takes the canonical configuration of its machine (a unary number plus
a word on the far side) and returns True (halts) or False (never halts) by
applying the hand-derived rules of ../targets/4x2-open.md, never the
transition table.  The check runs the real machine from the same
configuration and compares.  A step cap stands in for "never halts": 10^6,
with a rerun at 2*10^8 of any run the model says must halt.  The slowest halt
seen is reported with each result.  About a minute for everything.
"""
import itertools
import sys

from harness import brute, cfg_of

MACHINES = {
    2: '---0LB_1RB1RC_1LA0RD_1LA1RD', 3: '0LB---_0RC0RD_1LA0RC_0RB1RC',
    4: '---0LB_1RB1RC_0LD0RD_1LA1RD', 7: '---0LB_0LC1LA_1LD0LD_1RD1RB',
    8: '---1LB_0RC0LB_0LD0LC_1RB0LA', 10: '1LA1LB_1LC0RB_1RD---_1LA0RD',
    13: '0LB0LA_1RC1LB_1RD1RC_1RA---', 14: '0LB---_1RC1LB_1RD1RC_1RA0LD',
    15: '1LA1LB_1LC---_1RD0RC_1LA0RD', 23: '---0LB_0LC1LA_0LD0RB_1RD1RB',
    26: '---0LB_0LC1LA_0LD0LD_1RD1RB', 27: '---1LB_0RC0RB_1LD1RC_1LD1LA',
    28: '---0LB_0LC1LA_1RB0LD_1RD1RB', 34: '---1LB_1RB0RC_0LD1LC_0LB0LA',
    35: '---0LB_0LC1LA_0LD0LC_1RD1RB', 36: '1LB---_1LC1RD_1LA0RC_1RB0RB',
    37: '---1LB_0LC0LA_1RC0RD_0LB1LD',
}


def strip(w):
    """(number of leading zeros, rest); rest is None when w is blank."""
    i = 0
    while i < len(w) and w[i] == 0:
        i += 1
    return (i, None) if i == len(w) else (i, w[i:])


# ---- fill-and-return machines: state `X:[0] 0^(z-1) w`, blank on the left ----

def fill_model(z, w, base, plain, gap=0):
    """7, 23, 26, 28, 35, 37.  `11`: halt if z odd; else the first 1 is
    replaced by `gap` zeros, z/2 pairs 10 are laid down in front of it and
    z := base.  `1 0`: z += plain (the zeros that follow are absorbed one by
    one as the fill passes them)."""
    w = list(w)
    while True:
        g, w = strip(w)
        z += g
        if w is None:
            return False
        if len(w) > 1 and w[1] == 1:
            if z % 2:
                return True
            w = [1, 0] * (z // 2) + [0] * gap + w[1:]
            z = base
        else:
            z += plain
            w = w[1:]


def model_34(z, w):
    """`11`: halt if z = 1 mod 3; else z := 3 or 5 and floor(z/3) copies of
    100 are laid down.  `1 0`: z += 2."""
    w = list(w)
    while True:
        g, w = strip(w)
        z += g
        if w is None:
            return False
        if len(w) > 1 and w[1] == 1:
            if z % 3 == 1:
                return True
            w = [1, 0, 0] * (z // 3) + w[1:]
            z = 3 if z % 3 == 0 else 5
        else:
            z += 2
            w = w[1:]


def model_13(z, w):
    """Every 1 of w: halt if z even, else z := (3z+3)/2."""
    w = list(w)
    while True:
        g, w = strip(w)
        z += g
        if w is None:
            return False
        if z % 2 == 0:
            return True
        z, w = (3 * z + 3) // 2, w[1:]


def model_14(z, w):
    """Every 1 of w: halt if z odd, else z := 3z/2 + 2."""
    w = list(w)
    while True:
        g, w = strip(w)
        z += g
        if w is None:
            return False
        if z % 2:
            return True
        z, w = 3 * z // 2 + 2, w[1:]


# ---- wall machines: a block of n ones and a word L beyond a wall ----

def model_10(n, L):
    """10 and 15.  Next 1 of L after a zeros: halt if n+a odd, else
    n := 3(n+a)/2 + 3."""
    L = list(L)
    while True:
        a, L = strip(L)
        if L is None:
            return False
        if (n + a) % 2:
            return True
        n, L = 3 * (n + a) // 2 + 3, L[1:]


def model_3(m, L):
    """m even (>= 2): halt.  m odd: m := (3m+7)/2 + a, m = 0: m := a + 3,
    where a zeros precede the next 1 of L."""
    L = list(L)
    while True:
        if m and m % 2 == 0:
            return True
        a, L = strip(L)
        if L is None:
            return False
        m, L = ((3 * m + 7) // 2 + a if m else a + 3), L[1:]


def model_8(k, R):
    """k odd: halt.  k even: k := 3k/2 + g + 2, g zeros before the next 1 of R."""
    R = list(R)
    while True:
        if k % 2:
            return True
        g, R = strip(R)
        if R is None:
            return False
        k, R = 3 * k // 2 + g + 2, R[1:]


def model_36(n, L):
    """a zeros before the next 1 of L.  (n+a) mod 3 = 0: halt; = 2: n += a+2;
    = 1: N = n+a+1, halt if N odd, else n := 4 with N/2 pairs 01 laid down."""
    L = list(L)
    while True:
        a, L = strip(L)
        if L is None:
            return False
        r = (n + a) % 3
        if r == 0:
            return True
        if r == 2:
            n, L = n + a + 2, L[1:]
        else:
            N = n + a + 1
            if N % 2:
                return True
            n, L = 4, [0, 1] * (N // 2) + L[1:]


def model_2(a, b):
    """2 and 4, `B: 1^a [0] 0 1^b`: b = 0 never halts, b even halts, b odd
    goes to a = 0, b := a + (3b+3)/2."""
    while True:
        if b == 0:
            return False
        if b % 2 == 0:
            return True
        a, b = 0, a + (3 * b + 3) // 2


def model_27(m):
    """`B: 1^m [1] 111`, blank elsewhere: m = 2 mod 3 goes to (5m+5)/3,
    m = 1 mod 3 halts, m = 0 mod 3 never halts."""
    while m % 3 == 2:
        m = (5 * m + 5) // 3
    return m % 3 == 1


def words(maxlen):
    """Binary words of length <= maxlen with no trailing zero (and the empty word)."""
    yield ()
    for n in range(1, maxlen + 1):
        for w in itertools.product((0, 1), repeat=n - 1):
            yield w + (1,)


def s(w):
    return ''.join(map(str, w))


def compare(num, cases, cap, recap):
    """cases: list of (config text, predicted halt).  A run that reaches `cap`
    although the model predicts a halt is repeated once with `recap`."""
    spec = MACHINES[num]
    out = brute(spec, [cfg_of(c) for c, _ in cases], cap)
    late = [i for i, ((c, p), t) in enumerate(zip(cases, out)) if p and t < 0]
    if late:
        for i, t in zip(late, brute(spec, [cfg_of(cases[i][0]) for i in late], recap)):
            out[i] = t
    bad = [(c, p, t) for (c, p), t in zip(cases, out) if (t >= 0) != p]
    slow = max([t for t in out if t >= 0] or [0])
    print('#%-2d %s  cases=%d  halting=%d  slowest halt=%d  cap=%d  rerun at %d: %d  mismatches=%d'
          % (num, spec, len(cases), sum(t >= 0 for t in out), slow, cap, recap, len(late), len(bad)))
    for c, p, t in bad[:5]:
        print('     ', c if len(c) < 60 else c[:57] + '...', 'model says',
              'halt' if p else 'no halt', '; machine:', t)
    return not bad


def cases_for(num, wl=9, zmax=12):
    W = list(words(wl))
    if num in (23, 26, 28):
        return [('D:[0]' + '0' * (z - 1) + s(w), fill_model(z, w, 4, 2)) for z in range(1, zmax + 1) for w in W]
    if num == 7:
        return [('D:[0]' + '0' * (z - 1) + s(w), fill_model(z, w, 5, 2)) for z in range(1, zmax + 1) for w in W]
    if num == 35:
        return [('D:[0]' + '0' * (z - 1) + s(w), fill_model(z, w, 4, 3)) for z in range(1, zmax + 1) for w in W]
    if num == 37:
        return [('C:[0]' + '0' * (z - 1) + s(w), fill_model(z, w, 2, 2, 1)) for z in range(1, zmax + 1) for w in W]
    if num == 34:
        return [('B:[0]' + '0' * (z - 1) + s(w), model_34(z, w)) for z in range(1, zmax + 1) for w in W]
    if num == 13:
        return [('B:[0]' + '0' * (z - 1) + s(w), model_13(z, w)) for z in range(2, zmax + 1) for w in W]
    if num == 14:
        return [('D:[0]' + '0' * (z - 1) + s(w), model_14(z, w)) for z in range(1, zmax + 1) for w in W]
    if num in (10, 15):
        st = 'B' if num == 10 else 'C'
        return [(st + ':' + s(L[::-1]) + '[1]' + '1' * n, model_10(n, L)) for n in range(0, zmax + 1) for L in W]
    if num == 3:
        return [('B:' + s(L[::-1]) + '[1]0' + '1' * m, model_3(m, L)) for m in range(0, zmax + 1) for L in W]
    if num == 8:
        return [('C:' + '1' * k + '0[1]' + s(R), model_8(k, R)) for k in range(0, zmax + 1) for R in W]
    if num == 36:
        return [('C:' + s(L[::-1]) + '[1]' + '1' * (n - 1), model_36(n, L)) for n in range(1, zmax + 1) for L in W]
    if num in (2, 4):
        return [('B:' + '1' * a + '[0]0' + '1' * b, model_2(a, b)) for a in range(0, 40) for b in range(0, 80)]
    if num == 27:
        return [('B:' + '1' * m + '[1]111', model_27(m)) for m in range(0, 400)]
    raise SystemExit('no model for %d' % num)


def main():
    nums = [int(x) for x in sys.argv[1:]] or sorted(MACHINES)
    ok = True
    for num in nums:
        ok &= compare(num, cases_for(num), 10**6, 2 * 10**8)
    print('all models agree' if ok else 'DISAGREEMENT')


if __name__ == '__main__':
    main()
