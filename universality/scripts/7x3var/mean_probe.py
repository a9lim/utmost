"""v37b-mean.md: check the bookkeeping of the mean-below-2 proof on random V37b runs (group form)."""
import random
def run(qs, w, p, maxg):
    P = len(qs); st = list(w); h = 0; A = [0]; T = [w.count('t')]; Q = [0]; As = []
    g = 0
    while g < maxg:
        a = 0
        while h < len(st) and st[h] == 's': a += 1; h += 1
        if h >= len(st): return A, T, Q, st, 'not'
        h += 1; e = qs[(p + g) % P]; g += 1
        if a > e: return A, T, Q, st, 'halt'
        st += ['t'] * (e - a) + ['s']
        A.append(A[-1] + a); Q.append(Q[-1] + e); T.append(T[-1] + e - a)
    return A, T, Q, st, 'long'
rng = random.Random(7); bad = 0; rel = 0; chk = 0
for trial in range(4000):
    P = rng.randint(1, 6); qs = [rng.randint(0, 4) for _ in range(P)]
    sig = sum(qs); D = P * sig
    w = ''.join(rng.choice('st') for _ in range(rng.randint(0, 10)))
    X0, S0 = w.count('t'), w.count('s'); p = rng.randrange(P)
    A, T, Q, st, why = run(qs, w, p, 300)
    N = len(A) - 1   # groups processed without halting (emissions 1..N exist)
    for m in range(N + 1):
        assert P * Q[m] <= sig * m + D
        assert T[m] + A[m] == X0 + Q[m]
    F = {}
    for n in range(X0 + 1, N + 1):
        f = A[n] + 1 - S0
        ok = A[n] >= S0 and 1 <= f < n and n <= T[f] and T[f - 1] < n
        chk += 1
        if not ok: bad += 1; print('H3 fails', qs, w, p, n)
        F[n] = f
    for n in F:
        f = F[n]
        if f > X0:
            g = F[f]
            assert n + g <= X0 + 1 + Q[f]
            if 2 * P > sig:
                assert P * n + P * g + f <= 2 * P * f + P * (X0 + 1) + D, (qs, w, n)
            assert n <= X0 + 2 * f + D or 2 * P <= sig
            rel += 1
print('H3 checks', chk, 'bad', bad, 'relations', rel)
