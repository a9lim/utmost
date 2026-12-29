"""CQ's push invariant (cheap-queue.md section 3): Psi = #long - floor(N/2)
is unchanged by every push; a token's consumption changes it by
[N even] - t_front.  Also the recursion t_j = (j - 1 + U_j + Lambda_j) mod 2."""
import random
from collections import deque
rng = random.Random(9)
for _ in range(3000):
    toks = deque(rng.randint(0, 1) for _ in range(rng.randint(1, 8)))
    r = 0
    hist = list(toks); U = 0; j = len(hist)       # tokens so far, units popped
    for _ in range(60):
        N = len(toks); psi = sum(toks) - N // 2
        if rng.random() < 0.4:
            t = N & 1
            S, lam = 0, 0
            for k, x in enumerate(hist):
                if S < U: lam += x
                S += 1 + x
            assert t == (j + U + lam) % 2, 'recursion'
            toks.append(t); hist.append(t); j += 1
            assert sum(toks) - len(toks) // 2 == psi, 'push changed Psi'
        else:
            if not toks: break
            U += 1
            if toks[0] == 1 and r == 0:
                r = 1
            else:
                tf = toks.popleft(); r = 0
                d = (sum(toks) - len(toks) // 2) - psi
                assert d == (1 if N % 2 == 0 else 0) - tf, 'pop rule'
print('Psi invariant under push, pop rule, and the recursion hold on 3000 runs')
