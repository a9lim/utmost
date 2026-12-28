"""IPQ44's system as a recurrence on Pascal's triangle mod 2.

pi_j' = sum_{j<j'} C(n0 + 1 + u_j - delta_j', j' - j - 1 + pi_j)
      + sum_{i: q_i = 1} C(i - delta_j', j')            (mod 2)
u_j = 2j - (pi_0 + ... + pi_(j-1)),  delta_j' = deletes before push j'.
C(N, k) = 0 unless 0 <= k <= N.  Halt: a delete when the length
n0 + sum(2 - pi) - deletes is 0."""
import random
from particles import drun


def C2(N, k):
    return 1 if (0 <= k <= N and (k & N) == k) else 0


def rec_run(prog, q, periods):
    n0 = len(q)
    ones = [i for i, b in enumerate(q) if b]
    pis, us = [], []
    u = 0
    delta = 0
    n = n0
    for _ in range(periods):
        for c in prog:
            if c == 0:
                jp = len(pis)
                p = 0
                for j in range(jp):
                    p ^= C2(n0 + 1 + us[j] - delta, jp - j - 1 + pis[j])
                for i in ones:
                    p ^= C2(i - delta, jp)
                pis.append(p)
                us.append(u)
                u += 2 - p
                n += 2 - p
            else:
                if n == 0:
                    return pis, 'halt'
                n -= 1
                delta += 1
    return pis, n


if __name__ == '__main__':
    rng = random.Random(9)
    bad = 0
    for t in range(400):
        N = 2 ** rng.randint(1, 4)
        prog = [rng.randint(0, 1) for _ in range(N)]
        q = [rng.randint(0, 1) for _ in range(rng.randint(0, 12))]
        a = rec_run(prog, q, 20)
        b = drun(prog, q, 20)
        if a != b:
            bad += 1
            if bad < 4:
                print('MISMATCH', prog, q, a, b)
    print('mismatches', bad, 'of 400')
