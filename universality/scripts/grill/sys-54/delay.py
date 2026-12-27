"""The register as a writable delay line (notes: system-5x4.md, 1 and 6).

A register of N = 2^e cells under prefix XOR, swept with a carry u(t), puts
out  out(t) = out(t - N) xor u(t).  So a sweep that starts with carry 1
flips the command of its own slot, for good. Checked on random registers and
random carry streams.

    python3 delay.py
"""
import random

rng = random.Random(54)
checked = 0
for e in range(0, 7):
    n = 2 ** e
    for _ in range(40):
        reg = [rng.randint(0, 1) for _ in range(n)]
        carry = [rng.randint(0, 1) for _ in range(6 * n)]
        out = []
        for u in carry:
            acc = u
            for i, c in enumerate(reg):
                acc ^= c
                reg[i] = acc
            out.append(acc)
        for t in range(n, len(out)):
            assert out[t] == out[t - n] ^ carry[t], (n, t)
            checked += 1
print('out(t) = out(t - N) xor carry(t): holds at', checked, 'sweeps, N = 1 .. 64')
