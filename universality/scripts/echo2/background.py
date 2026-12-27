# The identity background of 2-Echo Tag, in letters (see forms.py):
# with X = b and Y = a everywhere, every word over a, b comes back unchanged.
# Checks of what a change at one phase then does.
import random
from forms import let_gen, bits, uni_gen, NAME
def run(X, Y, w, s, n):
    out = [w]
    for _ in range(n):
        w, s = let_gen(X, Y, w, s); out.append(w)
    return out
rng = random.Random(2)
M = 12
# 1. Static memory: any word over a, b is a fixed point, at any length and start phase.
for _ in range(200):
    w = ''.join(rng.choice('ab') for _ in range(rng.randint(1, 40)))
    assert run('b' * M, 'a' * M, w, rng.randrange(M), 5)[-1] == w
print("1. X = b, Y = a: 200 words over a, b unchanged after 5 generations")
# In echo bits this background is the program 1001 repeated.
p = [1, 0, 0, 1]; P = [(1, 0), (0, 1)]
y = bits('abbabaab'); z, _ = uni_gen(P, y, 0); assert z == y
print("   as an echo program: 1001")
# 2. Removal is seen two generations later, by everything behind it, and for good.
Y = list('a' * M); Y[3] = 'o'; Y = ''.join(Y)          # an a read at phase 3 dies
w = 'bbbabbbbbbbb'                                      # length 12 = M, the a at phase 3
h = run('b' * M, Y, w, 0, 3)
print("2. conditional removal:", ' -> '.join(h))
assert h[1] == 'bbbobbbbbbbb' and h[2] == 'b' * 11 and h[3] == 'b' * 11
# after it the queue is one short: every letter meets the program one phase earlier each generation
# 3. A d on X = d is a source: one letter of Y each generation, newest next to it.
h = run('d' * M, 'a' * M, 'd', 0, 4)
print("3. generator:", ' -> '.join(h))
assert h[4] == 'daaaa'
# 4. Doubling bound: a generation with K ones has 2K bits next; equality of width only at density 1/2.
for _ in range(200):
    Pq = [(rng.randint(0, 1), rng.randint(0, 1)) for _ in range(8)]
    y = [rng.randint(0, 1) for _ in range(20)]
    z, _ = uni_gen(Pq, y, 0); assert len(z) == 2 * sum(y)
print("4. |next| = 2 * weight on 200 random systems")
