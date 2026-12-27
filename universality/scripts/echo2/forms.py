# 2-Echo Tag in three forms, and checks that they are one system.
#   echo:    program of bits, queue of bits; a 1 appends two copies of the program bit
#   uniform: cyclic tag whose productions are all two bits (on the halved queue)
#   letters: queue over o a b d (pairs 00 01 10 11), program of two tracks X, Y
import random
def echo_run(p, q, steps):
    """Run the echo form for `steps` removals; return (queue, t) or (None, t) on halt."""
    q = list(q); t = 0
    while t < steps:
        if not q: return None, t
        b = q.pop(0)
        if b: q += [p[t % len(p)]] * 2
        t += 1
    return q, t
def uni_gen(P, y, psi):
    """One generation of uniform-2 cyclic tag: P is a list of pairs."""
    out = []
    for i, b in enumerate(y):
        if b: out += list(P[(psi + i) % len(P)])
    return out, psi + len(y)
LET = {'o': (0, 0), 'a': (0, 1), 'b': (1, 0), 'd': (1, 1)}
NAME = {v: k for k, v in LET.items()}
def let_gen(X, Y, w, s):
    """One generation of the letter form: w a string over oabd, X and Y strings."""
    out = []
    for i, c in enumerate(w):
        j = (s + i) % len(X)
        if c in 'bd': out.append(X[j])
        if c in 'ad': out.append(Y[j])
    return ''.join(out), s + len(w)
def bits(w): return [x for c in w for x in LET[c]]
def letters(y): return ''.join(NAME[(y[i], y[i + 1])] for i in range(0, len(y), 2))
def dbl(y): return [x for b in y for x in (b, b)]
if __name__ == '__main__':
    rng = random.Random(1); n_e = n_l = 0
    for _ in range(400):
        L = rng.choice([2, 4, 6, 8, 12])
        p = [rng.randint(0, 1) for _ in range(L)]
        y = [rng.randint(0, 1) for _ in range(rng.randint(1, 9))]
        P = [(p[2 * j], p[2 * j + 1]) for j in range(L // 2)]
        # echo on the doubled queue against generations of the uniform form
        q, t, psi, cur = dbl(y), 0, 0, y
        for g in range(6):
            q2, _ = echo_run(p[t % L:] + p[:t % L], q, len(q))
            nxt, psi = uni_gen(P, cur, psi)
            if (q2 or []) != dbl(nxt): raise SystemExit("echo differs from uniform")
            t += len(q); q, cur = dbl(nxt), nxt
            if not cur or len(cur) > 4000: break
        n_e += 1
        # uniform against letters: needs an even period in pairs and an even start
        if (L // 2) % 2 == 0:
            X = ''.join(NAME[P[2 * s]] for s in range(L // 4)); Y = ''.join(NAME[P[2 * s + 1]] for s in range(L // 4))
            w = ''.join(rng.choice('oabd') for _ in range(rng.randint(1, 6))); cur, psi, s = bits(w), 0, 0
            for g in range(6):
                cur, psi = uni_gen(P, cur, psi); w, s = let_gen(X, Y, w, s)
                if cur != bits(w): raise SystemExit("uniform differs from letters")
                if len(w) > 3000: break
            n_l += 1
    print("echo = uniform-2 cyclic tag on %d random systems; uniform = letters on %d" % (n_e, n_l))
