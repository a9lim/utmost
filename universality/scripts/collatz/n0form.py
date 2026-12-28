"""N0's system read generation by generation (notes: ../../collatz-route.md).

N0 (after-14x2.md 3.2): a run is k appends and a delete on the first bit b.
  b = 1, k >= 1: append 0 1^k        b = 0, k >= 1: append 1^k
  k = 0: delete a 0, halt on a 1.
Claim checked here: one generation (one pass over the queue, L runs, L the
queue length) writes

    concat over i of  ("0" if q[i] == 1 else "") + "1" * k[p + i]

and halts iff some q[i] == 1 meets k[p + i] == 0. So the 1s of the next
queue are the runs unfolded, its 0s mark where the old queue had 1s, and
every 0 written is followed by a 1.
"""
import random


def run_bits(prog, q, p, L):
    """Reference: L runs of N0, bit by bit. Returns (queue, p) or 'halt'."""
    q = list(q)
    P = len(prog)
    for _ in range(L):
        k = prog[p % P]
        b = q[0]
        if k == 0:
            if b == 1:
                return 'halt'
            q.pop(0)
        else:
            q += ([0, 1] if b == 1 else [1]) + [1] * (k - 1)
            q[0] = 0          # the append writes 0 on the first cell
            q.pop(0)
        p += 1
    return q, p


def predict(prog, q, p):
    P = len(prog)
    out = []
    for i, b in enumerate(q):
        k = prog[(p + i) % P]
        if b == 1 and k == 0:
            return 'halt'
        out += ([0] if b == 1 else []) + [1] * k
    return out, p + len(q)


def main(seed=1, trials=3000):
    rng = random.Random(seed)
    agree = halts = 0
    for _ in range(trials):
        P = rng.randint(1, 12)
        prog = [rng.choice([0, 0, 1, 2, 3]) for _ in range(P)]
        q = [rng.randint(0, 1) for _ in range(rng.randint(1, 10))]
        p = rng.randrange(P)
        for gen in range(6):
            if not q or len(q) > 3000:
                break
            a = run_bits(prog, q, p, len(q))
            b = predict(prog, q, p)
            assert a == b, (prog, q, p, a, b)
            if a == 'halt':
                halts += 1
                break
            agree += 1
            q, p = a
    print(f'{agree} generations agree, {halts} halts predicted exactly')


if __name__ == '__main__':
    main()
