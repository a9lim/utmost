"""ais523's BIX Queue subset `a t fd` as two register commands.

BIX semantics (esolangs.org, "BIX Queue Subset"): a cyclic command queue, a
data queue of bits, a mode flag (i idle, b blocked, x extending).
  a  (idle):     halt if the data queue is empty; else dequeue; mode = x if 1 else b
  t  (b or x):   if x, enqueue 1
  fd (b or x):   if x, enqueue 0; mode = i
A legal program is (a t^k fd)+, i.e. cyclic tag whose productions are 1^k 0.

Two-command form (the front bit stays in the queue as the gate):
  T: if the queue is empty, halt; if front == 1, enqueue 1
  Z: if the queue is empty, halt; if front == 1, enqueue 0; dequeue the front
with the program k_1, k_2, ... written as T^(k_1) Z T^(k_2) Z ...
The claim checked here: the two agree at every production boundary, and halt
at the same production. So `a t fd` is a two-letter command stream, as Grill
Tag's is, and a prefix-XOR register can supply it.

python3 bix_atfd.py   (a second)
"""
import random


def bix(ks, q, max_prods):
    """Reference: run (a t^k fd) cyclically. Yields queue after each production."""
    q = list(q)
    out = []
    p = 0
    for _ in range(max_prods):
        k = ks[p % len(ks)]
        # a
        if not q:
            return out, ('halt', len(out))
        b = q.pop(0)
        mode = 'x' if b == 1 else 'b'
        for _ in range(k):  # t
            if mode == 'x':
                q.append(1)
        if mode == 'x':  # fd
            q.append(0)
        mode = 'i'
        out.append(tuple(q))
        p += 1
    return out, ('limit', len(out))


def two(ks, q, max_prods):
    """Two commands, the front as the gate."""
    q = list(q)
    out = []
    p = 0
    for _ in range(max_prods):
        k = ks[p % len(ks)]
        stream = ['T'] * k + ['Z']
        for c in stream:
            if not q:
                return out, ('halt', len(out))
            g = q[0]
            if c == 'T':
                if g == 1:
                    q.append(1)
            else:
                if g == 1:
                    q.append(0)
                q.pop(0)
        out.append(tuple(q))
        p += 1
    return out, ('limit', len(out))


def main():
    rng = random.Random(523)
    agree = halts = 0
    trials = 20000
    for _ in range(trials):
        L = rng.randint(1, 8)
        ks = [rng.randint(0, 4) for _ in range(L)]
        q = [rng.randint(0, 1) for _ in range(rng.randint(0, 10))]
        a, ea = bix(ks, q, 200)
        b, eb = two(ks, q, 200)
        assert a == b and ea == eb, (ks, q, ea, eb)
        agree += 1
        halts += ea[0] == 'halt'
    print(f'{agree} of {trials} runs agree at every production boundary; {halts} halt')


if __name__ == '__main__':
    main()
