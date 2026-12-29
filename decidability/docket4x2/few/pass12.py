"""#12 0LB---_1LC0RD_1LB0LA_1LC1RB from B:.*01[0]: one pass at a time. For each start word
(nearest first) print the outcome and, for a return, the new word as (changed prefix, kept tail,
head shift). Few lane, 4x2-few.md section 12."""
import itertools, sys, random
from collections import Counter
from visits import parse
tm = parse('0LB---_1LC0RD_1LB0LA_1LC1RB')
CL = ['100101']  # glider, nearest-first reversed below
def onepass(w, steps=100000):
    """w nearest first (w[0] = cell left of head). Returns ('halt'|'left'|'ret', newword, shift)."""
    tape = {-1 - i: int(c) for i, c in enumerate(w)}
    q, pos = 1, 0
    lo = -len(w)
    for t in range(steps):
        x = tape.get(pos, 0)
        a = tm[q, x]
        if a is None:
            return 'halt', None, None, t
        wr, d, nq = a
        tape[pos] = wr; pos += d; q = nq
        if pos < lo - 1 and all(tape.get(k, 0) == 0 for k in range(pos - 3, lo)):
            return 'left', None, None, t
        if q == 1 and pos >= 0 and tape.get(pos, 0) == 0 and not any(v for k, v in tape.items() if k > pos) \
                and tape.get(pos - 1, 0) == 1 and tape.get(pos - 2, 0) == 0:
            nw = ''.join(str(tape.get(k, 0)) for k in range(pos - 1, lo - 1, -1))
            return 'ret', nw, pos, t
    return 'run', None, None, steps
def split(w, nw):
    # common far-end suffix
    a, b = w[::-1], nw[::-1]
    k = 0
    while k < len(a) and k < len(b) and a[k] == b[k]:
        k += 1
    return nw[:len(nw) - k], len(w) - k
if __name__ == '__main__':
    L = int(sys.argv[1])
    c = Counter(); pre = Counter()
    for bits in itertools.product('01', repeat=L):
        w = '10' + ''.join(bits)
        r, nw, sh, t = onepass(w)
        c[r] += 1
        if r == 'ret':
            p, used = split(w, nw)
            pre[(p, sh)] += 1
    print(c)
    for (p, sh), n in sorted(pre.items(), key=lambda x: -x[1])[:40]:
        print(n, sh, p)
    print(len(pre), 'distinct changed prefixes')
