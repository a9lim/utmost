"""Section 5 of v37b-medium.md: V37b at mean 2 (P = 2^k, sigma = 2P).

`gens` runs generation by generation and returns each generation as the list
of its a, with the phase of its first group, or the reason it stopped.
`survey` classifies random runs: halt, empty, cycle (a generation repeats
with its phase), or still running with the length of the last generation.
`show` prints a space-time diagram: one generation a line, a = 0 as '.',
1 as '-', 2 as '2', 3+ as '#', with the phase of the first group.

    python3 mean2.py survey P NPROG TRIES GENS [seed]
    python3 mean2.py show QS WORD P0 GENS [TAIL]   (WORD: a values, comma-separated)
"""
import random
import sys


def gens(qs, groups, tail, p0, ngen, cap=20000):
    P = len(qs)
    cur, pend, ptr = list(groups), tail, p0
    out = [(ptr % P, tuple(cur), pend)]
    seen = {(ptr % P, tuple(cur), pend): 0}
    for g in range(1, ngen + 1):
        nxt = []
        npend = pend
        # the trailing s of the previous generation precede the first new t
        for a in cur:
            q = qs[ptr % P]
            ptr += 1
            if a > q:
                return out, ('halt', g)
            x = q - a
            if x >= 1:
                nxt.append(npend)
                nxt.extend([0] * (x - 1))
                npend = 1
            else:
                npend += 1
        if not nxt:
            return out, ('empty', g)
        cur, pend = nxt, npend
        key = (ptr % P, tuple(cur), pend)
        out.append(key)
        if key in seen:
            return out, ('cycle', seen[key], g)
        seen[key] = g
        if len(cur) > cap:
            return out, ('cap', g)
    return out, ('run', len(cur))


def survey(P, nprog, tries, ngen, seed=1):
    from collections import Counter
    rng = random.Random(seed)
    tot = Counter()
    for _ in range(nprog):
        while True:
            cuts = sorted(rng.randint(0, 2 * P) for _ in range(P - 1))
            qs = [b - a for a, b in zip([0] + cuts, cuts + [2 * P])]
            if qs != [2] * P:
                break
        c = Counter()
        lens = []
        for _ in range(tries):
            X0 = rng.randint(1, 16)
            groups = [rng.choice((0, 1, 1, 1, 2)) for _ in range(X0)]
            out, end = gens(qs, groups, 1, rng.randrange(P), ngen)
            c[end[0]] += 1
            if end[0] == 'run':
                lens.append(end[1])
        tot.update(c)
        print(qs, dict(c), 'running lengths', sorted(lens)[-5:], flush=True)
    print('total', dict(tot))


def show(qs, groups, p0, ngen, tail=1, width=160):
    out, end = gens(qs, groups, tail, p0, ngen)
    sym = {0: '.', 1: '-', 2: '2'}
    for ph, cur, pend in out:
        s = ''.join(sym.get(a, '#') for a in cur)
        print(f'{ph:3d} {len(cur):5d} {s[:width]}')
    print(end)


if __name__ == '__main__':
    if sys.argv[1] == 'survey':
        P, nprog, tries, ngen = map(int, sys.argv[2:6])
        seed = int(sys.argv[6]) if len(sys.argv) > 6 else 1
        survey(P, nprog, tries, ngen, seed)
    else:
        qs = [int(c) for c in sys.argv[2].split(',')]
        groups = [int(c) for c in sys.argv[3].split(',')]
        p0, ngen = int(sys.argv[4]), int(sys.argv[5])
        tail = int(sys.argv[6]) if len(sys.argv) > 6 else 1
        show(qs, groups, p0, ngen, tail)
