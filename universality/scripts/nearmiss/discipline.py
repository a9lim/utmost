"""Re-screen the legit neighbours of the half-push parity-queue tables
(FH73, T37PQ) on programs that keep upstream's discipline: as delivered,
the commands are a cycle of groups 1^k 0 0 (k >= 1 pops, then the two half
pushes of a push), and the queue starts as words 1 and 0 1 with an odd
number of zeros (as after any push). A halt that random programs reach in
ordinary use may be one that such programs never meet.

    python3 discipline.py out/FH73--two.json FH73
"""
import json
import random
import sys

import infer as IF
import layouts as LY
import refs as RF
import tm
from nbhd import LAYOUT, SYMS


def disciplined(s):
    n = len(s)
    if 0 not in s or 1 not in s:
        return False
    # rotate to start after a 0 0
    for r in range(n):
        t = s[r:] + s[:r]
        if t[-2:] == [0, 0] and t[0] == 1:
            break
    else:
        return False
    i = 0
    while i < n:
        k = 0
        while i < n and t[i] == 1:
            i += 1
            k += 1
        if k == 0 or t[i: i + 2] != [0, 0]:
            return False
        i += 2
    return True


def programs(L, parent_spec, rng, want=150, tries=20000):
    """Registers whose delivered command cycle (on the parent) is disciplined."""
    tab, nst, nsym = tm.parse(parent_spec)
    M = tm.Machine(tab, nst, nsym)
    out = []
    for _ in range(tries):
        e = rng.randint(2, 4)
        c = [int(rng.random() < 0.65) for _ in range(2 ** e)]
        word = L.random_word(rng, 30)
        recs, end = LY.run(M, L, c, word, limit=3 * len(c))
        s = [x[0] for x in recs]
        if len(s) == 3 * len(c) and all(s[i] == s[i % len(c)] for i in range(len(s))) and disciplined(s[:len(c)]):
            out.append(c)
            if len(out) >= want:
                break
    return out


def words(L, rng, n):
    """Queues as words 1 / 0 1 (s / t on the (3, 7) letters; upper case first)
    with an odd number of zeros."""
    while True:
        w = [rng.randint(0, 1) for _ in range(n)]   # 1 = word 0 1
        if sum(w) % 2 == 1:
            break
    if L.name == '(7, 3)':
        return [b for x in w for b in ((1, 2) if x else (2,))]   # raw 1 = bit 0, 2 = bit 1
    return [5 + w[0]] + [3 + x for x in w[1:]]


def main():
    path, parent = sys.argv[1], sys.argv[2]
    L, P = LAYOUT[parent]
    rng = random.Random(3)
    progs = programs(L, P[parent], rng)
    print(f'{len(progs)} disciplined programs found')
    insts = [(c, words(L, rng, rng.randint(3, 14))) for c in progs for _ in range(2)]
    groups = json.load(open(path))
    leg = [g for g in groups if g['legit']]
    syms = SYMS[L.name]
    pm = tm.Machine(*tm.parse(P[parent]))
    precs, pends = [], []
    for c, w in insts:
        r, e = LY.run(pm, L, c, w)
        precs += r
        pends.append(e)
    ref = RF.from_rules(IF.infer(precs, pends, syms), syms)
    found = 0
    for g in leg:
        tab, nst, nsym = tm.parse(g['example'])
        M = tm.Machine(tab, nst, nsym)
        bad = halts_long = halts_short = runs = 0
        for c, w in insts:
            recs, end = LY.run(M, L, c, w, limit=60)
            for cmd, q, q2 in recs:
                if ref(cmd, q) not in (None, q2):
                    bad += 1
            if end[0] == 'halt':
                if len(end[4]) <= 2:
                    halts_short += 1
                else:
                    halts_long += 1
            elif end[0] == 'broken' or (end[0] == 'runaway' and len(end[3]) > 1):
                bad += 1
            else:
                runs += 1
        if bad == 0 and halts_long == 0:
            found += 1
            print('SURVIVES', g['example'], g['edits'][:2], 'short halts', halts_short, 'runs', runs)
    print(f'{len(leg)} legit groups re-screened, {found} keep the parity queue and halt only near the empty queue')


if __name__ == '__main__':
    main()
