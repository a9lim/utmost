"""Local search around a known converter: every 1- and 2-bit mutation of a
junk string (and optionally 3-bit ones), run in the front's stream, output
classified.

Per mutant: the converter's left edge at T (velocity ~ x / T), the newest
single-A run right of it, its least period m and necklace (arrival order),
n from the mean spacing (n = 3 m s / 160), and whether the necklace is a
closed walk of Gamma.

python3 -I mutate.py STATE SEED J T [maxflips] [workers]  > out.tsv
"""
import os
import sys
from itertools import combinations
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import convlib as C


def classify(state, junk, T, L=None):
    L = L or (T // 2 + 6000)
    row, i = C.make(state, junk, L=L)
    snaps, n = C.evolve(row, [T])
    ids = C.snap(snaps[T], n, T, i - T // 2 - 400)
    k = 0
    while k < len(ids) and C.is_stream(ids[k][0]):
        k += 1
    if k >= len(ids):
        return None, 'stream-only', ()
    x_conv = ids[k][2][0] - i
    # newest single-A run: first run of >= 4 A's after the converter
    j = k
    while j < len(ids) and not (ids[j][0] == 'A' and len(ids[j:j + 4]) == 4 and all(z[0] == 'A' for z in ids[j:j + 4])):
        j += 1
    run = []
    while j < len(ids) and ids[j][0] == 'A':
        run.append(ids[j])
        j += 1
    pre = tuple(z[0] for z in ids[k:k + 6])
    if len(run) < 8:
        return x_conv, 'no-run', pre
    ks = []
    sp = []
    for (_, v1, ab1), (_, v2, ab2) in zip(run, run[1:]):
        g = (v2[0] - v1[0], v2[1] - v1[1])
        p = (2 * g[0] - 3 * g[1]) % 84
        ks.append((p - 10) // 14 if p % 14 == 10 else -1)
        sp.append(g[1] - 2 * g[0] / 3)
    m = C.least_period(ks[:min(len(ks), 48)], need=2)
    if m is None:
        return x_conv, 'aperiodic', tuple(ks[:12])
    word = tuple(ks[:m][::-1])
    s = sum(sp[:m]) / m
    nn = round(3 * m * s / 160, 2)
    neck = C.necklace(word)
    return x_conv, 'ok', (neck, m, nn, C.closed_walk(neck))


def one(args):
    state, junk, T, tag = args
    try:
        x, kind, info = classify(state, junk, T)
    except Exception as e:          # noqa: BLE001
        return (tag, 'err', str(e)[:60])
    return (tag, x, kind, info)


if __name__ == '__main__':
    state = int(sys.argv[1])
    seed, J, T = (int(a) for a in sys.argv[2:5])
    maxf = int(sys.argv[5]) if len(sys.argv) > 5 else 2
    workers = int(sys.argv[6]) if len(sys.argv) > 6 else 6
    base = C.rand_junk(seed, J)
    jobs = [(state, base, T, 'base')]
    for f in range(1, maxf + 1):
        for pos in combinations(range(J), f):
            jj = list(base)
            for p in pos:
                jj[p] = '1' if jj[p] == '0' else '0'
            jobs.append((state, ''.join(jj), T, 'flip' + ','.join(map(str, pos))))
    with Pool(workers) as pool:
        for r in pool.imap_unordered(one, jobs, chunksize=2):
            print('\t'.join(map(str, r)), flush=True)
