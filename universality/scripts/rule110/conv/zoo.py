"""Random converters in the front's stream, classified by slot.

Junk: one blob of J cells (J drawn from a range), or two blobs (sizes and a
gap drawn from ranges), inserted d cells past the front's pattern.  After T
steps the converter is the first non-stream object; its output is the run
of A-family objects right of it (single A's 'A', A^2 'A~w12..', ...).
Per seed: the converter's x, the output's least period in objects, the word
(object names and, between single A's, gap classes, arrival order), the
number n of front objects eaten per period (n = 3 * spacing / 160) and, for
an all-single-A word, whether it is a closed walk of Gamma (pluggable).

python3 -I zoo.py STATE MODE SEED0 N T [workers]   MODE: 1:J0:J1 or 2:J0:J1:G0:G1
"""
import os
import sys
import random
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import convlib as C


def junk(mode, seed):
    rnd = random.Random(seed)
    p = [int(z) for z in mode.split(':')]
    if p[0] == 1:
        J = rnd.randint(p[1], p[2])
        return ''.join(rnd.choice('01') for _ in range(J))
    J1 = rnd.randint(p[1], p[2])
    J2 = rnd.randint(p[1], p[2])
    g = rnd.randint(p[3], p[4])
    e = (C.ES * (g // 14 + 2))[:g]          # ether-ish spacer (phase broken by the blobs anyway)
    return (''.join(rnd.choice('01') for _ in range(J1)) + e +
            ''.join(rnd.choice('01') for _ in range(J2)))


def short(name):
    if name == 'A':
        return 'A'
    if name.startswith('A~w'):
        return 'a' + name[3:].split('#')[0]
    return name


def classify(state, jk, T):
    row, i = C.make(state, jk, L=T // 2 + 6000)
    snaps, n = C.evolve(row, [T])
    ids = C.snap(snaps[T], n, T, i - T // 2 - 400)
    k = 0
    while k < len(ids) and C.is_stream(ids[k][0]):
        k += 1
    if k >= len(ids):
        return None, 'none', ()
    x_conv = ids[k][2][0] - i
    if x_conv > 0:
        return x_conv, 'flows', ()
    # output: A-family run starting at the first A-family object after k
    # that is followed by >= 5 more A-family objects
    def afam(z):
        return z[0] == 'A' or (z[0].startswith('A~w') and not C.is_stream(z[0])) or z[0] in ('A4', 'A2s', 'A3s', 'A4s')
    j = k
    while j + 6 <= len(ids) and not all(afam(z) for z in ids[j:j + 6]):
        j += 1
    run = []
    while j < len(ids) and afam(ids[j]) and ids[j][1] is not None:
        run.append(ids[j])
        j += 1
    pre = tuple(short(z[0]) for z in ids[k:k + 5])
    if len(run) < 8:
        return x_conv, 'no-run', pre
    toks = []
    sp = []
    for (n1, v1, _), (n2, v2, _) in zip(run, run[1:]):
        g = (v2[0] - v1[0], v2[1] - v1[1])
        p = (2 * g[0] - 3 * g[1])
        toks.append((short(n1), p % 252))
        sp.append(g[1] - 2 * g[0] / 3)
    m = None
    for mm in range(1, 31):
        L = min(len(toks), max(3 * mm, 24))
        if L >= 2 * mm + 1 and all(toks[t] == toks[t + mm] for t in range(L - mm)):
            m = mm
            break
    if m is None:
        return x_conv, 'aperiodic', pre
    per = toks[:m][::-1]           # arrival order
    s = sum(sp[:m])
    nn = round(3 * s / 160, 2)
    allA = all(t[0] == 'A' for t in per)
    ks = []
    for name, p in per:
        q = p % 84
        ks.append(str((q - 10) // 14) if q % 14 == 10 else '?')
    word = ''.join(ks) if allA else ' '.join('%s%s' % (name, kk) for (name, p), kk in zip(per, ks))
    good = None
    if allA and '?' not in ks:
        good = C.closed_walk(C.necklace(tuple(int(c) for c in ks)))
    return x_conv, 'ok', (m, nn, word, good)


def one(args):
    state, mode, seed, T = args
    try:
        x, kind, info = classify(state, junk(mode, seed), T)
    except Exception as e:      # noqa: BLE001
        return (state, seed, 'err', str(e)[:80])
    return (state, seed, x, kind, info)


if __name__ == '__main__':
    state = int(sys.argv[1])
    mode = sys.argv[2]
    s0, N, T = (int(a) for a in sys.argv[3:6])
    workers = int(sys.argv[6]) if len(sys.argv) > 6 else 6
    jobs = [(state, mode, s, T) for s in range(s0, s0 + N)]
    with Pool(workers) as pool:
        for r in pool.imap_unordered(one, jobs, chunksize=4):
            print('\t'.join(map(str, r)), flush=True)
