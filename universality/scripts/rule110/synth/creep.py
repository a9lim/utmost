"""Slow far-field return: an Ebar absorbed downstream of E3 becomes a
receiver loop (E8, a divider) that creeps back into E3 at about 0.006
cells per step.  Does that arrival ever upgrade E3 (to the (5) emitter or
T3, which E3 plus a second glider can make) rather than kill it?  If some
arrival distances upgrade it and a later far-field Ebar downgrades it again
(farfield.py: (5) -> E3 in 11 of 24), the converter is a toggle the
computation can set from afar.

E3 (state 3, C2) runs to T0; an Ebar at absorbing phase k is spliced G
cells right of it; the row runs to T0 + T1, classified every DT steps by the
output word right of the first non-stream object (zoo.py's reading).

python3 -I creep.py T0 T1 DT K G0 G1 dG       (history of one run per G)
python3 -I creep.py sweep T0 T1 K,K G0 G1 dG [workers]   (final kind only)
"""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
for sub in ('conv', 'map'):
    sys.path.insert(0, os.path.join(HERE, '..', sub))
import convlib as C          # noqa: E402
import period as PER         # noqa: E402
from zoo import short        # noqa: E402
from phased import phased    # noqa: E402
from r110 import GLIDERS     # noqa: E402


def word_of(xv, n, t, lo_guess):
    ids = C.snap(xv, n, t, lo_guess - 800)
    k = 0
    while k < len(ids) and C.is_stream(ids[k][0]):
        k += 1
    if k >= len(ids):
        return None, 'none'

    def afam(z):
        return z[0] == 'A' or (z[0].startswith('A~w') and not C.is_stream(z[0]))
    j = k
    while j + 6 <= len(ids) and not all(afam(z) for z in ids[j:j + 6]):
        j += 1
    run = []
    while j < len(ids) and afam(ids[j]) and ids[j][1] is not None:
        run.append(ids[j]); j += 1
    pre = ' '.join(short(z[0]) for z in ids[k:j][:4])
    if len(run) < 8:
        return ids[k][2][0], 'no-run [%s]' % pre
    toks = []
    for (n1, v1, _), (n2, v2, _) in zip(run, run[1:]):
        g = (v2[0] - v1[0], v2[1] - v1[1])
        toks.append((short(n1), (2 * g[0] - 3 * g[1]) % 84))
    for m in range(1, 13):
        L = min(len(toks), max(3 * m, 12))
        if L >= 2 * m + 1 and all(toks[q] == toks[q + m] for q in range(L - m)):
            per = toks[:m][::-1]
            ks = ''.join(str((p - 10) // 14) if (nm == 'A' and p % 14 == 10) else nm + '?' for nm, p in per)
            return ids[k][2][0], '(%s) [%s]' % (ks, pre)
    return ids[k][2][0], 'aperiodic [%s]' % pre


def skeleton(xv, n, t, lo_guess, span=3000):
    """Non-stream, non-A objects from the first non-stream object on (x
    relative to it), and the output word right of the last of them."""
    ids = C.snap(xv, n, t, lo_guess - 800)
    k = 0
    while k < len(ids) and C.is_stream(ids[k][0]):
        k += 1
    if k >= len(ids):
        return 'none', None
    x0 = ids[k][2][0]
    sk = []
    lastj = k
    for j in range(k, len(ids)):
        nm, v, ab = ids[j]
        if ab[0] - x0 > span:
            break
        if nm != 'A' and not C.is_stream(nm):
            if sk and ab[0] - x0 - sk[-1][1] < 120:
                continue          # parts of one converter
            sk.append((short(nm), ab[0] - x0))
            lastj = j
    return sk, x0


def main():
    T0, T1, DT, K, G0, G1, dG = (int(a) for a in sys.argv[1:8])
    row, i = C.make(3, GLIDERS['C2'], L=T1 + G1 + 3000)
    snaps, n = C.evolve(row, [T0])
    xv0 = snaps[T0]
    lo, hi, ids = PER.locate(xv0, n, T0, i)
    As = [ab[0] for nm, v, ab in ids if nm == 'A' and ab[0] > hi]
    W = xv0.bit_length(); s = format(xv0, '0%db' % W); x_lo = n - W
    w = phased('Ebar', K)
    for G in range(G0, G1 + 1, dG):
        j = hi + G - x_lo
        while not (s[j:j + 14] == C.ES and all(abs(x_lo + j - a) > 40 and abs(x_lo + j + len(w) - a) > 40 for a in As)):
            j += 1
        x = int(s[:j] + w + s[j:], 2); n1 = n + len(w)
        hist = []
        t = T0
        last = None
        while t < T0 + T1:
            for _ in range(DT):
                x = C.stepw(x)
            t += DT
            sk, x0 = skeleton(x, n1, t, int(lo - 0.09 * (t - T0)))
            sig = len(sk) if isinstance(sk, list) else sk
            if sig != last or t >= T0 + T1:
                pos, wd = word_of(x, n1, t, int(lo - 0.09 * (t - T0)))
                hist.append('%d:%s %s' % (t - T0, sk, wd))
                last = sig
        print('G=%d (at +%d)' % (G, x_lo + j - hi), ' | '.join(hist), flush=True)




PERIODS = {'E3': (213, -18), '(5)': (695, -70), 'T3': (1582, -172), 'E8': (1704, -155)}


def final_kind(x, n1, t, lo_guess):
    """Name of the first non-stream object by its exact period, or what it is."""
    ids = C.snap(x, n1, t, lo_guess - 1500)
    k = 0
    while k < len(ids) and C.is_stream(ids[k][0]):
        k += 1
    if k >= len(ids):
        return 'none', None
    x0 = ids[k][2][0]
    names = []
    for nm, (pt, px) in PERIODS.items():
        y = x
        for _ in range(pt):
            y = C.stepw(y)
        import farfield as FF
        if FF.window(y, n1, x0 - 60 + px, x0 + 200 + px) == FF.window(x, n1, x0 - 60, x0 + 200):
            names.append(nm)
    sk, _ = skeleton(x, n1, t, lo_guess)
    return (names[0] if names else 'other'), sk


def sweep_one(args):
    T0, T1, K, G = args
    row, i = C.make(3, GLIDERS['C2'], L=T1 + G + 3000)
    snaps, n = C.evolve(row, [T0])
    xv0 = snaps[T0]
    lo, hi, ids = PER.locate(xv0, n, T0, i)
    As = [ab[0] for nm, v, ab in ids if nm == 'A' and ab[0] > hi]
    W = xv0.bit_length(); s = format(xv0, '0%db' % W); x_lo = n - W
    w = phased('Ebar', K)
    j = hi + G - x_lo
    while not (s[j:j + 14] == C.ES and all(abs(x_lo + j - a) > 40 and abs(x_lo + j + len(w) - a) > 40 for a in As)):
        j += 1
    x = int(s[:j] + w + s[j:], 2); n1 = n + len(w)
    for _ in range(T1):
        x = C.stepw(x)
    kind, sk = final_kind(x, n1, T0 + T1, int(lo - 0.088 * T1))
    return K, G, x_lo + j - hi, kind, sk


if __name__ == '__main__':
    if sys.argv[1] == 'sweep':
        # creep.py sweep T0 T1 KS G0 G1 dG [workers]
        from multiprocessing import Pool
        T0, T1 = int(sys.argv[2]), int(sys.argv[3])
        KS = [int(c) for c in sys.argv[4].split(',')]
        G0, G1, dG = (int(a) for a in sys.argv[5:8])
        wk = int(sys.argv[8]) if len(sys.argv) > 8 else 6
        jobs = [(T0, T1, K, G) for K in KS for G in range(G0, G1 + 1, dG)]
        from collections import Counter
        tally = Counter()
        with Pool(wk) as pool:
            for r in pool.imap(sweep_one, jobs):
                print(*r, flush=True)
                tally[r[3]] += 1
        print(dict(tally))
    else:
        main()
