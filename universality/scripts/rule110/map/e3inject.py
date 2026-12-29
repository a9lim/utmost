"""E3 settled first, then a left-mover injected into its clean output stream.

State-STATE front + C2@200 run T0 steps; the left-mover X (phase k, see
phased.py) is spliced into an ES-phase ether window G cells right of E3
(clear of the stream's As), then the row runs T1 more steps.  Report: is the
first non-stream object still periodic with E3's period (213, -18) (or E5's
(331, -46)), did raw stream objects (width 2) get past it, what else is
right of it, and where X went.

python3 -I e3inject.py STATE X K G T0 T1 [nrep]
"""
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'left'))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from chain import build_chain
from r110 import from_str, to_str, step, ES
from probe import classify, defects
from phased import phased
from collections import Counter

PER = {3: (213, -18), 4: (331, -46)}


def evolve(s, T, keep=()):
    W = len(s); x = from_str(s); mask = (1 << W) - 1
    snaps = {}
    for t in range(T + 1):
        if t in keep:
            snaps[t] = to_str(x, W)
        if t < T:
            x = step(x, mask)
    return to_str(x, W), snaps


def gadget_at(rows, t, lo, hi):
    out = classify(rows, t, 30, lo, hi)
    for a, w, n in out:
        if not (w == 2 or (n == 'A' and w in (6, 12))):
            return a, w, n, out
    return None, None, None, out


def periodic(rows, t, c, per, R=60):
    dt, dx = per
    return all(rows[tt + dt][c + dx - R:c + dx + R] == rows[tt][c - R:c + R] for tt in (t, t + 7))


def one(st, X, k, G, T0, T1):
    D = 700
    L = 2 * (T0 + T1) + 600
    row, pos = build_chain(st, D, [('C2', 200)], L)
    pad = T0 + T1 + 40
    s = '0' * pad + row + '0' * 40
    r0, snaps = evolve(s, T0, keep={T0 - 30, T0})
    g, gw, gn, out = gadget_at(snaps, T0, pad + D - 200 - T0 // 2, len(s) - T0 - 60)
    xC = pad + pos[0]
    exp = xC + PER[st][1] / PER[st][0] * T0
    if abs(g - exp) > 150:
        raise SystemExit('gadget found at %d, E3 predicted at %d' % (g - xC, exp - xC))
    As = [a for a, w, n in out if n == 'A' and a > g]
    target = g + G
    i = target
    while not (r0[i:i + 14] == ES and all(abs(i - a) > 40 and abs(i + 63 - a) > 40 for a in As)):
        i += 1
    w = phased(X, k)
    s1 = r0[:i] + w + r0[i:]
    T = T1
    per = PER[st]
    t1 = T - 400
    keep = {t1 - 30, t1, t1 + 7, t1 + per[0], t1 + per[0] + 7}
    _, rows = evolve(s1, T, keep=keep)
    # gadget near its predicted position
    v = per[1] / per[0]
    lo = g + int(v * T) - 400
    g2, gw2, gn2, out2 = gadget_at(rows, T - 400, lo, len(s1) - T - 60)
    alive = g2 is not None and abs(g2 - (g + v * (T - 400))) < 300 and periodic(rows, T - 400, g2, per)
    raw = sum(1 for a, w2, n in out2 if n == 'A' and w2 == 2 and g2 is not None and a > g2 + 50)
    rest = [(a - g2, w2, n) for a, w2, n in out2 if g2 is not None and a > g2 and not (n == 'A' and w2 in (2, 6))]
    info = None if g2 is None else (int(g2 - (g + v * (T - 400))), gw2, gn2)
    return alive, raw, rest[:5], (i - g, info)


if __name__ == '__main__':
    st, X, K, G, T0, T1 = sys.argv[1], sys.argv[2], *map(int, sys.argv[3:7])
    st = int(st)
    nrep = int(sys.argv[7]) if len(sys.argv) > 7 else 1
    tally = Counter()
    for k in range(K):
        for r in range(nrep):
            alive, raw, rest, off = one(st, X, k, G + 97 * r, T0, T1)
            key = ('alive' if alive else 'not periodic') + (' raw-passed' if raw else '') + (' +objects' if rest else '')
            tally[key] += 1
            print(k, off, key, rest, flush=True)
    print(dict(tally))
