"""An E1 or E2 from the dark side onto the C2 plug, inside a pluggable stream.

Left to right: ether, K single A's of class k (fixed-time spacing S), a C2
(the plug), an E1/E2 (time-phase je) gapE cells further, a W wall 40 cells
beyond.  The E runs left into the plug, which by then is somewhere in its
7-A turn (C2 C1 F Ebar E2 E1 D1).  At the C1 phase the catalog's
C1 + E -> C2 D2 (A) is one of two classes; the question is whether it fires
eventD inside the stream, and what the other phases do.

Placements: je = 0..14 and gapE stepped by 14 over one turn, so each E
world line (mod the E's period) arriving within a turn once.  The plug's
phase at the E's arrival is read off a control run without the E (the
object at the plug when the E's left edge comes within 12 cells of it).

Outcome per placement: 'fire' (eventD, time), 'kept' (no fire, and nothing
reaches a probe 15 cells left of the wall from arrival + 1500 to the end of
the train: the plug absorbed the E and still plugs), 'leak' (otherwise).

python3 -I plugE.py K k S E     e.g.  plugE.py 60 4 60 E1
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from collections import Counter, defaultdict
import plib
from plib import st, place_right, uniform_stream, finite_row, Run


def build(K, k, S, E, je, gapE, wall_gap=40):
    items = uniform_stream(k, S, K)
    vA = items[-1][1]
    vC = place_right('A', vA, 'C2', 0, 30)
    items.append(('C2', vC))
    vE = None
    if E:
        vE = place_right('C2', vC, E, je, gapE, t0=max(vC[0], je))
        items.append((E, vE))
    t0 = max(v[0] for g, v in items)
    return items, vC, vE, t0


def timeline(K, k, S, span, every=3):
    """Control: the plug's objects [(t, [(name, a, b)])] without an E."""
    items, vC, _, t0 = build(K, k, S, None, 0, 0, wall_gap=span + 80)
    row, xc = finite_row(items, t0, lead=300, wall_gap=span + 80)
    r = Run(row, xc, t0)
    a, b = st.core_at('C2', vC, t0)
    out = []
    T_end = int(1.5 * (K - 2) * S) - 50
    while r.t - t0 < T_end:
        ids = r.identify(a - 400, margin=5)
        objs = [(n, rng[0], rng[1], v) for n, v, rng in ids
                if rng[0] > a - 300 and n != 'A']
        out.append((r.t, objs))
        r.step(every)
    return out, r.fire


def hit_time(K, k, S, E, je, gapE, every=3):
    """First time the E (its world line vE) is no longer identified."""
    items, vC, vE, t0 = build(K, k, S, E, je, gapE)
    row, xc = finite_row(items, t0, lead=300, wall_gap=40)
    r = Run(row, xc, t0)
    ce = st.canon(E, vE)
    a, b = st.core_at('C2', vC, t0)
    while True:
        ids = r.identify(a - 400, margin=5)
        if not any(n == E and v == ce for n, v, rng in ids):
            return r.t, vE
        r.step(every)


def phase_at(tl, t, E, vE):
    """The plug's state in the control at time t: the object nearest the E,
    and for a C1 its collision class with the E."""
    best = None
    for tt, objs in tl:
        if tt >= t - 3:
            best = objs
            break
    if not best:
        return None, None
    o = max(best, key=lambda o: o[2])
    cls = None
    if o[0] in ('C1', 'C2', 'F', 'D1') and o[3] is not None:
        cls = st.klass(o[0], o[3], E, vE)
    return o[0], cls


def one(K, k, S, E, je, gapE, wall_gap=40):
    items, vC, vE, t0 = build(K, k, S, E, je, gapE, wall_gap)
    row, xc = finite_row(items, t0, lead=300, wall_gap=wall_gap)
    r = Run(row, xc, t0)
    T_end = int(1.5 * (K - 2) * S) - 50
    probe = xc - 15
    # E arrival is within ~ 3.75 * (gapE + 60) steps
    t_quiet = int(3.75 * (gapE + 60)) + 1500
    hist = []
    passes = 0
    while r.t - t0 < T_end:
        hist.append(r.cell3(probe))
        r.step()
        if r.fire is not None:
            return 'fire', r.fire - t0
        n = len(hist)
        if n > t_quiet and n > 8 and hist[-1] != hist[-8]:
            passes += 1
    return ('kept' if passes == 0 else 'leak'), passes


if __name__ == '__main__':
    K, k, S, E = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    turn = int(7 * 1.5 * S / 3.75) + 28
    gaps = list(range(30, 30 + turn, 14))
    span = gaps[-1] + 40
    tl, cf = timeline(K, k, S, span)
    print('control fire:', cf)
    by_phase = defaultdict(Counter)
    tot = Counter()
    for je in range(15):
        for gapE in gaps:
            items, vC, vE, t0 = build(K, k, S, E, je, gapE)
            ta, _ = hit_time(K, k, S, E, je, gapE)
            ph, cls = phase_at(tl, ta, E, vE)
            ph = '%s%s' % (ph, '' if cls is None else str(cls))
            out, val = one(K, k, S, E, je, gapE)
            by_phase[ph][out] += 1
            tot[out] += 1
            if out == 'fire':
                print('  fire je=%d gapE=%d arrival t=%s at %s, fire t=%d' % (je, gapE, ta, ph, val))
    print('k=%d S=%d %s: %d placements: %s' % (k, S, E, sum(tot.values()), dict(tot)))
    for ph in sorted(by_phase, key=str):
        print('   arriving at %-12s %s' % (ph, dict(by_phase[ph])))
