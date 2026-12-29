#!/usr/bin/env python3
"""mvlp: `dflp.py`'s linear-programming rank search, for sweep ranks.

    mvlp.py MACHINE [--dfa COMP,...] [--events E,...] [--cross] [--plain]
            [--closed LINE] [--out CERTS] [--max-levels K] [-v]

`evlp.py` fixes the side vectors (feature automata) and finds each level's
`W` per class by linear programming; `dflp.py` adds position features (the
latch `p_S`, where the nearest `S` cell is, and the gap `y_S`). Both ask
every level list to be strict on every class transition. A sweep rank
(`utmost rank --sweep`, `Rank.sweep_ok`) asks less: a transition whose
target keeps moving the same way, off the frontier, needs only to be weak,
and the frontier level (`Rank.frontier_level`, ported here) appended at the
end makes the list an ordinary rank. Here each level is weak on every live
transition and strict on as many as it can; a level is useful when it is
strict on a transition that needs it, and the search ends when none needs
one. The certificate line, frontier level included, is the one
`utmost rank 4 2 --certs FILE` reads and checks again in Rust.

`--closed LINE` is evlp's: the first six fields of a certificate line give the
closed set, whose side automata join the components. `closed_line.py` makes
such a line from the closed set `utmost rank SPEC --lean X` prints, for a
machine whose rank the Rust search does not find (and so writes no line).

Components beyond evlp's and dflp's: `n4`..`n6` (dflp), and here `z2` (the
nearest two cells are equal, i.e. the last cell read ended a wall, and the
parity of cells since the last wall) and `par` (parity of cells read since
the first nonblank).
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import evlp  # noqa: E402
import dflp  # noqa: E402,F401  (installs dflp's features and side matrices into evlp)

M, N = evlp.M_STATES, evlp.N_SYMS

evlp.COMPONENTS['par'] = (0, lambda s, x: 0 if (s == 0 and x == 0) else (1 if s in (0, 2) else 2), None)
# since-wall parity: state 0 blank; else (last cell, parity of cells since last wall): 1 + 2*last + par
evlp.COMPONENTS['wp'] = (0, lambda s, x: 0 if (s == 0 and x == 0) else
                         (1 + 2 * x + 0 if (s == 0 or (s - 1) // 2 == x) else 1 + 2 * x + (1 - (s - 1) % 2)),
                         lambda s: 0 if s == 0 else (s - 1) // 2)


def _exact(K):
    """The nearest K cells exactly, blank beyond included: state 0 is the blank half,
    else (cells since the first nonblank, last K of them; whether more were read)."""
    def delta(s, x):
        if s == 0:
            return 0 if x == 0 else ((1,), False)
        bits, more = s
        nb = bits + (x,)
        if len(nb) > K:
            return (nb[-K:], True)
        return (nb, more)
    return (0, delta, lambda s: 0 if s == 0 else s[0][-1])


for _k in range(1, 7):
    evlp.COMPONENTS['e%d' % _k] = _exact(_k)


def _runlen(K):
    """Normalized run length: state 0 blank, else (last cell, cells in the current
    run since the last wall, capped at K). A wall is a cell equal to the one before."""
    def delta(s, x):
        if s == 0:
            return 0 if x == 0 else (1, 1)
        last, k = s
        return (x, 1) if x == last else (x, min(k + 1, K))
    return (0, delta, lambda s: 0 if s == 0 else s[0])


for _k in range(2, 9):
    evlp.COMPONENTS['rl%d' % _k] = _runlen(_k)

RL = {}


def run_events(k, delta, states, comps):
    """Event sets from the first rl component: ('wk', r) walls that end a run of
    length r (r = cap means at least cap), and ('wn', r) walls ending a run not of length r."""
    idx = next((i for i, c in enumerate(comps) if c.startswith('rl')), None)
    if idx is None:
        return {}
    pairs = [(a, x) for a in range(k) for x in range(N) if (a, x) != (0, 0)]
    out = {}
    for p in pairs:
        st = states[p[0]][idx]
        if st == 0:
            continue
        last, ln = st
        if p[1] == last:
            out.setdefault(ln, set()).add(p)
    return out


_dflp_features = dflp.features


def features(k, delta, states, nearest):
    out = _dflp_features(k, delta, states, nearest)
    ev = run_events(k, delta, states, dflp.COMPS_NOW)
    for spec in RL.get('events', []):
        kind, r = spec[:2], int(spec[2:])
        if kind == 'wk':
            S = frozenset(ev.get(r, ()))
        else:
            S = frozenset(p for ln, ps in ev.items() if ln != r for p in ps)
        if not S:
            continue
        name = spec
        out.append(('cnt', S))
        out.append(('d', S, name))
        out.append(('p', S, name))
        out.append(('y', S, name))
    return out


evlp.features = features


def decode(P, c):
    b = c % P.kR
    c //= P.kR
    s = c % N
    c //= N
    q = c % M
    a = c // M
    return a, q, s, b


def sweep_ok(P, t):
    kind, src, dst, _, _ = P.trans[t]
    a, q, s, b = decode(P, src)
    _, q2, x, _ = decode(P, dst)
    nxt = P.T[q2, x]
    right = kind == 'R'
    same = True if nxt is None else ((nxt[1] == 1) == right)
    frontier = s == 0 and (b == 0 if right else a == 0)
    return same and not frontier


def frontier_tables(P):
    """`Rank.frontier_level` over P's side automata: (d, l0, r0, aL, aR, w)."""
    kl, kr = P.kL, P.kR
    m1 = [1, 0, 0, 1, 0, 0, 1, 0, 1]
    m0 = [1, 0, 0, 0, 1, 0, 0, 1, 1]

    def tr(a):
        return [a[j * 3 + i] for i in range(3) for j in range(3)]
    ar, al = [], []
    for b in range(kr):
        for x in range(N):
            ar += m0 if (x == 0 and b == 0) else m1
    for a in range(kl):
        for x in range(N):
            al += tr(m0) if (x == 0 and a == 0) else tr(m1)
    w = [0] * (kl * M * N * kr * 9)
    for a in range(kl):
        for q in range(M):
            for s in range(N):
                tt = P.T[q, s]
                if tt is None:
                    continue
                for b in range(kr):
                    off = ((((a * M + q) * N + s) * kr) + b) * 9
                    if tt[1] == 1:
                        row = [0, 1, 1] if (s == 0 and b == 0) else [1, 0, 1]
                        w[off:off + 3] = row
                    else:
                        col = [0, 1, 1] if (s == 0 and a == 0) else [1, 0, 1]
                        for i in range(3):
                            w[off + i * 3] = col[i]
    return 3, [1, 0, 0], [1, 0, 0], al, ar, w


def level_text(tables):
    d, l0, r0, aL, aR, w = tables
    mx = max(l0 + r0 + aL + aR + w)
    bits = max(1, mx.bit_length())
    ph = evlp.packed_hex
    return '%d:%d:%s:%s:%s:%s:%s' % (d, bits, ph(l0, bits), ph(r0, bits), ph(aL, bits), ph(aR, bits),
                                     ph(w, bits))


def search(P, max_levels, sweep, verbose):
    live = list(range(len(P.trans)))
    need = set(t for t in live if not (sweep and sweep_ok(P, t)))
    if verbose:
        print('  %d transitions, %d need a strict level' % (len(live), len(need)), file=sys.stderr)
    levels = []
    while need & set(live) and len(levels) < max_levels:
        strict, xi = P.solve_level(live, verbose)
        if strict is None:
            return levels, live, need, 'lp-failed'
        s = set(strict)
        if not (s & need):
            return levels, live, need, 'stuck'
        levels.append(xi)
        live = [t for t in live if t not in s]
        if verbose:
            print('  level %d: strict on %d (%d needed), %d live, %d needing' % (
                len(levels), len(s), len(s & need), len(live), len(need & set(live))), file=sys.stderr)
    return levels, live, need, ('ok' if not (need & set(live)) else 'max-levels')


def cert_line(P, levels, sweep):
    dl = ','.join(map(str, P.dL))
    dr = ','.join(map(str, P.dR))
    marked = evlp.bits_hex(P.marked)
    parts = [level_text(P.level_tables(xi)) for xi in levels]
    if sweep:
        parts.append(level_text(frontier_tables(P)))
    return '%s\t%d\t%d\t%s\t%s\t%s\t%s' % (P.spec, P.kL, P.kR, dl, dr, marked, ';'.join(parts))


def main():
    a = sys.argv[1:]
    if not a:
        sys.exit(__doc__)
    spec = a[0]
    comps, cross, out, maxl, verbose, sweep, closed = ['nb', 'n1'], False, None, 200, False, True, None
    i = 1
    while i < len(a):
        if a[i] == '--dfa':
            comps = a[i + 1].split(','); i += 2
        elif a[i] == '--events':
            dflp.EVENTS = a[i + 1].split(','); i += 2
        elif a[i] == '--runs':
            RL['events'] = a[i + 1].split(','); i += 2
        elif a[i] == '--counts':
            dflp.WITH_COUNTS = True; i += 1
        elif a[i] == '--cross':
            cross = True; i += 1
        elif a[i] == '--closed':
            closed = a[i + 1]; i += 2
        elif a[i] == '--plain':
            sweep = False; i += 1
        elif a[i] == '--out':
            out = a[i + 1]; i += 2
        elif a[i] == '--max-levels':
            maxl = int(a[i + 1]); i += 2
        elif a[i] == '-v':
            verbose = True; i += 1
        else:
            sys.exit('unknown ' + a[i])
    dflp.COMPS_NOW[:] = comps
    P = evlp.Problem(spec, comps, cross, closed, None)
    if verbose:
        print('%s: sides %dx%d, d=%d, %d classes, %d transitions' % (
            spec, P.kL, P.kR, P.d, P.classes, len(P.trans)), file=sys.stderr)
    levels, live, need, why = search(P, maxl, sweep, verbose)
    left = [t for t in live if t in need]
    if why == 'ok':
        line = cert_line(P, levels, sweep)
        print('%s\tOK\t%s\t%d levels' % (spec, ','.join(comps), len(levels)))
        if out:
            with open(out, 'a') as f:
                f.write(line + '\n')
    else:
        print('%s\tNO\t%s\t%s after %d levels, %d needing' % (spec, ','.join(comps), why, len(levels), len(left)))
        if verbose:
            for t in left[:80]:
                print('  ' + evlp.describe(P, t), file=sys.stderr)


if __name__ == '__main__':
    main()
