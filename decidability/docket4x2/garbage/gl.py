#!/usr/bin/env python3
"""Garbage levels over a longest-valid-suffix parse (decidability/targets/4x2-garbage.md section 3).

    gl.py SPEC [--uL U] [--uR U] [--K K] [--E E] [--W W] [--closed FILE] [--plain] [--limit S]
          [--alt N] [--out FILE] [--show N]

A side whose block U is given is read, from its far end, by the automaton of the longest suffix
that is a factor of U U U ... (U may be several blocks joined by ',', the union of their factor
languages): the state keeps the phases of that suffix and its length up to E (E >= the longest
block), and on a cell that breaks it restarts at the longest suffix of (suffix + cell) that is a
factor. The K - 1 suffixes before the current one are kept as stretches of the same cut (each the
part of the old current suffix that the restart did not take over). Features: S = support cells
before the K tracked stretches, X1 = length of the current stretch beyond E, L2..LK the lengths
of the others. A side with no block gets a one-state automaton and no features.

Pipeline: utmost rank --sweep (or plain) over the product of the closed set's sides with these,
no exemption, for the partial levels; then LP levels over (S, X1, L) (lplevels.py's LP, additive);
then LP levels over `ones, states`. Every level is checked exactly; a complete rank is appended
to OUT in the --certs format.
"""
import os, sys, time, argparse
from collections import deque
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gstretch as GS
LPL = GS.LPL


def blocks(u):
    bl = u.split(',')
    allp = frozenset((i, o) for i, b in enumerate(bl) for o in range(len(b)))
    def adv(ph, x): return frozenset((i, (o + 1) % len(bl[i])) for (i, o) in ph if int(bl[i][o]) == x)
    def content(ph, l):
        i, o = min(ph)
        b = bl[i]; p = len(b)
        return [int(b[(o - l + k) % p]) for k in range(l)]
    return bl, allp, adv, content


def lss_sides(u, E):
    """States: None (blank sea) or (phases, l) with l = min(length, E); transitions; and for each
    (state, x) the restart length l' (or None if no break)."""
    bl, allp, adv, content = blocks(u)
    assert E >= max(len(b) for b in bl)
    order = [None]; idx = {None: 0}; d = []; restart = {}; i = 0
    def phases_of(w):
        ph = allp
        for c in w:
            ph = adv(ph, c)
            if not ph: return None
        return ph
    while i < len(order):
        st = order[i]
        for x in (0, 1):
            if st is None:
                if x == 0: nxt = None
                else:
                    ph = adv(allp, 1)
                    nxt = (ph, 1) if ph else (frozenset(), 0)
                    restart[(i, x)] = nxt[1]
            else:
                ph, l = st
                nph = adv(ph, x) if ph else frozenset()
                if nph:
                    nxt = (nph, min(l + 1, E))
                else:
                    c = content(ph, l) if ph else []
                    for t in range(min(l, len(c)), -1, -1):
                        w = c[len(c) - t:] + [x]
                        p2 = phases_of(w)
                        if p2:
                            assert t + 1 <= E, 'restart longer than E: raise E'
                            nxt = (p2, t + 1); break
                    else:
                        nxt = (frozenset(), 0)
                    restart[(i, x)] = nxt[1]
            if nxt not in idx: idx[nxt] = len(order); order.append(nxt)
            d.append(idx[nxt])
        i += 1
    return order, d, restart


def lss_feats(Fe, order, restart, E, K, pi, tag):
    names = ['S' + tag, 'X1' + tag] + ['L%d%s' % (i, tag) for i in range(2, K + 1)]
    I0 = {nm: None for nm in names}
    def rule(fi):
        def r(a, x, a2, I):
            s0 = pi[a]; s = order[s0]; nm = names[fi]
            if s is None and x == 0:
                return {I[nm]: 1}
            ph, l = s if s is not None else (frozenset(), 0)
            rs = restart.get((s0, x))
            if rs is None:                       # extend
                if fi == 1:
                    return {I[nm]: 1, 0: 1} if l == E else {}
                return {I[nm]: 1}
            # break: new current length rs (0..); the old current stretch keeps L1 - (rs - 1) cells
            # (all of them and the new cell if rs == 0)
            keep = {I[names[1]]: 1, 0: E} if l == E else {0: l}
            keep = dict(keep); keep[0] = keep.get(0, 0) + 1 - rs
            assert keep[0] >= 0 or (l == E), (l, rs)
            if fi == 1: return {}
            if K == 1:
                if fi == 0:
                    out = {I[names[0]]: 1}
                    for k2, v in keep.items(): out[k2] = out.get(k2, 0) + v
                    return out
            if fi == 0:
                return {I[names[0]]: 1, I[names[K]]: 1}
            if fi == 2: return keep
            return {I[names[fi - 1]]: 1}
        return r
    for fi, nm in enumerate(names): Fe.add(nm, rule(fi))
    return names


def trivial():
    return [None], [0, 0], {}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('spec')
    ap.add_argument('--uL', default=''); ap.add_argument('--uR', default='')
    ap.add_argument('--K', type=int, default=1); ap.add_argument('--E', type=int, default=0)
    ap.add_argument('--W', type=int, default=0)
    ap.add_argument('--closed'); ap.add_argument('--plain', action='store_true')
    ap.add_argument('--limit', type=int, default=60); ap.add_argument('--out')
    ap.add_argument('--show', type=int, default=0)
    ap.add_argument('--extra', default='')
    a = ap.parse_args()
    t0 = time.time()
    sides = {}
    for side, u in (('L', a.uL), ('R', a.uR)):
        if u:
            E = a.E or max(len(b) for b in u.split(','))
            order, d, rs = lss_sides(u, E)
        else:
            E = 0; order, d, rs = trivial()
        st, dd = GS.window_product(None, d, a.W if u else 0)
        sides[side] = (u, E, order, d, rs, st, dd)
    uL, EL, oL, d0L, rL, stL, dL = sides['L']; uR, ER, oR, d0R, rR, stR, dR = sides['R']
    line = '%d\t%d\t%s\t%s' % (len(stL), len(stR), ','.join(map(str, dL)), ','.join(map(str, dR)))
    c, out = GS.sweep(a.spec, line, a.closed, a.limit, plain=a.plain, extra=a.extra.split() if a.extra else ())
    if c is None:
        print('no partial:', out[-1500:]); sys.exit(1)
    trans = c.transitions()
    live = [t for t in trans if not any(LPL.fall(lv, t) == 'S' for lv in c.levels)]
    print('%s uL=%s uR=%s K=%d W=%d: my sides %dx%d, cert %dx%d, %d transitions, %d sweep levels, %d left (%.0fs)' % (
        a.spec, uL or '-', uR or '-', a.K, a.W, len(stL), len(stR), c.kl, c.kr, len(trans), len(c.levels), len(live), time.time() - t0), flush=True)
    if live:
        piL0 = GS.projection(c.kl, c.dl, dL); piR0 = GS.projection(c.kr, c.dr, dR)
        piL = [stL[s][0] for s in piL0]; piR = [stR[s][0] for s in piR0]
        FL = LPL.Feats(c.kl, c.n, c.dl); FR = LPL.Feats(c.kr, c.n, c.dr)
        if uL: lss_feats(FL, oL, rL, EL, a.K, piL, 'L')
        if uR: lss_feats(FR, oR, rR, ER, a.K, piR, 'R')
        live = GS.lp_loop(c, live, FL, FR, GS.additive(FL, FR))
        print(' after garbage LP: %d left (%.0fs)' % (len(live), time.time() - t0), flush=True)
        if live:
            F2L = LPL.std_feats(c.kl, c.n, c.dl, {'ones', 'states'}); F2R = LPL.std_feats(c.kr, c.n, c.dr, {'ones', 'states'})
            live = GS.lp_loop(c, live, F2L, F2R, GS.additive(F2L, F2R), tag='std ')
            print(' after std LP: %d left (%.0fs)' % (len(live), time.time() - t0), flush=True)
        if live and a.show:
            import garbage as GB
            from collections import defaultdict
            edges = defaultdict(list); nodes = set()
            for t in live: edges[t[1]].append(t[2]); nodes |= {t[1], t[2]}
            comp = GB.scc(sorted(nodes), edges)
            cyc = [t for t in live if comp[t[1]] == comp[t[2]]]
            print(' %d of the %d left lie on cycles' % (len(cyc), len(live)))
            if cyc: GB.show_cycle(c, live, cyc[0])
            else: GS.show_live(c, live, a.show)
    if not live and LPL.check(c, trans):
        print('RANK %d levels, sides %dx%d (%.0fs)' % (len(c.levels), c.kl, c.kr, time.time() - t0))
        if a.out: open(a.out, 'a').write(c.line() + '\n')


if __name__ == '__main__':
    main()
