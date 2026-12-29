"""Far-field arrivals at an engine, enumerated by exact far-field state (Q3).

An engine S (a converter grown from junk in the front's stream, run to T0)
emits a periodic stream of A-family objects, m per period PS.  The stream is
invariant under PS (S's period) and, away from S, under the A's own period
(3, 2).  A left-mover X (Ebar, G1, ...) is spliced into an ES-phase ether
window of one of the stream's gaps, at every window and every time-phase
k = 0..5 (map/phased.py).

The key of a free X.  Number the stream objects left to right from the first
one right of S at T0; object j + m is object j moved by -PS.  If the object
on X's left is number j = q m + r, move X by q PS, so that its left neighbour
is object r, and read

    psi = 2 dt - 3 dx  (mod 2p - 3d)      the collision class with object r
    mu  = (-d dt + p dx) / (2p - 3d)       where along r's world line they meet

with (dt, dx) = v_X - v_r and (p, d) = X's period (psi is the class of the
pair; mu changes by 1 when X moves by (3, 2) and not at all when it moves by
its own period).  (r, psi, mu) fixes X's world line up to the stream's
symmetries, so two free X's with the same key have the same future up to a
translation by a multiple of PS: the key is the complete far-field state, and
it does not see the distance to S.  A crossing that is a fixed point of the
class map lowers mu by a constant c, so the arrival at S is (r, psi, mu mod
c).  An X absorbed into an eater shows up again at the eater's period in the
same phase, with mu lowered by the eater's drift c_e, so that eater arrives
at S in state (r, psi, mu mod c_e).

Modes:
  python3 -I arrive.py scan  STATE JUNK PT PX T0 X D NG [track]   keys and orbits
  python3 -I arrive.py check STATE JUNK PT PX T0 X D NG reps Tcross Teat
      [stop]: `reps` runs per arrival state (stop once `stop` states are full).
      CLASSES=SCAN.txt reuses a scan's classes instead of tracking again.
  python3 -I arrive.py fate STATE JUNK PT PX T0 X D NG T CHECK.txt
      what replaces S at time T, for every run a check printed.  FATEWIN=a,b
      is the window around S's predicted place (default -6000,4000), SKIP
      the input's object names (default S, the front's stream; F4 needs
      S,A~w12#1 and FATEWIN=-1500,4000, since E5 sits behind it).
  python3 -I arrive.py follow STATE JUNK PT PX T0 X D NG KEY DIST T1,T2,...
      one insertion's outcome at several times (a 'shift' at one time can
      be an engine still dying).
  NOBJ=n checks the stream's period on its first n objects only (default
  400; F4 needs about 12, since farther objects predate it).
  JUNK: C2 (E3), seed:SEED:J, zoo:MODE:SEED (synth/farfield.junk_of).
  WHERE=run:NAME in the environment takes the engine just left of the first
  run of three NAME objects (a second stage, e.g. F4: WHERE=run:A~w12#2).
  PIN=T,X is the input stream's period (default 32,-32, the front's; E5's
  (331,-46) for F4): S counts as alive only where the window repeats with
  S's period and not with PIN's.
"""
import os
import sys
from fractions import Fraction
from collections import defaultdict, Counter
HERE = os.path.dirname(os.path.abspath(__file__))
for sub in ('conv', 'map', 'synth', 'swap'):
    sys.path.insert(0, os.path.join(HERE, '..', sub))
import convlib as C          # noqa: E402
import period as PER         # noqa: E402
from phased import phased    # noqa: E402
from farfield import junk_of, run_from, window, conv_at   # noqa: E402
import st                    # noqa: E402


def afam(nm):
    return nm == 'A' or (nm.startswith('A~w') and not C.is_stream(nm))


def ident(y, n1, t, x0, x1):
    W = y.bit_length()
    s = format(y, '0%db' % W)
    xl = n1 - W
    return C.identify_str(s, t, xl, max(0, x0 - xl), max(0, min(len(s), x1 - xl)))


class Engine:
    def __init__(self, state, junk, PT, PX, T0, L, nobj=None, where='first'):
        """where: 'first' (the first non-stream object, period.locate) or
        'run:NAME' (the object just left of the first run of three NAMEs,
        for a second stage such as F4 behind E5)."""
        self.PS = (PT, PX)
        nobj = nobj or int(os.environ.get('NOBJ', '400'))
        self.PIN = tuple(int(a) for a in os.environ.get('PIN', '32,-32').split(','))
        self.T0 = T0
        row, i = C.make(state, junk_of(junk), L=L)
        snaps, n = C.evolve(row, [T0])
        self.xv0, self.n = snaps[T0], n
        if where == 'first':
            self.lo, self.hi, ids = PER.locate(self.xv0, n, T0, i)
        else:
            name = where.split(':', 1)[1]
            ids = C.snap(self.xv0, n, T0, i - T0 // 2 - 400)
            j = next(q for q in range(1, len(ids) - 3) if all(z[0] == name for z in ids[q:q + 3]))
            self.lo, self.hi = ids[j - 1][2]
        objs = [(nm, v, ab[0]) for nm, v, ab in ids if ab[0] > self.hi]
        # the stream: A-family objects from the first one right of S
        k = 0
        while not afam(objs[k][0]):
            k += 1
        objs = objs[k:]
        j = 0
        while j < len(objs) and afam(objs[j][0]) and objs[j][1] is not None:
            j += 1
        self.objs = objs[:j]
        # m: objects per period
        for m in range(1, 13):
            ok = all(st.canon(self.objs[q + m][0], (self.objs[q][1][0] - PT, self.objs[q][1][1] - PX))
                     == self.objs[q + m][1] and self.objs[q + m][0] == self.objs[q][0]
                     for q in range(min(nobj, len(self.objs) - m)))
            if ok:
                break
        else:
            raise SystemExit('stream not periodic under PS')
        self.m = m
        # offset of the core's left edge from the world line's x, per r
        self.off = []
        for r in range(m):
            nm, v, x = self.objs[r]
            self.off.append(x - (v[1] + (T0 - v[0]) * 2 / 3))
        W = self.xv0.bit_length()
        self.s = format(self.xv0, '0%db' % W)
        self.x_lo = n - W

    def obj_x(self, j, t):
        q, r = divmod(j, self.m)
        nm, v, _ = self.objs[r]
        vt, vx = v[0] - q * self.PS[0], v[1] - q * self.PS[1]
        return vx + (t - vt) * 2 / 3 + self.off[r]

    def key(self, X, vX, xX, t):
        """Key of a free X with world line vX and core at xX at time t."""
        # left neighbour: largest j with obj_x(j, t) < xX
        j = 0
        while self.obj_x(j, t) < xX:
            j += 1
        while self.obj_x(j, t) >= xX:
            j -= 1
        q, r = divmod(j, self.m)
        g = st.LIB[X]
        p, d = g.p, g.d
        v = (vX[0] + q * self.PS[0], vX[1] + q * self.PS[1])
        vr = self.objs[r][1]
        dt, dx = v[0] - vr[0], v[1] - vr[1]
        M = 2 * p - 3 * d
        return (r, (2 * dt - 3 * dx) % M, Fraction(-d * dt + p * dx, M)), j


def ref_world_lines(X, settle=40):
    """Per time-phase k: (word, name, v) with v the world line of phased(X,
    k) placed at x = 0 at t = 0 in ES-phase ether (st's global ether), read
    after `settle` steps (some phases are not in st's key table)."""
    out = {}
    pad = 30
    for k in range(6):
        w = phased(X, k)
        s = C.ES * pad + w + C.ES * pad + '1'
        n = len(s)
        x = int(s, 2)
        for _ in range(settle):
            x = C.stepw(x)
        ids = C.snap(x, n, settle, 14 * 4, 14 * 4)
        assert len(ids) == 1 and ids[0][1] is not None, (X, k, ids)
        nm, v, _ = ids[0]
        out[k] = (w, nm, (v[0], v[1] - 14 * pad))
    return out


def candidates(E, X, D, NG, clear=30):
    """Every insertion in the windows of the stream gaps past hi + D (NG
    gaps): (xi, k, word, name, vX, key, dist).  An ES window at absolute x =
    xi at time T0 is the global ether translated by (T0, xi), so the inserted
    glider is the reference translated by (T0, xi)."""
    refs = ref_world_lines(X)
    out = []
    gaps = [(j, a, b) for j, (a, b) in enumerate(zip(E.objs, E.objs[1:])) if a[2] > E.hi + D][:NG]
    for j, a, b in gaps:
        xa = a[2] + 14            # past the left object's core
        for xi in range(xa + clear, b[2] - clear - 40):
            jj = xi - E.x_lo
            if E.s[jj:jj + 14] != C.ES:
                continue
            for k, (w, nm, vr) in refs.items():
                if xi + len(w) > b[2] - clear:
                    continue
                vX = st.canon(nm, (vr[0] + E.T0, vr[1] + xi))
                key, jl = E.key(nm, vX, xi + 14, E.T0)
                if jl != j:
                    continue
                out.append((xi, k, w, nm, vX, key, xi - E.hi))
    return out


def splice(E, c):
    xi, k, w = c[:3]
    j = xi - E.x_lo
    s1 = E.s[:j] + w + E.s[j:]
    return int(s1, 2), E.n + len(w)


def track(E, c, steps, every=10):
    """Keys of X (by name) whenever it is identified free, until `steps`.
    The window follows X (its last place, widened while it is not seen)."""
    nm = c[3]
    y, n1 = splice(E, c)
    t = E.T0
    keys = []
    v = E.PS[1] / E.PS[0]
    xX, miss = c[0] + 14, 0
    while t < E.T0 + steps:
        for _ in range(every):
            y = C.stepw(y)
        t += every
        xs = E.lo + v * (t - E.T0)
        wide = 80 + 40 * min(miss, 40)
        zs = ident(y, n1, t, max(int(xs) - 60, int(xX) - wide), int(xX) + 60)
        hit = [z for z in zs if z[0] == nm and z[1] is not None]
        if len(hit) != 1:
            miss += 1
            continue
        miss = 0
        xX = hit[0][2][0]
        kk, _ = E.key(nm, hit[0][1], xX, t)
        if not keys or keys[-1][1] != kk:
            keys.append((t, kk, xX - xs))
    return keys


def classify(E, c, short=2500, long=7000):
    """Track X and read its orbit: ('cross', (r, psi), c, mu mod c),
    ('eater', (r, psi), c_e, mu mod c_e) or ('other', first keys)."""
    ks = track(E, c, short)
    o = orbit(ks)
    if o[0] == 'other':
        ks = track(E, c, long)
        o = orbit(ks)
    if o[0] == 'other':
        return ('other', tuple(k[1][:2] for k in ks[:4])), ks
    last = [k for t, k, _ in ks if k[:2] == o[1]][-1]
    return (o[0], o[1], o[2], last[2] % abs(o[2]) if o[2] else None), ks


def orbit(keys):
    """Read X's orbit off its keys (t, key, distance to S):
    ('cross', (r, psi), c) if the last three keys in one (r, psi) are equally
    spaced in mu and X closes on S faster than 0.05 cells per step (a
    crossing that is a fixed point of the class map); ('eater', (r, psi), c)
    if a phase recurs at equal mu steps while X holds its distance to within
    0.05 per step (an eater fed by the stream, its drift in mu c per
    period); ('escort', (r, psi), 0) if a phase recurs with the same key at
    equal times (locked to S's period at a fixed distance: it never
    arrives); else ('other', None, None)."""
    byrp = defaultdict(list)
    for t, k, dist in keys:
        byrp[k[:2]].append((t, k[2], dist))
    found = []
    for rp, seq in sorted(byrp.items()):
        if len(seq) < 3:
            continue
        (t1, m1, d1), (t2, m2, d2), (t3, m3, d3) = seq[-3:]
        if m2 - m1 != m3 - m2:
            continue
        if m2 == m1:
            if t3 - t2 == t2 - t1:
                found.append(('escort', rp, 0, t3))
            continue
        rate = (d1 - d3) / (t3 - t1)
        found.append(('cross' if rate > 0.05 else 'eater', rp, m2 - m1, t3))
    if not found:
        return 'other', None, None
    kinds = {f[0] for f in found}
    kind = 'cross' if 'cross' in kinds else 'eater' if 'eater' in kinds else 'escort'
    f = min((f for f in found if f[0] == kind), key=lambda f: f[1])
    return f[0], f[1], f[2]


def periodic_at(E, y, n1, x, R=(60, 200)):
    """The window around x repeats with S's period and not with the input
    stream's (a dead converter leaves its input stream flowing, and that
    stream repeats with S's period too, since S's period lies in its
    lattice)."""
    def rep(P):
        y2 = run_from(y, P[0])
        return window(y2, n1, x - R[0] + P[1], x + R[1] + P[1]) == window(y, n1, x - R[0], x + R[1])
    return rep(E.PS) and not rep(E.PIN)


def outcome(E, c, T, control_cache, search=400):
    """S at T steps after the insertion: 'same' (periodic at the control's
    place, the window to +1500 equal to the control's), 'same core,
    downstream differs', 'shift d' (periodic d cells from the control's
    place, |d| <= search: a port), or 'dead'; plus the objects near S."""
    PT, PX = E.PS
    v = PX / PT
    if T not in control_cache:
        xc = run_from(E.xv0, T)
        x_pred = int(E.lo + v * T)
        cands = [d for d in range(-80, 81) if periodic_at(E, xc, E.n, x_pred + d)]
        assert cands, 'control engine not periodic near its predicted place'
        control_cache[T] = (xc, x_pred + min(cands, key=abs))
    xc, loc = control_cache[T]
    y, n1 = splice(E, c)
    y = run_from(y, T)
    near = [('S' if C.is_stream(z[0]) else z[0], z[2][0] - loc)
            for z in ident(y, n1, E.T0 + T, loc - 300, loc + 1200)][:8]
    if periodic_at(E, y, n1, loc):
        same = window(y, n1, loc - 60, loc + 1500) == window(xc, E.n, loc - 60, loc + 1500)
        return ('same' if same else 'same core, downstream differs'), near
    for d in sorted(range(-search, search + 1), key=abs):
        if d and periodic_at(E, y, n1, loc + d):
            return 'shift %+d' % d, near
    return 'dead', near


def main():
    mode = sys.argv[1]
    state = int(sys.argv[2]); junk = sys.argv[3]
    PT, PX, T0 = (int(a) for a in sys.argv[4:7])
    X = sys.argv[7]; D = int(sys.argv[8]); NG = int(sys.argv[9])
    where = os.environ.get('WHERE', 'first')
    if mode == 'scan':
        steps = int(sys.argv[10]) if len(sys.argv) > 10 else 2500
        E = Engine(state, junk, PT, PX, T0, L=steps + D + 1100 * NG + 4000, where=where)
        cs = candidates(E, X, D, NG)
        print('engine [%d, %d], %d objects per period, %d insertions' % (E.lo, E.hi, E.m, len(cs)))
        tally = Counter()
        for c in cs:
            cls, ks = classify(E, c, steps)
            tally[cls[:3]] += 1
            print(c[5], 'dist', c[6], '->', cls, flush=True)
        for kk, nn in sorted(tally.items(), key=str):
            print(kk, nn)
        return
    if mode == 'fate':
        # what replaces S: for every insertion a check run printed (its
        # lines 'class from KEY dist D T ...'), the objects right of the
        # front's raw stream at time T and the gaps of the single As they
        # emit (E3: 160; the (5) emitter: 532, 535, 533; T3: 902, 286, 38)
        TF = int(sys.argv[10]); runs = []
        for line in open(sys.argv[11]):
            if ' from ' in line and ' dist ' in line:          # a check's line
                a, b = line.split(' from ', 1)
                k0, rest = b.split(' dist ', 1)
                runs.append((a, eval(k0, {'Fraction': Fraction}), int(rest.split()[0])))
            elif ' dist ' in line and ' -> ' in line:          # a scan's line
                a, b = line.split(' -> ')
                k0, d0 = a.split(' dist ')
                runs.append((b.strip(), eval(k0, {'Fraction': Fraction}), int(d0)))
        E = Engine(state, junk, PT, PX, T0, L=TF + D + 1100 * NG + 4000, where=where)
        cs = {(c[5], c[6]): c for c in candidates(E, X, D, NG)}
        for runs_i in [('control', None, None)] + runs:
            cls, k0, d0 = runs_i
            y, n1 = (E.xv0, E.n) if k0 is None else splice(E, cs[(k0, d0)])
            y = run_from(y, TF)
            loc = int(E.lo + PX / PT * TF)
            w0, w1 = (int(a) for a in os.environ.get('FATEWIN', '-6000,4000').split(','))
            skip = set(os.environ.get('SKIP', 'S').split(','))
            objs = [('S' if C.is_stream(z[0]) else z[0], z[2][0] - loc)
                    for z in ident(y, n1, E.T0 + TF, loc + w0, loc + w1)]
            k = 0
            while k < len(objs) and objs[k][0] in skip:
                k += 1
            xs = [x for nm, x in objs[k:] if nm == 'A']
            gaps = [b - a for a, b in zip(xs, xs[1:])][:8]
            print(cls, 'dist', d0, '| first', objs[k:k + 3], '| A gaps', gaps, flush=True)
        return
    if mode == 'follow':
        # one insertion (its start key and distance, as a scan or check
        # prints them), S's outcome at each of the times given
        key = eval(sys.argv[10], {'Fraction': Fraction}); dist = int(sys.argv[11])
        TS = [int(a) for a in sys.argv[12].split(',')]
        E = Engine(state, junk, PT, PX, T0, L=max(TS) + D + 1100 * NG + 4000, where=where)
        c = next(c for c in candidates(E, X, D, NG) if c[5] == key and c[6] == dist)
        cache = {}
        for T in TS:
            res, near = outcome(E, c, T, cache, search=600)
            print('T', T, res, near, flush=True)
        return
    reps = int(sys.argv[10]); Tcross = int(sys.argv[11]); Teat = int(sys.argv[12])
    stop_after = int(sys.argv[13]) if len(sys.argv) > 13 else 10 ** 9
    E = Engine(state, junk, PT, PX, T0, L=max(Tcross, Teat) + D + 1100 * NG + 4000, where=where)
    cs = sorted(candidates(E, X, D, NG), key=lambda c: c[6])
    print('engine [%d, %d], %d objects per period, %d insertions' % (E.lo, E.hi, E.m, len(cs)))
    byclass = defaultdict(list)
    known = {}
    if os.environ.get('CLASSES'):
        # a scan's output: 'start-key dist D -> class' per insertion
        for line in open(os.environ['CLASSES']):
            if ' dist ' in line and ' -> ' in line:
                a, b = line.split(' -> ')
                k0, d0 = a.split(' dist ')
                known[(k0.strip(), int(d0))] = eval(b, {'Fraction': Fraction})
    for c in cs:
        if sum(1 for kk in byclass if len(byclass[kk]) >= reps and kk[0] != 'other') >= stop_after:
            break
        if (str(c[5]), c[6]) in known:
            cls, ks = known[(str(c[5]), c[6])], None
        else:
            cls, ks = classify(E, c)
        if len(byclass[cls]) < reps:
            byclass[cls].append((c, ks))
    print('%d arrival classes' % len(byclass))
    cache = {}
    table = defaultdict(list)
    for cls in sorted(byclass, key=str):
        for c, ks in byclass[cls]:
            T = (Tcross + int(c[6] / 0.15)) if cls[0] == 'cross' else Teat if cls[0] == 'eater' else Tcross + 20000
            res, near = outcome(E, c, T, cache)
            table[cls].append(res)
            print(cls, 'from', c[5], 'dist', c[6], 'T', T, ':', res, near, flush=True)
    print()
    summary = Counter()
    for cls, rs in sorted(table.items(), key=str):
        print(cls, rs)
        summary[(cls[0], tuple(sorted(set(rs))))] += 1
    print()
    for kk, nn in summary.items():
        print(nn, kk)


if __name__ == '__main__':
    main()
