"""Far-field signals at a converter of the front's stream.

A converter (E3, T3, the (5) emitter, ...) is grown from junk in the front's
stream and run to T0.  Then a glider X at time-phase k (map/phased.py: each
k moves X one class against any A train) is spliced into an ES-phase ether
window G cells right of the converter's right edge, clear of its output A's,
and the row runs T1 more steps.  The same row without X is the control.

Why only k and a few G [hand]: a glider that crosses a periodic train sits
at a class that repeats with the train (a fixed point or a short cycle of
the class map), and the train is the converter's own emission, so it
reaches the converter in a state set by its class and its place in the
cycle, not by how far it came.  k = 0..5 times a few G per k covers every
far-field arrival.

Per (k, G): whether the converter is alive with its period, its displacement
against the control (a nonzero shift would be a far-field modulation), the
first objects right of it, and whether the window right of it matches the
control.

python3 -I farfield.py STATE JUNK PT PX T0 T1 X G [nG] [dG]
  JUNK: C2 (gives E3), seed:SEED:J (convlib.rand_junk), zoo:MODE:SEED
  (conv/zoo.junk).  PT PX: the converter's period.
"""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
for sub in ('conv', 'map'):
    sys.path.insert(0, os.path.join(HERE, '..', sub))
import convlib as C          # noqa: E402
import period as PER         # noqa: E402
from phased import phased    # noqa: E402


def junk_of(spec):
    if spec.startswith('seed:'):
        _, sd, J = spec.split(':')
        return C.rand_junk(int(sd), int(J))
    if spec.startswith('zoo:'):
        import zoo
        _, mode, sd = spec.split(':', 2)
        mode, sd = sd.rsplit(':', 1) if False else (mode, sd)
        parts = spec.split(':')
        return zoo.junk(':'.join(parts[1:-1]), int(parts[-1]))
    from r110 import GLIDERS
    return GLIDERS.get(spec, spec)


def run_from(xv, steps):
    for _ in range(steps):
        xv = C.stepw(xv)
    return xv


def window(xv, n, x0, x1):
    b1 = n - 1 - (x1 - 1)
    if b1 < 0:
        xv <<= -b1
        b1 = 0
    return (xv >> b1) & ((1 << (x1 - x0)) - 1)


def conv_at(xv, n, t, lo_guess):
    ids = C.snap(xv, n, t, lo_guess - 500)
    k = 0
    while k < len(ids) and C.is_stream(ids[k][0]):
        k += 1
    if k >= len(ids):
        return None, ids
    return k, ids


def describe(ids, k, upto, skipA=False):
    out = []
    x0 = ids[k][2][0]
    for nm, v, ab in ids[k:]:
        if ab[0] - x0 > upto:
            break
        if skipA and nm == 'A':
            continue
        out.append(('S' if C.is_stream(nm) else nm, ab[0] - x0))
    return out


def main():
    state = int(sys.argv[1]); jk = junk_of(sys.argv[2])
    PT, PX, T0, T1 = (int(a) for a in sys.argv[3:7])
    X = sys.argv[7]; G = int(sys.argv[8])
    nG = int(sys.argv[9]) if len(sys.argv) > 9 else 2
    dG = int(sys.argv[10]) if len(sys.argv) > 10 else 97
    L = T1 + G + 4000
    row, i = C.make(state, jk, L=L)
    snaps, n = C.evolve(row, [T0])
    xv0 = snaps[T0]
    lo, hi, ids = PER.locate(xv0, n, T0, i)
    As = [ab[0] for nm, v, ab in ids if nm == 'A' and ab[0] > hi]
    # control
    xc = run_from(xv0, T1)
    xc2 = run_from(xc, PT)
    v = PX / PT
    lo_pred = int(lo + v * T1)
    kc, idc = conv_at(xc, n, T0 + T1, lo_pred)
    loc = idc[kc][2][0]
    W = xv0.bit_length(); s = format(xv0, '0%db' % W); x_lo = n - W
    print('converter at T0: [%d, %d] width %d; control at T0+T1 left edge %d (pred %d)'
          % (lo, hi, hi - lo, loc, lo_pred))
    print('control objects:', describe(idc, kc, 400))
    far = int(sys.argv[11]) if len(sys.argv) > 11 else 4000
    print('control non-A objects to +%d:' % far, describe(idc, kc, far, True))
    res = []
    for kk in range(6):
        w = phased(X, kk)
        for r in range(nG):
            target = hi + G + dG * r
            j = target - x_lo
            while not (s[j:j + 14] == C.ES and all(abs(x_lo + j - a) > 40 and abs(x_lo + j + len(w) - a) > 40 for a in As)):
                j += 1
            s1 = s[:j] + w + s[j:]
            n1 = n + len(w)
            x1 = int(s1, 2)
            y = run_from(x1, T1)
            k2, id2 = conv_at(y, n1, T0 + T1, lo_pred)
            if k2 is None:
                print(kk, r, 'no converter'); continue
            lo2 = id2[k2][2][0]
            y2 = run_from(y, PT)
            alive = window(y2, n1, lo2 - 60 + PX, lo2 + 160 + PX) == window(y, n1, lo2 - 60, lo2 + 160)
            same = window(y, n1, lo2 - 60, lo2 + 1500) == window(xc, n, loc - 60, loc + 1500) and lo2 == loc
            key = ('alive' if alive else 'not-periodic') + (' same-as-control' if same else '') + (' shift %+d' % (lo2 - loc) if alive and lo2 != loc else '')
            print(kk, r, 'inserted at +%d' % (x_lo + j - hi), key, describe(id2, k2, 400)[:8], 'non-A:', describe(id2, k2, far, True)[:10], flush=True)
            res.append(key)
    from collections import Counter
    print(dict(Counter(res)))


if __name__ == '__main__':
    main()
