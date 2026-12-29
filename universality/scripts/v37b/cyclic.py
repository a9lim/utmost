"""v37b-mean2.md section 4: units in a domain at any lag, on a cyclic word.

A cyclic word c of N groups at alignment p (c_0 read at phase p), with lag r:
the emission E (first child of c_0 first, which needs c_0 to emit a t) is
placed with E_0 at phase p + r, so at alignment p the next word is
c'_i = E_{(i - r) mod N}.  A domain (u, p, r) of domsearch is a fixed point of
this map on u^n; units are added as in dipoles.py.  `cstep` returns None on a
halt or when c_0 emits no t (then rotate the word first).
"""
import os
import sys
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from domsearch import search  # noqa: E402
from dipoles import add_units, delta  # noqa: E402


def cyc_E(qs, c, p):
    P = len(qs)
    letters = []
    for k, a in enumerate(c):
        q = qs[(p + k) % P]
        if a > q:
            return None
        letters += 't' * (q - a) + 's'
    if letters[0] != 't':
        return 'rotate'
    trailing = 0
    for x in reversed(letters):
        if x == 's':
            trailing += 1
        else:
            break
    out, a = [], trailing
    for x in letters[:len(letters) - trailing]:
        if x == 's':
            a += 1
        else:
            out.append(a)
            a = 0
    return out


def cstep(qs, c, p, r):
    """One generation at fixed alignment p and lag r.  The reference group is
    the first one that emits a t; rotating to it changes the lag by the rule of
    domsearch.canon, so we rotate, step, and rotate back."""
    P, N = len(qs), len(c)
    D = 0
    for i in range(N):
        if qs[(p + i) % P] - c[i] >= 1:
            break
        if c[i] > qs[(p + i) % P]:
            return None
        D += qs[(p + i) % P] - c[i]
    else:
        return None
    ci = c[i:] + c[:i]
    ri = r + D - i
    E = cyc_E(qs, ci, (p + i) % P)
    if E is None or E == 'rotate' or len(E) != N:
        return None
    # E_j sits at phase p + i + ri + j; at alignment p + i, the word is E_{j - ri}
    nxt_i = [E[(j - ri) % N] for j in range(N)]
    # back to alignment p
    return nxt_i[-i:] + nxt_i[:-i] if i else nxt_i


def unit_fate(qs, u, p, r, n, units, ngen):
    word = list(u) * n
    ref = list(word)
    per = add_units(word, units)
    if per is None:
        return 'invalid', None
    track = []
    for g in range(ngen):
        ref2 = cstep(qs, ref, p, r)
        per2 = cstep(qs, per, p, r)
        if ref2 is None:
            return 'reference broke', None
        if per2 is None:
            return 'halt', g
        ref, per = ref2, per2
        d = delta(ref, per)
        track.append(d)
    return 'alive', track


def speeds(qs, u, p, r, n=40, ngen=None):
    B = len(u)
    ngen = ngen or 30 * B
    res = []
    for i in range(B):
        for s in (1, -1):
            pos = B * (n // 2) + i
            f, tr = unit_fate(qs, u, p, r, n, [(pos, s)], ngen)
            if f != 'alive':
                res.append((i, s, f, tr))
                continue
            # displacement of the support's first place, unwrapped
            x0 = pos
            disp = 0
            prev = x0
            for d in tr:
                if not d:
                    break
                x = d[0][0]
                step = (x - prev + B * n // 2) % (B * n) - B * n // 2
                disp += step
                prev = x
            res.append((i, s, 'alive', disp / len(tr)))
    return res


if __name__ == '__main__':
    qs = [int(c) for c in sys.argv[1].split(',')]
    B = int(sys.argv[2])
    seen = set()
    for p, r, u in sorted(search(qs, B)):
        key = (tuple(u), p, r)
        if key in seen:
            continue
        seen.add(key)
        if cstep(qs, list(u), p, r) != list(u):
            print('not a fixed point?', u, p, r)
            continue
        res = speeds(qs, list(u), p, r)
        alive = [(i, s, v) for i, s, f, v in res if f == 'alive']
        moving = sorted(set((s, round(v, 2)) for i, s, v in alive if abs(v) > 1e-9))
        print(''.join(map(str, u)), 'p', p, 'r', r, 'alive', len(alive), 'of', sum(1 for x in res if x[2] != 'invalid'),
              'moving', moving[:6])
